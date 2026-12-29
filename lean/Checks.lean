/-
Copyright 2026 the Packing Arena authors. MIT licence (see LICENSE).
-/
import Definitions
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# What the definitions say, proved

Nobody has to trust that `Definitions.lean` means what it should: this file proves it.

* `isShape_*`: each of the fourteen shapes grows with its size, keeps its form, is empty for a
  size that is not positive, is bounded, and is the interior of the closed shape.
* `packing_iff_closed`: so packing the shapes without their borders is the same as packing the
  closed shapes with disjoint interiors, touching allowed.
* `packing_mono`: a container larger than one that holds `n` pieces holds them too.
* `regularPolygon_vertices`: `RegularPolygon k side` has its `k` vertices on a circle, evenly
  spaced, with consecutive vertices at distance `side`.
* `regularPolygon_four`: with four sides, it is the square.
* `xPentomino_iff_bars`: an X-pentomino is made of two bars of sides `3 * side` and `side`.
* `tTetromino_iff_bars`: a T is made of a bar of sides `3 * side` and `side` on one of sides
  `side` and `2 * side`.
* `ellipse_iff_stretched`, `triangle_iff_corners`: the two containers whose shape is free are what
  their names say, and `ellipse_self`, `triangle_tan`: a circle and a tan are some of them.
-/

open scoped NNReal
open Set

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/-- What a family of shapes, one for each size, must satisfy. -/
structure IsShape (S : ℝ → Set ℝ²) : Prop where
  mono : Monotone S
  empty : ∀ s ≤ 0, S s = ∅
  nonempty : ∀ s > 0, (S s).Nonempty
  similar : ∀ s > 0, ∀ p : ℝ², s • p ∈ S s ↔ p ∈ S 1
  bounded : ∃ R, ∀ p ∈ S 1, ‖p‖ ≤ R
  regular : ∀ s, interior (closure (S s)) = S s

/-! ## The fourteen shapes -/

theorem continuous_coord (i : Fin 2) : Continuous fun p : ℝ² => p i := by fun_prop

theorem norm_le_of_coord {p : ℝ²} {a : ℝ} (h0 : |p 0| ≤ a) (h1 : |p 1| ≤ a) : ‖p‖ ≤ 2 * a := by
  have ha : 0 ≤ a := (abs_nonneg _).trans h0
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1)]

/-- An open convex set is the interior of its closure. -/
theorem regular_of_convex {S : Set ℝ²} (hc : Convex ℝ S) (ho : IsOpen S) :
    interior (closure S) = S := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  · rw [hc.interior_closure_eq_interior_of_nonempty_interior (by rwa [ho.interior_eq]), ho.interior_eq]

/-- The common part of two open sets that are the interior of their closure is one too. -/
theorem regular_inter {S T : Set ℝ²} (hS : interior (closure S) = S) (hT : interior (closure T) = T) :
    interior (closure (S ∩ T)) = S ∩ T :=
  Subset.antisymm
    (subset_inter ((interior_mono (closure_mono inter_subset_left)).trans hS.subset)
      ((interior_mono (closure_mono inter_subset_right)).trans hT.subset))
    (interior_maximal subset_closure ((hS ▸ isOpen_interior).inter (hT ▸ isOpen_interior)))

/-- The points where a linear form is less than a number: open and convex. -/
theorem isOpen_halfPlane (a b c : ℝ) : IsOpen {p : ℝ² | a * p 0 + b * p 1 < c} :=
  isOpen_lt (by fun_prop) continuous_const

theorem convex_halfPlane (a b c : ℝ) : Convex ℝ {p : ℝ² | a * p 0 + b * p 1 < c} := by
  intro p hp q hq u v hu hv huv
  simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
  have hv' : v = 1 - u := by linarith
  subst hv'
  rcases hu.eq_or_lt with h | h
  · subst h; simpa using hq
  · nlinarith [mul_lt_mul_of_pos_left hp h, mul_le_mul_of_nonneg_left hq.le hv]

theorem isShape_square : IsShape Square where
  mono s t h p hp := ⟨hp.1, hp.2.1.trans_le h, hp.2.2.1, hp.2.2.2.trans_le h⟩
  empty s hs := by
    ext p; simp only [Square, mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨_, _, _, _⟩; linarith
  nonempty s hs := ⟨!₂[s / 2, s / 2], by simp [Square]; linarith⟩
  similar s hs p := by
    simp only [Square, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨_, _, _, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | positivity | nlinarith
  bounded := ⟨2 * 1, fun p ⟨_, _, _, _⟩ => norm_le_of_coord
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  regular s := by
    have h : Square s = {p | -1 * p 0 + 0 * p 1 < 0} ∩ {p | 1 * p 0 + 0 * p 1 < s} ∩
        ({p | 0 * p 0 + -1 * p 1 < 0} ∩ {p | 0 * p 0 + 1 * p 1 < s}) := by
      ext p; simp [Square, and_assoc]
    rw [h]
    exact regular_of_convex
      (((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)).inter
        ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)))
      (((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)).inter
        ((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)))

theorem isShape_domino : IsShape Domino where
  mono s t h p hp := ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, hp.2.2.2.trans_le h⟩
  empty s hs := by
    ext p; simp only [Domino, mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨_, _, _, _⟩; linarith
  nonempty s hs := ⟨!₂[s, s / 2], by simp [Domino]; refine ⟨hs, ?_, ?_⟩ <;> linarith⟩
  similar s hs p := by
    simp only [Domino, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨_, _, _, _⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | positivity | nlinarith
  bounded := ⟨2 * 2, fun p ⟨_, _, _, _⟩ => norm_le_of_coord
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  regular s := by
    have h : Domino s = {p | -1 * p 0 + 0 * p 1 < 0} ∩ {p | 1 * p 0 + 0 * p 1 < 2 * s} ∩
        ({p | 0 * p 0 + -1 * p 1 < 0} ∩ {p | 0 * p 0 + 1 * p 1 < s}) := by
      ext p; simp [Domino, and_assoc]
    rw [h]
    exact regular_of_convex
      (((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)).inter
        ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)))
      (((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)).inter
        ((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)))

theorem isShape_tan : IsShape Tan where
  mono s t h p hp := ⟨hp.1, hp.2.1, hp.2.2.trans_le h⟩
  empty s hs := by
    ext p; simp only [Tan, mem_ofPred_eq, mem_empty_iff_false, iff_false]; rintro ⟨_, _, _⟩; linarith
  nonempty s hs := ⟨!₂[s / 3, s / 3], by simp [Tan]; constructor <;> linarith⟩
  similar s hs p := by
    simp only [Tan, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨_, _, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> first | positivity | nlinarith
  bounded := ⟨2 * 1, fun p ⟨_, _, _⟩ => norm_le_of_coord
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  regular s := by
    have h : Tan s = {p | -1 * p 0 + 0 * p 1 < 0} ∩ ({p | 0 * p 0 + -1 * p 1 < 0} ∩
        {p | 1 * p 0 + 1 * p 1 < s}) := by
      ext p; simp [Tan]
    rw [h]
    exact regular_of_convex
      ((convex_halfPlane _ _ _).inter ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)))
      ((isOpen_halfPlane _ _ _).inter ((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)))

theorem isShape_lTromino : IsShape LTromino where
  mono s t h p hp := ⟨hp.1, by linarith [hp.2.1], hp.2.2.1, by linarith [hp.2.2.2.1],
    hp.2.2.2.2.imp (·.trans_le h) (·.trans_le h)⟩
  empty s hs := by
    ext p; simp only [LTromino, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _, _, _⟩; linarith
  nonempty s hs := ⟨!₂[s / 2, s / 2], by
    simp [LTromino]; refine ⟨hs, by linarith, hs, by linarith, by linarith⟩⟩
  similar s hs p := by
    simp only [LTromino, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨_, _, _, _, h⟩ <;> refine ⟨?_, ?_, ?_, ?_, h.imp (fun h => ?_) fun h => ?_⟩ <;>
      first | positivity | nlinarith
  bounded := ⟨2 * 2, fun p ⟨_, _, _, _, _⟩ => norm_le_of_coord
    (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)⟩
  regular s := by
    have hopen : IsOpen (LTromino s) := by
      have h : LTromino s = {p | -1 * p 0 + 0 * p 1 < 0} ∩ ({p | 1 * p 0 + 0 * p 1 < 2 * s} ∩
          ({p | 0 * p 0 + -1 * p 1 < 0} ∩ ({p | 0 * p 0 + 1 * p 1 < 2 * s} ∩
            ({p | 1 * p 0 + 0 * p 1 < s} ∪ {p | 0 * p 0 + 1 * p 1 < s})))) := by
        ext p; simp [LTromino]
      rw [h]
      exact (isOpen_halfPlane _ _ _).inter ((isOpen_halfPlane _ _ _).inter
        ((isOpen_halfPlane _ _ _).inter ((isOpen_halfPlane _ _ _).inter
          ((isOpen_halfPlane _ _ _).union (isOpen_halfPlane _ _ _)))))
    refine Subset.antisymm ?_ (interior_maximal subset_closure hopen)
    -- The closure lies in the closed L; a point with a disc around it in the closed L is in the L.
    let K : Set ℝ² := {p | 0 ≤ p 0 ∧ p 0 ≤ 2 * s ∧ 0 ≤ p 1 ∧ p 1 ≤ 2 * s ∧ (p 0 ≤ s ∨ p 1 ≤ s)}
    have hK : IsClosed K := by
      have h0 := continuous_coord 0
      have h1 := continuous_coord 1
      exact (isClosed_le continuous_const h0).inter ((isClosed_le h0 continuous_const).inter
        ((isClosed_le continuous_const h1).inter ((isClosed_le h1 continuous_const).inter
          ((isClosed_le h0 continuous_const).union (isClosed_le h1 continuous_const)))))
    have hsub : closure (LTromino s) ⊆ K := closure_minimal
      (fun p ⟨a, b, c, d, e⟩ => ⟨a.le, b.le, c.le, d.le, e.imp le_of_lt le_of_lt⟩) hK
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p (interior_mono hsub hp)
    have hin : ∀ a b : ℝ, |a| ≤ ε / 4 → |b| ≤ ε / 4 → p + !₂[a, b] ∈ K := by
      intro a b ha hb
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖!₂[a, b]‖ ≤ 2 * (ε / 4) := norm_le_of_coord (by simpa using ha) (by simpa using hb)
        _ < ε := by linarith
    have hpos : |ε / 4| ≤ ε / 4 := by rw [abs_of_pos (by linarith)]
    have hneg : |-(ε / 4)| ≤ ε / 4 := by rw [abs_neg]; exact hpos
    have h1 := hin _ _ hpos hpos
    have h2 := hin _ _ hneg hneg
    simp only [K, mem_ofPred_eq, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    refine ⟨by linarith [h2.1], by linarith [h1.2.1], by linarith [h2.2.2.1], by linarith [h1.2.2.2.1],
      h1.2.2.2.2.imp (fun h => by linarith) fun h => by linarith⟩

theorem isShape_xPentomino : IsShape XPentomino where
  mono s t h p hp := ⟨hp.1.trans_le (by linarith), hp.2.1.trans_le (by linarith),
    hp.2.2.imp (·.trans_le (by linarith)) (·.trans_le (by linarith))⟩
  empty s hs := by
    ext p; simp only [XPentomino, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨_, _, _⟩; linarith [abs_nonneg (p 0)]
  nonempty s hs := ⟨0, by simp [XPentomino, hs]⟩
  similar s hs p := by
    simp only [XPentomino, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    constructor <;> rintro ⟨_, _, h⟩ <;> refine ⟨?_, ?_, h.imp (fun h => ?_) fun h => ?_⟩ <;> nlinarith
  bounded := ⟨2 * 2, fun p ⟨_, _, _⟩ => norm_le_of_coord (by linarith) (by linarith)⟩
  regular s := by
    have h0 := (continuous_coord 0).abs
    have h1 := (continuous_coord 1).abs
    have hopen : IsOpen (XPentomino s) := (isOpen_lt h0 continuous_const).inter ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt h0 continuous_const).union (isOpen_lt h1 continuous_const)))
    refine Subset.antisymm ?_ (interior_maximal subset_closure hopen)
    -- As for the L: a point with a disc around it in the closed X is in the X.
    let K : Set ℝ² := {p | |p 0| ≤ 3 * s / 2 ∧ |p 1| ≤ 3 * s / 2 ∧ (|p 0| ≤ s / 2 ∨ |p 1| ≤ s / 2)}
    have hK : IsClosed K := (isClosed_le h0 continuous_const).inter ((isClosed_le h1 continuous_const).inter
      ((isClosed_le h0 continuous_const).union (isClosed_le h1 continuous_const)))
    have hsub : closure (XPentomino s) ⊆ K := closure_minimal
      (fun p ⟨a, b, c⟩ => ⟨a.le, b.le, c.imp le_of_lt le_of_lt⟩) hK
    intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p (interior_mono hsub hp)
    -- Each coordinate may move away from 0 by ε / 4.
    have away : ∀ x : ℝ, ∃ a, |a| ≤ ε / 4 ∧ |x + a| = |x| + ε / 4 := by
      intro x
      rcases le_total 0 x with h | h
      · exact ⟨ε / 4, by rw [abs_of_pos (by linarith)], by rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]⟩
      · exact ⟨-(ε / 4), by rw [abs_neg, abs_of_pos (by linarith)],
          by rw [abs_of_nonpos h, abs_of_nonpos (by linarith)]; ring⟩
    obtain ⟨a, ha, ha'⟩ := away (p 0)
    obtain ⟨b, hb, hb'⟩ := away (p 1)
    have h : p + !₂[a, b] ∈ K := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      calc ‖!₂[a, b]‖ ≤ 2 * (ε / 4) := norm_le_of_coord (by simpa using ha) (by simpa using hb)
        _ < ε := by linarith
    simp only [K, mem_ofPred_eq, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ha', hb'] at h
    exact ⟨by linarith [h.1], by linarith [h.2.1], h.2.2.imp (fun h => by linarith) fun h => by linarith⟩

/-- An X-pentomino is made of a horizontal bar and of a vertical one. -/
theorem xPentomino_iff_bars {side : ℝ} (hs : 0 < side) (p : ℝ²) :
    p ∈ XPentomino side ↔ (|p 0| < 3 * side / 2 ∧ |p 1| < side / 2) ∨ (|p 0| < side / 2 ∧ |p 1| < 3 * side / 2) := by
  simp only [XPentomino, mem_ofPred_eq]
  constructor
  · rintro ⟨h0, h1, h | h⟩
    · exact Or.inr ⟨h, h1⟩
    · exact Or.inl ⟨h0, h⟩
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨h0, by linarith, Or.inr h1⟩
    · exact ⟨by linarith, h1, Or.inl h0⟩

theorem isShape_tTetromino : IsShape TTetromino where
  mono s t h p hp := ⟨isShape_xPentomino.mono h hp.1, hp.2.trans_le (by linarith)⟩
  empty s hs := by
    ext p; simp only [TTetromino, mem_ofPred_eq, isShape_xPentomino.empty s hs, mem_empty_iff_false, false_and]
  nonempty s hs := ⟨0, by simp [XPentomino, hs], by simp [hs]⟩
  similar s hs p := by
    simp only [TTetromino, mem_ofPred_eq, isShape_xPentomino.similar s hs p, PiLp.smul_apply, smul_eq_mul]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h, by nlinarith⟩
  bounded := isShape_xPentomino.bounded.imp fun _ h p hp => h p hp.1
  regular s := by
    have h : TTetromino s = XPentomino s ∩ {p | 0 * p 0 + 1 * p 1 < s / 2} := by
      ext p; simp only [TTetromino, mem_inter_iff, mem_ofPred_eq, zero_mul, one_mul, zero_add]
    rw [h]
    exact regular_inter (isShape_xPentomino.regular s) (regular_of_convex (convex_halfPlane _ _ _) (isOpen_halfPlane _ _ _))

/-- A T is made of a horizontal bar and of a vertical one below its middle. -/
theorem tTetromino_iff_bars {side : ℝ} (hs : 0 < side) (p : ℝ²) : p ∈ TTetromino side ↔
    (|p 0| < 3 * side / 2 ∧ |p 1| < side / 2) ∨ (|p 0| < side / 2 ∧ -(3 * side / 2) < p 1 ∧ p 1 < side / 2) := by
  simp only [TTetromino, mem_ofPred_eq, xPentomino_iff_bars hs, abs_lt]
  constructor
  · rintro ⟨h | ⟨h, h', _⟩, h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, h', h2⟩
  · rintro (h | ⟨h, h', h2⟩)
    · exact ⟨Or.inl h, h.2.2⟩
    · exact ⟨Or.inr ⟨h, h', by linarith⟩, h2⟩

theorem isShape_circle : IsShape fun r => Circle (Real.toNNReal r) where
  mono s t h p hp := by
    simp only [Circle, mem_ofPred_eq] at hp ⊢
    have : (Real.toNNReal s : ℝ) ≤ Real.toNNReal t := by exact_mod_cast Real.toNNReal_le_toNNReal h
    nlinarith [(Real.toNNReal s).coe_nonneg]
  empty s hs := by
    ext p; simp only [Circle, Real.toNNReal_of_nonpos hs, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    simp only [NNReal.coe_zero]; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  nonempty s hs := ⟨0, by simp [Circle, hs]⟩
  similar s hs p := by
    simp only [Circle, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, Real.coe_toNNReal s hs.le, Real.toNNReal_one,
      NNReal.coe_one]
    have hs2 : 0 < s ^ 2 := by positivity
    constructor <;> intro h <;> nlinarith
  bounded := ⟨2 * 1, fun p hp => by
    simp only [Circle, mem_ofPred_eq, Real.toNNReal_one, NNReal.coe_one] at hp
    exact norm_le_of_coord (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 1)]) one_pos.le |> abs_le.2)
      (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (p 0)]) one_pos.le |> abs_le.2)⟩
  regular s := by
    have hr : 0 ≤ (Real.toNNReal s : ℝ) := (Real.toNNReal s).coe_nonneg
    have h : Circle (Real.toNNReal s) = Metric.ball (0 : ℝ²) (Real.toNNReal s : ℝ) := by
      ext p
      rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Circle, mem_ofPred_eq, Real.norm_eq_abs, sq_abs]
      constructor
      · intro hp
        have hr' : 0 < (Real.toNNReal s : ℝ) := by
          rcases hr.eq_or_lt with h0 | h0
          · exfalso; rw [← h0] at hp; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
          · exact h0
        exact (Real.sqrt_lt' hr').2 hp
      · intro hp
        exact (Real.sqrt_lt' ((Real.sqrt_nonneg _).trans_lt hp)).1 hp
    change interior (closure (Circle (Real.toNNReal s))) = Circle (Real.toNNReal s)
    rw [h]
    exact regular_of_convex (convex_ball _ _) Metric.isOpen_ball

theorem isShape_semicircle : IsShape fun r => Semicircle (Real.toNNReal r) where
  mono s t h p hp := ⟨isShape_circle.mono h hp.1, hp.2⟩
  empty s hs := by
    ext p; simp only [Semicircle, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hp => (isShape_circle.empty s hs).subset hp.1
  nonempty s hs := ⟨!₂[0, s / 2], by simp [Semicircle, Circle, hs, hs.le]; nlinarith⟩
  similar s hs p := by
    simp only [Semicircle, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]
    exact and_congr (isShape_circle.similar s hs p) Iff.rfl
  bounded := isShape_circle.bounded.imp fun _ h p hp => h p hp.1
  regular s := by
    have h : Semicircle (Real.toNNReal s) = Circle (Real.toNNReal s) ∩ {p | 0 * p 0 + -1 * p 1 < 0} := by
      ext p; simp [Semicircle]
    change interior (closure (Semicircle (Real.toNNReal s))) = Semicircle (Real.toNNReal s)
    rw [h]
    exact regular_inter (isShape_circle.regular s) (regular_of_convex (convex_halfPlane _ _ _) (isOpen_halfPlane _ _ _))

theorem isShape_quarterCircle : IsShape fun r => QuarterCircle (Real.toNNReal r) where
  mono s t h p hp := ⟨isShape_circle.mono h hp.1, hp.2⟩
  empty s hs := by
    ext p; simp only [QuarterCircle, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    exact fun hp => (isShape_circle.empty s hs).subset hp.1
  nonempty s hs := ⟨!₂[s / 2, s / 2], by simp [QuarterCircle, Circle, hs, hs.le]; nlinarith⟩
  similar s hs p := by
    simp only [QuarterCircle, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left hs]
    exact and_congr (isShape_circle.similar s hs p) Iff.rfl
  bounded := isShape_circle.bounded.imp fun _ h p hp => h p hp.1
  regular s := by
    have h : QuarterCircle (Real.toNNReal s) = Circle (Real.toNNReal s) ∩
        ({p | -1 * p 0 + 0 * p 1 < 0} ∩ {p | 0 * p 0 + -1 * p 1 < 0}) := by
      ext p; simp [QuarterCircle]; tauto
    change interior (closure (QuarterCircle (Real.toNNReal s))) = QuarterCircle (Real.toNNReal s)
    rw [h]
    exact regular_inter (isShape_circle.regular s) (regular_of_convex
      ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)) ((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)))

/-! ## Regular polygons -/

/-- Some side of the polygon faces the point `p`, up to half the angle between two sides. -/
theorem exists_facing_side {k : ℕ} (hk : 3 ≤ k) (p : ℝ²) :
    ∃ i : Fin k, ‖p‖ * Real.cos (Real.pi / k) ≤
      p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hpi := Real.pi_pos
  let z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖p‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Complex.norm_eq_sqrt_sq_add_sq]
    simp [z, sq_abs]
  let θ := Complex.arg z
  have h0 : p 0 = ‖z‖ * Real.cos θ := (Complex.norm_mul_cos_arg z).symm
  have h1 : p 1 = ‖z‖ * Real.sin θ := (Complex.norm_mul_sin_arg z).symm
  let x : ℝ := θ * k / (2 * Real.pi)
  let j : ℤ := round x
  have hkz : (0 : ℤ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨⟨(j % k).toNat, by have := Int.emod_lt_of_pos j hkz; have := Int.emod_nonneg j hkz.ne'; omega⟩, ?_⟩
  have hi : (((j % k).toNat : ℕ) : ℝ) = j - k * ((j / k : ℤ) : ℝ) := by
    have h : (((j % k).toNat : ℕ) : ℤ) = j - k * (j / k) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg j hkz.ne')]; have := Int.emod_add_mul_ediv j k; linarith
    exact_mod_cast h
  have key : p 0 * Real.cos (2 * Real.pi * ((j % k).toNat : ℕ) / k)
      + p 1 * Real.sin (2 * Real.pi * ((j % k).toNat : ℕ) / k) = ‖z‖ * Real.cos (θ - 2 * Real.pi * j / k) := by
    have ha : θ - 2 * Real.pi * ((j % k).toNat : ℕ) / k
        = θ - 2 * Real.pi * j / k + ((j / k : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [hi]; field_simp; ring
    rw [← Real.cos_add_int_mul_two_pi (θ - 2 * Real.pi * j / k) (j / k), ← ha, Real.cos_sub, h0, h1]; ring
  rw [hz]
  change _ ≤ p 0 * Real.cos (2 * Real.pi * ((j % k).toNat : ℕ) / k) + p 1 * Real.sin (2 * Real.pi * ((j % k).toNat : ℕ) / k)
  rw [key]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  have hd : |θ - 2 * Real.pi * j / k| ≤ Real.pi / k := by
    have h : θ - 2 * Real.pi * j / k = (x - j) * (2 * Real.pi / k) := by simp only [x]; field_simp
    rw [h, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi / k)]
    calc |x - j| * (2 * Real.pi / k) ≤ 1 / 2 * (2 * Real.pi / k) :=
          mul_le_mul_of_nonneg_right (abs_sub_round x) (by positivity)
      _ = Real.pi / k := by ring
  rw [← Real.cos_abs (θ - 2 * Real.pi * j / k)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (div_le_self hpi.le (by exact_mod_cast (by omega : 1 ≤ k))) hd

theorem angle_bounds {k : ℕ} (hk : 3 ≤ k) : 0 < Real.pi / k ∧ Real.pi / k < Real.pi / 2 := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨by positivity, div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)⟩

theorem isShape_regularPolygon {k : ℕ} (hk : 3 ≤ k) : IsShape (RegularPolygon k) := by
  obtain ⟨hθ, hθ'⟩ := angle_bounds hk
  have hcos : 0 < Real.cos (Real.pi / k) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have htan : 0 < 2 * Real.tan (Real.pi / k) := by have := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'; linarith
  exact
  { mono := fun s t h p hp i => (hp i).trans_le (div_le_div_of_nonneg_right h htan.le)
    empty := fun s hs => by
      ext p; simp only [mem_empty_iff_false, iff_false]
      intro hp
      obtain ⟨i, hi⟩ := exists_facing_side hk p
      have := hi.trans_lt (hp i)
      have := div_nonpos_of_nonpos_of_nonneg hs htan.le
      nlinarith [mul_nonneg (norm_nonneg p) hcos.le]
    nonempty := fun s hs => ⟨0, fun i => by simpa using div_pos hs htan⟩
    similar := fun s hs p => by
      refine forall_congr' fun i => ?_
      simp only [PiLp.smul_apply, smul_eq_mul]
      have h : s * p 0 * Real.cos (2 * Real.pi * i / k) + s * p 1 * Real.sin (2 * Real.pi * i / k)
        = s * (p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)) := by ring
      have h' : s / (2 * Real.tan (Real.pi / k)) = s * (1 / (2 * Real.tan (Real.pi / k))) := by ring
      rw [h, h']
      exact mul_lt_mul_iff_right₀ hs
    bounded := ⟨1 / (2 * Real.tan (Real.pi / k)) / Real.cos (Real.pi / k), fun p hp => by
      obtain ⟨i, hi⟩ := exists_facing_side hk p
      exact (le_div_iff₀ hcos).2 (hi.trans (hp i).le)⟩
    regular := fun s => by
      have h : RegularPolygon k s = ⋂ i : Fin k, {p : ℝ² | Real.cos (2 * Real.pi * i / k) * p 0
          + Real.sin (2 * Real.pi * i / k) * p 1 < s / (2 * Real.tan (Real.pi / k))} := by
        ext p; simp only [RegularPolygon, mem_ofPred_eq, mem_iInter, mul_comm]
      rw [h]
      exact regular_of_convex (convex_iInter fun i => convex_halfPlane _ _ _)
        (isOpen_iInter_of_finite fun i => isOpen_halfPlane _ _ _) }

/-- The `j`-th vertex of the regular polygon with `k` sides of length `side`. -/
noncomputable def vertex (k : ℕ) (side : ℝ) (j : ℕ) : ℝ² :=
  !₂[side / (2 * Real.sin (Real.pi / k)) * Real.cos ((2 * j + 1) * (Real.pi / k)),
     side / (2 * Real.sin (Real.pi / k)) * Real.sin ((2 * j + 1) * (Real.pi / k))]

/-- An odd multiple of `π / k` is at least `π / k` away from every multiple of `2 π`. -/
theorem cos_odd_mul_le {k : ℕ} (hk : 3 ≤ k) (m : ℤ) :
    Real.cos ((2 * m + 1) * (Real.pi / k)) ≤ Real.cos (Real.pi / k) := by
  have hkz : (0 : ℤ) < k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hkz
  have hpi := Real.pi_pos
  obtain ⟨hθ, hθ'⟩ := angle_bounds hk
  have h1 := Int.emod_nonneg m hkz.ne'
  have h2 := Int.emod_lt_of_pos m hkz
  have h3 : (m : ℝ) = (m % k : ℤ) + k * (m / k : ℤ) := by exact_mod_cast (Int.emod_add_mul_ediv m k).symm
  have h4 : (2 * m + 1) * (Real.pi / k)
      = (2 * (m % k : ℤ) + 1) * (Real.pi / k) + ((m / k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [h3]; field_simp; ring
  rw [h4, Real.cos_add_int_mul_two_pi]
  set r : ℤ := m % k
  have hr0 : (0 : ℝ) ≤ r := by exact_mod_cast h1
  have hr1 : (r : ℝ) + 1 ≤ k := by exact_mod_cast h2
  have hkk : (k : ℝ) * (Real.pi / k) = Real.pi := by field_simp
  rcases le_total ((2 * (r : ℝ) + 1) * (Real.pi / k)) Real.pi with h | h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le h (by nlinarith)
  · rw [← Real.cos_two_pi_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (by linarith) (by nlinarith)

/-- `RegularPolygon k side` is what its name says: each vertex lies on two consecutive sides
and on the right side of all the others, and two consecutive vertices are at distance `side`. -/
theorem regularPolygon_vertices {k : ℕ} (hk : 3 ≤ k) {side : ℝ} (hs : 0 < side) (j : ℕ) :
    (∀ i : ℕ, vertex k side j 0 * Real.cos (2 * Real.pi * i / k)
        + vertex k side j 1 * Real.sin (2 * Real.pi * i / k) ≤ side / (2 * Real.tan (Real.pi / k))) ∧
    vertex k side j 0 * Real.cos (2 * Real.pi * j / k)
        + vertex k side j 1 * Real.sin (2 * Real.pi * j / k) = side / (2 * Real.tan (Real.pi / k)) ∧
    vertex k side j 0 * Real.cos (2 * Real.pi * (j + 1 : ℕ) / k)
        + vertex k side j 1 * Real.sin (2 * Real.pi * (j + 1 : ℕ) / k) = side / (2 * Real.tan (Real.pi / k)) ∧
    dist (vertex k side j) (vertex k side (j + 1)) = side := by
  obtain ⟨hθ, hθ'⟩ := angle_bounds hk
  have hsin : 0 < Real.sin (Real.pi / k) := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos (Real.pi / k) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ'⟩
  have hR : 0 < side / (2 * Real.sin (Real.pi / k)) := by positivity
  have hap : side / (2 * Real.tan (Real.pi / k)) = side / (2 * Real.sin (Real.pi / k)) * Real.cos (Real.pi / k) := by
    rw [Real.tan_eq_sin_div_cos]; field_simp
  have key : ∀ i : ℕ, vertex k side j 0 * Real.cos (2 * Real.pi * i / k)
      + vertex k side j 1 * Real.sin (2 * Real.pi * i / k)
      = side / (2 * Real.sin (Real.pi / k)) * Real.cos ((2 * ((j - i : ℤ) : ℝ) + 1) * (Real.pi / k)) := by
    intro i
    have : (2 * ((j - i : ℤ) : ℝ) + 1) * (Real.pi / k) = (2 * j + 1) * (Real.pi / k) - 2 * Real.pi * i / k := by
      push_cast; ring
    rw [this, Real.cos_sub]; simp [vertex]; ring
  refine ⟨fun i => ?_, ?_, ?_, ?_⟩
  · rw [key, hap]; exact mul_le_mul_of_nonneg_left (cos_odd_mul_le hk _) hR.le
  · rw [key, hap]; simp
  · rw [key, hap]
    have : (2 * ((j - (j + 1 : ℕ) : ℤ) : ℝ) + 1) * (Real.pi / k) = -(Real.pi / k) := by push_cast; ring
    rw [this, Real.cos_neg]
  · have ha : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (Real.pi / k) = (2 * j + 1) * (Real.pi / k) + 2 * (Real.pi / k) := by
      push_cast; ring
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [vertex, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs]
    rw [ha, Real.cos_add, Real.sin_add, Real.cos_two_mul, Real.sin_two_mul]
    set c := Real.cos (Real.pi / k)
    set d := Real.sin (Real.pi / k)
    set C := Real.cos ((2 * j + 1) * (Real.pi / k))
    set D := Real.sin ((2 * j + 1) * (Real.pi / k))
    have e1 : c ^ 2 + d ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have e2 : C ^ 2 + D ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos hs]
    have e3 : side = side / (2 * d) * (2 * d) := by field_simp
    set R := side / (2 * d)
    have e4 : c ^ 2 = 1 - d ^ 2 := by linarith
    have e5 : (R * C - R * (C * (2 * c ^ 2 - 1) - D * (2 * d * c))) ^ 2
        + (R * D - R * (D * (2 * c ^ 2 - 1) + C * (2 * d * c))) ^ 2 = R ^ 2 * (C ^ 2 + D ^ 2) * (4 * d ^ 2) := by
      have : (R * C - R * (C * (2 * c ^ 2 - 1) - D * (2 * d * c))) ^ 2
        + (R * D - R * (D * (2 * c ^ 2 - 1) + C * (2 * d * c))) ^ 2
          = R ^ 2 * (C ^ 2 + D ^ 2) * ((2 - 2 * c ^ 2) ^ 2 + 4 * d ^ 2 * c ^ 2) := by ring
      rw [this, e4]; ring
    rw [e5, e2]
    calc side * side = (R * (2 * d)) * (R * (2 * d)) := by rw [← e3]
      _ = _ := by ring

/-- With four sides, the regular polygon is the square, moved by half a side. -/
theorem regularPolygon_four (side : ℝ) (p : ℝ²) :
    p ∈ RegularPolygon 4 side ↔ p + !₂[side / 2, side / 2] ∈ Square side := by
  have e0 : 2 * Real.pi * ((0 : Fin 4) : ℕ) / (4 : ℕ) = 0 := by simp
  have e1 : 2 * Real.pi * ((1 : Fin 4) : ℕ) / (4 : ℕ) = Real.pi / 2 := by simp; ring
  have e2 : 2 * Real.pi * ((2 : Fin 4) : ℕ) / (4 : ℕ) = Real.pi := by simp; ring
  have e3 : 2 * Real.pi * ((3 : Fin 4) : ℕ) / (4 : ℕ) = -(Real.pi / 2) + 2 * Real.pi := by simp; ring
  simp only [RegularPolygon, Square, mem_ofPred_eq, Fin.forall_fin_succ, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, e0, e1, e2,
    show (Fin.succ (2 : Fin 3) : Fin 4) = 3 from rfl, e3, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-! ## The two free containers -/

/-- An ellipse is an open convex set. -/
theorem regular_ellipse (a b : ℝ) : interior (closure (Ellipse a b)) = Ellipse a b := by
  refine regular_of_convex ?_ ?_
  · intro p hp q hq u v hu hv huv
    simp only [Ellipse, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
    have hv' : v = 1 - u := by linarith
    subst hv'
    have h0 : (u * p 0 + (1 - u) * q 0) / a = u * (p 0 / a) + (1 - u) * (q 0 / a) := by ring
    have h1 : (u * p 1 + (1 - u) * q 1) / b = u * (p 1 / b) + (1 - u) * (q 1 / b) := by ring
    rw [h0, h1]
    generalize p 0 / a = x at *
    generalize p 1 / b = y at *
    generalize q 0 / a = z at *
    generalize q 1 / b = w at *
    have key : (u * x + (1 - u) * z) ^ 2 + (u * y + (1 - u) * w) ^ 2
        = u * (x ^ 2 + y ^ 2) + (1 - u) * (z ^ 2 + w ^ 2) - u * (1 - u) * ((x - z) ^ 2 + (y - w) ^ 2) := by ring
    have h2 : 0 ≤ u * (1 - u) * ((x - z) ^ 2 + (y - w) ^ 2) := by positivity
    rw [key]
    rcases hu.eq_or_lt with h | h
    · subst h; linarith
    · nlinarith [mul_lt_mul_of_pos_left hp h, mul_le_mul_of_nonneg_left hq.le hv]
  · exact isOpen_lt (by fun_prop) continuous_const

/-- With equal half axes, it is a circle. -/
theorem ellipse_self {r : ℝ} (hr : 0 < r) : Ellipse r r = Circle (Real.toNNReal r) := by
  ext p
  simp only [Ellipse, Circle, mem_ofPred_eq, Real.coe_toNNReal r hr.le, div_pow, ← add_div]
  exact div_lt_one (by positivity)

/-- An ellipse is a circle of radius 1, stretched `a` times along the first axis and `b` times along the second one. -/
theorem ellipse_iff_stretched {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : ℝ²) : !₂[a * p 0, b * p 1] ∈ Ellipse a b ↔ p ∈ Circle 1 := by
  simp [Ellipse, Circle, mul_div_cancel_left₀, ha.ne', hb.ne']

/-- A triangle is an open convex set. -/
theorem regular_triangle (base foot height : ℝ) : interior (closure (Triangle base foot height)) = Triangle base foot height := by
  have h : Triangle base foot height = {p | 0 * p 0 + -1 * p 1 < 0} ∩ ({p | -height * p 0 + foot * p 1 < 0} ∩
      {p | height * p 0 + (base - foot) * p 1 < height * base}) := by
    ext p; simp only [Triangle, mem_inter_iff, mem_ofPred_eq]
    constructor <;> rintro ⟨_, _, _⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
  rw [h]
  exact regular_of_convex
    ((convex_halfPlane _ _ _).inter ((convex_halfPlane _ _ _).inter (convex_halfPlane _ _ _)))
    ((isOpen_halfPlane _ _ _).inter ((isOpen_halfPlane _ _ _).inter (isOpen_halfPlane _ _ _)))

/-- `Triangle base foot height` is what is inside of the corners `(0, 0)`, `(base, 0)` and `(foot, height)`: its points
are their averages, with positive weights. -/
theorem triangle_iff_corners {base foot height : ℝ} (hb : 0 < base) (hh : 0 < height) (p : ℝ²) :
    p ∈ Triangle base foot height ↔ ∃ u v w : ℝ, 0 < u ∧ 0 < v ∧ 0 < w ∧ u + v + w = 1 ∧
      p 0 = u * 0 + v * base + w * foot ∧ p 1 = u * 0 + v * 0 + w * height := by
  simp only [Triangle, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(height * base - height * p 0 - (base - foot) * p 1) / (height * base), (height * p 0 - foot * p 1) / (height * base),
      p 1 / height, div_pos (by linarith) (by positivity), div_pos (by linarith) (by positivity), by positivity, ?_, ?_, ?_⟩ <;>
      field_simp <;> ring
  · rintro ⟨u, v, w, hu, hv, hw, h, h0, h1⟩
    have hu' : u = 1 - v - w := by linarith
    subst hu'
    rw [h0, h1]
    refine ⟨by linarith [mul_pos hw hh], by nlinarith [mul_pos hv (mul_pos hh hb)], by nlinarith [mul_pos hu (mul_pos hh hb)]⟩

/-- With two equal sides at a right angle, it is a tan. -/
theorem triangle_tan {leg : ℝ} (h : 0 < leg) : Triangle leg 0 leg = Tan leg := by
  ext p
  simp only [Triangle, Tan, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by nlinarith, h1, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h2, by nlinarith [mul_pos h h1], by nlinarith⟩

/-! ## Packings -/

/-- Packing shapes without their borders is packing the closed shapes with disjoint
interiors: the pieces may touch each other and the walls. -/
theorem packing_iff_closed {n : ℕ} {P C : Set ℝ²} (hP : interior (closure P) = P) (hC : interior (closure C) = C) :
    Nonempty (Packing n P C) ↔ ∃ f : Fin n → (ℝ² ≃ᵢ ℝ²), (∀ i, f i '' closure P ⊆ closure C) ∧
      Pairwise fun i j => Disjoint (interior (f i '' closure P)) (interior (f j '' closure P)) := by
  have himage : ∀ f : ℝ² ≃ᵢ ℝ², interior (f '' closure P) = f '' P := by
    intro f
    have := f.toHomeomorph.image_interior (closure P)
    simp only [IsometryEquiv.coe_toHomeomorph] at this
    rw [← this, hP]
  have hinside : ∀ f : ℝ² ≃ᵢ ℝ², f '' closure P ⊆ closure C ↔ f '' P ⊆ C := by
    intro f
    constructor
    · intro h; rw [← himage f, ← hC]; exact interior_mono h
    · intro h
      have := f.toHomeomorph.image_closure P
      simp only [IsometryEquiv.coe_toHomeomorph] at this
      rw [this]; exact closure_mono h
  constructor
  · rintro ⟨q⟩
    exact ⟨q.embeddings, fun i => (hinside _).2 (q.inside i), fun i j h => by
      simpa only [himage] using q.disjoint h⟩
  · rintro ⟨f, h1, h2⟩
    exact ⟨⟨f, fun i j h => by simpa only [himage] using h2 h, fun i => (hinside _).1 (h1 i)⟩⟩

/-- A container larger than one that holds the pieces holds them too. -/
theorem packing_mono {n : ℕ} {P : Set ℝ²} {C : ℝ → Set ℝ²} (hC : IsShape C) {s t : ℝ} (h : s ≤ t)
    (q : Nonempty (Packing n P (C s))) : Nonempty (Packing n P (C t)) :=
  q.map fun q => ⟨q.embeddings, q.disjoint, fun i => (q.inside i).trans (hC.mono h)⟩

/-- The size of a container that holds something is positive. -/
theorem size_pos {n : ℕ} (hn : 0 < n) {P C : ℝ → Set ℝ²} (hP : IsShape P) (hC : IsShape C) {s : ℝ}
    (q : Nonempty (Packing n (P 1) (C s))) : 0 < s := by
  by_contra h
  obtain ⟨q⟩ := q
  obtain ⟨p, hp⟩ := hP.nonempty 1 one_pos
  have hin : q.embeddings ⟨0, hn⟩ p ∈ C s := q.inside ⟨0, hn⟩ (mem_image_of_mem _ hp)
  exact (hC.empty s (not_lt.1 h)).subset hin

end SquarePacking

#print axioms SquarePacking.isShape_square
#print axioms SquarePacking.isShape_circle
#print axioms SquarePacking.isShape_semicircle
#print axioms SquarePacking.isShape_quarterCircle
#print axioms SquarePacking.isShape_domino
#print axioms SquarePacking.isShape_tan
#print axioms SquarePacking.isShape_lTromino
#print axioms SquarePacking.isShape_xPentomino
#print axioms SquarePacking.xPentomino_iff_bars
#print axioms SquarePacking.isShape_tTetromino
#print axioms SquarePacking.tTetromino_iff_bars
#print axioms SquarePacking.isShape_regularPolygon
#print axioms SquarePacking.regularPolygon_vertices
#print axioms SquarePacking.regularPolygon_four
#print axioms SquarePacking.regular_ellipse
#print axioms SquarePacking.ellipse_self
#print axioms SquarePacking.ellipse_iff_stretched
#print axioms SquarePacking.regular_triangle
#print axioms SquarePacking.triangle_iff_corners
#print axioms SquarePacking.triangle_tan
#print axioms SquarePacking.packing_iff_closed
#print axioms SquarePacking.packing_mono
#print axioms SquarePacking.size_pos
