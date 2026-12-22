/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

`Square`, `Circle` and `Packing` are copied word for word from Formal Conjectures
(google-deepmind/formal-conjectures, FormalConjectures/Wikipedia/SquarePacking.lean,
commit d4399c9755950c03b62b547218037120d8d73865). The other shapes were added by
Packing Arena on the same model.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

open scoped NNReal

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace SquarePacking

/--
A square of a particular side length as a subset of the Euclidean plane.
Not including border, so that squares that touch at the border are disjoint,
but a square internal to another shape is a subset of that shape.
-/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/--
A circle of a particular radius as a subset of the Euclidean plane.
The radius is a nonnegative real, so that `Circle r` is always the disc of radius $r$.
Not including border, so that circles that touch at the border are disjoint,
but a circle internal to another shape is a subset of that shape.
-/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- A domino, the rectangle of sides `2 * side` and `side`, without its border. -/
def Domino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < side}

/-- A tan, the right triangle whose two legs have length `leg`, without its border. -/
def Tan (leg : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < leg}

/-- An L-tromino, the square of side `2 * side` minus one of its four quarters,
without its border: three squares of side `side`. -/
def LTromino (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < 2 * side ∧ 0 < p 1 ∧ p 1 < 2 * side ∧ (p 0 < side ∨ p 1 < side)}

/-- The regular polygon with `k` sides of length `side`, without its border: the points
that are, in the direction of each side, closer to the centre than that side. -/
def RegularPolygon (k : ℕ) (side : ℝ) : Set ℝ² :=
  {p : ℝ² | ∀ i : Fin k,
    p 0 * Real.cos (2 * Real.pi * i / k) + p 1 * Real.sin (2 * Real.pi * i / k)
      < side / (2 * Real.tan (Real.pi / k))}

/--
A structure representing a packing of `n` isometric embeddings
of a set `s` inside a (presumably larger) set `S`.
-/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  /-- The isometric equivalences
  that represent the transformations of the base shape to their locations in the packing. -/
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  /-- The images of the embeddings are pairwise disjoint -/
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  /-- The images of the embeddings are all inside the larger set `S` -/
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/-! A square has area 1, so four of them need a container of area 4. -/

open MeasureTheory Set

theorem measurableSet_square (s : ℝ) : MeasurableSet (Square s) := by
  have h0 : Measurable fun p : ℝ² => p 0 := by fun_prop
  have h1 : Measurable fun p : ℝ² => p 1 := by fun_prop
  exact ((measurableSet_lt measurable_const h0).inter ((measurableSet_lt h0 measurable_const).inter
    ((measurableSet_lt measurable_const h1).inter (measurableSet_lt h1 measurable_const))))

theorem volume_square (s : ℝ) : volume (Square s) = ENNReal.ofReal s * ENNReal.ofReal s := by
  have h : Square s = WithLp.ofLp ⁻¹' (univ.pi fun _ : Fin 2 => Ioo 0 s) := by
    ext p
    simp only [Square, mem_ofPred_eq, mem_preimage, mem_pi, mem_univ, true_imp_iff, Fin.forall_fin_two, mem_Ioo]
    tauto
  rw [h, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).nullMeasurableSet, Real.volume_pi_Ioo]
  simp [sq]

theorem image_eq (f : ℝ² ≃ᵢ ℝ²) (S : Set ℝ²) :
    f '' S = (fun x => f 0 + x) '' (f.toRealAffineIsometryEquiv.linearIsometryEquiv '' S) := by
  rw [image_image]
  refine image_congr fun x _ => ?_
  have h := f.toRealAffineIsometryEquiv.map_vadd (0 : ℝ²) x
  simp only [IsometryEquiv.coeFn_toRealAffineIsometryEquiv, vadd_eq_add, add_zero] at h
  rw [h, add_comm]

theorem volume_image (f : ℝ² ≃ᵢ ℝ²) (S : Set ℝ²) : volume (f '' S) = volume S := by
  rw [image_eq f S, image_add_left, measure_preimage_add]
  set L := f.toRealAffineIsometryEquiv.linearIsometryEquiv
  have h : L '' S = L.symm ⁻¹' S := L.toEquiv.image_eq_preimage_symm S
  rw [h]
  exact L.symm.measurePreserving.measure_preimage_emb L.symm.toHomeomorph.measurableEmbedding S

theorem measurableSet_image (f : ℝ² ≃ᵢ ℝ²) {S : Set ℝ²} (h : MeasurableSet S) : MeasurableSet (f '' S) :=
  f.toHomeomorph.measurableEmbedding.measurableSet_image.2 h

theorem area_le {n : ℕ} {s : ℝ} (q : Packing n (Square 1) (Square s)) :
    (n : ENNReal) ≤ ENNReal.ofReal s * ENNReal.ofReal s := by
  rw [← volume_square]
  calc (n : ENNReal) = ∑ i : Fin n, volume (q.embeddings i '' Square 1) := by
        simp [volume_image, volume_square]
    _ = volume (⋃ i, q.embeddings i '' Square 1) := by
        rw [measure_iUnion (fun i j h => q.disjoint h) fun i => measurableSet_image _ (measurableSet_square 1),
          tsum_fintype]
    _ ≤ volume (Square s) := measure_mono (iUnion_subset q.inside)

/-- The square whose bottom left corner is at `v`. -/
noncomputable def moved (v : ℝ²) : ℝ² ≃ᵢ ℝ² := IsometryEquiv.addRight v

theorem mem_moved (a b : ℝ) (p : ℝ²) :
    p ∈ moved !₂[a, b] '' Square 1 ↔ a < p 0 ∧ p 0 < a + 1 ∧ b < p 1 ∧ p 1 < b + 1 := by
  constructor
  · rintro ⟨x, ⟨h1, h2, h3, h4⟩, rfl⟩
    simp only [moved, IsometryEquiv.addRight_apply, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨p - !₂[a, b], ?_, by simp [moved]⟩
    simp only [Square, mem_ofPred_eq, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem squinsqu_4_optimal :
    IsLeast
      {s : ℝ | Nonempty (Packing 4 (Square 1) (Square s))} 2 := by
  constructor
  · let a : Fin 4 → ℝ := ![0, 1, 0, 1]
    let b : Fin 4 → ℝ := ![0, 0, 1, 1]
    refine ⟨⟨fun i => moved !₂[a i, b i], ?_, ?_⟩⟩
    · intro i j h
      refine disjoint_left.2 fun p hp hq => ?_
      rw [mem_moved] at hp hq
      obtain ⟨h1, h2, h3, h4⟩ := hp
      obtain ⟨k1, k2, k3, k4⟩ := hq
      fin_cases i <;> fin_cases j <;> simp [a, b] at h h1 h2 h3 h4 k1 k2 k3 k4 <;> linarith
    · intro i p hp
      rw [mem_moved] at hp
      obtain ⟨h1, h2, h3, h4⟩ := hp
      fin_cases i <;> simp [a, b] at h1 h2 h3 h4 <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro s ⟨q⟩
    have h := area_le q
    by_contra hs
    have h2 : ENNReal.ofReal s < 2 := by
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]
      exact (ENNReal.ofReal_lt_ofReal_iff two_pos).2 (not_le.1 hs)
    have h3 : ENNReal.ofReal s * ENNReal.ofReal s < 2 * 2 := ENNReal.mul_lt_mul h2 h2
    have h4 : (2 : ENNReal) * 2 = (4 : ℕ) := by norm_num
    rw [h4] at h3
    exact absurd h (not_le.2 h3)

end SquarePacking
