import All
import Lean

/-! Prints every statement of All.lean as Lean understood it, for tools/check_lean_statements.py. -/
open Lean

/-- Which arguments of a constant are instances (found by Lean, nothing to read in them). -/
partial def instances (type : Expr) (acc : Array Bool := #[]) : Array Bool :=
  match type with
  | .forallE _ _ b bi => instances b (acc.push (bi == .instImplicit))
  | _ => acc

partial def dump (env : Environment) (e : Expr) : String :=
  match e with
  | .mdata _ e => dump env e
  | .lit (.natVal n) => toString n
  | .bvar i => s!"#{i}"
  | .const n _ => n.toString
  | .lam _ t b _ => s!"(fun {dump env t} {dump env b})"
  | .app .. =>
    let f := e.getAppFn
    let hidden := match f with
      | .const n _ => match env.find? n with
        | some (c : ConstantInfo) => instances (ConstantInfo.type c)
        | none => #[]
      | _ => #[]
    let args := (e.getAppArgs.mapIdx fun i a => (hidden.getD i false, a)).filter (!·.1)
    "(" ++ " ".intercalate (dump env f :: args.toList.map (dump env ·.2)) ++ ")"
  | _ => "?"

run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `All | throwError "All is not imported"
  for c in env.header.moduleData[i.toNat]!.constants do
    match c with
    | .thmInfo _ | .axiomInfo _ =>
      if c.name.getPrefix == `SquarePacking then
        IO.println s!"{c.name.getString!}\t{dump env c.type}"
    | _ => pure ()
