/-
# Check of all formalized results, in the order of the paper

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "label" name₁ name₂ …` names a result (by its LaTeX label in
the paper and corrigendum) and the Lean theorems that prove it. For each line, Lean checks that every
theorem is fully proved and uses only the three standard axioms of Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). A `sorry` or any other axiom gives an error.
-/
import WealthImpossibility

open Lean Elab Command WealthImpossibility

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "label" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"



/-! Section 2: tail thickness via the moment generating function -/
#paper "Remark after Definition 1 (Pareto lower bound ⇒ heavy tail)" mgfE_eq_top_of_pareto_lower_bound not_lightTailed_of_pareto_lower_bound
#paper "lem:exptail" prob_gt_le_mgfE_mul_exp
#paper "eq. (expdecay)" eventually_prob_gt_le_exp
#paper "uniform exponential tail bound" prob_gt_le_unifMgf_mul_exp
#paper "thm:tailbound (i)" tailbound_bounded
#paper "thm:tailbound (ii)" tailbound_light
#paper "thm:tailbound (iii)" tailbound_heavy one_le_unifPolyDecayRate

/-! Section 4: possibility result (heterogeneous discount factors) -/
open WealthImpossibility.Pareto in
#paper "eq. (wj0)" w0_eq_tsum
open WealthImpossibility.Pareto in
#paper "eq. (Wj) (mean over geometric ages)" meanW_eq_tsum
open WealthImpossibility.Pareto in
#paper "eq. (clear)" excess_eq clearing_eq
open WealthImpossibility.Pareto in
#paper "thm:Pareto: R̄ > 1 and existence of equilibrium" one_lt_Rbar f_tendsto_atTop exists_equilibrium
open WealthImpossibility.Pareto in
#paper "thm:Pareto (i): some β_j R > 1" distinct_discount
open WealthImpossibility.Pareto in
#paper "thm:Pareto (i): Pareto tail on the grid, eq. (zeta), α_j > 1" geometric_tail prob_wealth_ge pareto_on_grid alpha_eq one_lt_alpha
open WealthImpossibility.Pareto in
#paper "thm:Pareto (ii): equal β ⇒ R = 1/β, constant wealth" equal_discount
