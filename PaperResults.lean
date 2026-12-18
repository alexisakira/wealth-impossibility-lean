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
#paper "Lemma 2" prob_gt_le_mgfE_mul_exp
#paper "eq. (4)" eventually_prob_gt_le_exp
#paper "uniform exponential tail bound" prob_gt_le_unifMgf_mul_exp
#paper "Theorem 3(1)" tailbound_bounded
#paper "Theorem 3(2)" tailbound_light
#paper "Theorem 3(3)" tailbound_heavy one_le_unifPolyDecayRate

/-! Section 4: possibility result (heterogeneous discount factors) -/
open WealthImpossibility.Pareto in
#paper "eq. (A.16)" w0_eq_tsum
open WealthImpossibility.Pareto in
#paper "eq. (Wj) (mean over geometric ages)" meanW_eq_tsum
open WealthImpossibility.Pareto in
#paper "eq. (A.18)" excess_eq clearing_eq
open WealthImpossibility.Pareto in
#paper "Theorem 9: R̄ > 1 and existence of equilibrium" one_lt_Rbar f_tendsto_atTop exists_equilibrium
open WealthImpossibility.Pareto in
#paper "Theorem 9(1): some β_j R > 1" distinct_discount
open WealthImpossibility.Pareto in
#paper "Theorem 9(1): Pareto tail on the grid, eq. (19), α_j > 1" geometric_tail prob_wealth_ge pareto_on_grid alpha_eq one_lt_alpha
open WealthImpossibility.Pareto in
#paper "Theorem 9(2): equal β ⇒ R = 1/β, constant wealth" equal_discount

/-! Section 3 and Appendix B, as corrected by the corrigendum -/
open WealthImpossibility.Coleman in
#paper "Lemma 13 (K well defined, Euler equation)" exists_unique_root K_spec K_eq_of_root K_euler
open WealthImpossibility.Coleman in
#paper "Lemma 13 (K maps 𝒞 to 𝒞: increasing, continuous, bounded distance)" K_mono K_continuousOn K_mem
open WealthImpossibility.Coleman in
#paper "Lemma 14" K_contraction K_iterate_contraction
open WealthImpossibility.Coleman in
#paper "Proposition 4 (fixed point exists, is unique, and is the limit of policy iteration)" K_fixedPoint_unique exists_fixedPoint existsUnique_fixedPoint
open WealthImpossibility.Coleman in
#paper "Proposition 4 (the fixed point is the optimal policy: Euler, transversality, overtaking)" T_eq_K fixedPoint_optimal prop_politer
open WealthImpossibility.BRRA in
#paper "Lemma 11(1)" ratio_ge consRatio_of_limsup_lt_top
open WealthImpossibility.BRRA in
#paper "Lemma 11(2)" ratio_lt_of_tendsto_top exists_preimage not_consRatio_of_tendsto_top
open WealthImpossibility.BRRA in
#paper "scaling bound under Assumption 3' (step in Prop. 5')" up_le_rpow_mul
open WealthImpossibility.Coleman in
#paper "Corrigendum Lemma 1" K_preserves_lower_bound id_mem lemma1
open WealthImpossibility.Coleman in
#paper "Corrigendum Proposition 5'" prop5'
#paper "eq. (1), (14), (15)" wealth_ar1_bound wealth_ar1_bound_of_R_lt_one ar1_of_budget rho_eq
#paper "Proposition 6 (with Proposition 5')" prop_IF_bounded prop_IF_light prop_IF_heavy

/-! Theorem 8 -/
#paper "Theorem 8, proof: (βR)^t u'(c_t) is a supermartingale" supermartingale_discounted
#paper "Theorem 8, proof: martingale convergence theorem" ae_tendsto_of_nonneg_supermartingale
#paper "Theorem 8, proof: βR > 1 ⇒ c_t → ∞ a.s." consumption_tendsto_atTop
#paper "Theorem 8, proof: βR ≤ 1, and βR < 1 if R ≠ 1/β or under Assumption 4" impatience impatience_strict
#paper "Theorem 8(1)–(2)" fixedPoint_zero exists_ar1 impossible_light impossible_heavy
