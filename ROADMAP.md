# Roadmap

Sources: Stachurski and Toda (2019, JET 182, 1–24), "An Impossibility Theorem for Wealth in
Heterogeneous-agent Models with Limited Heterogeneity" (`thintail_05_JET.tex`), and the
corrigendum (2020, JET 105066, `impossibility_corrigendum2_JET.tex`).

Labels below are the LaTeX labels in the paper. ✓ = formalized, with no `sorry` and only the
standard axioms (checked by `PaperResults.lean`). ✗ = not formalized.

## Part A. Tail thickness (Section 2) — `Tail.lean`, `TailBound.lean`

| Result | Lean | Status |
|---|---|---|
| Remark after Def. 1: Pareto lower bound ⇒ `E[e^{sX}] = ∞` | `mgfE_eq_top_of_pareto_lower_bound`, `not_lightTailed_of_pareto_lower_bound` | ✓ |
| `lem:exptail` | `prob_gt_le_mgfE_mul_exp` | ✓ |
| eq. (expdecay), as "for all `s' < λ`, eventually `P(X>x) ≤ e^{-s'x}`" | `eventually_prob_gt_le_exp` | ✓ |
| Uniform exponential bound | `prob_gt_le_unifMgf_mul_exp` | ✓ |
| `thm:tailbound` (i) | `tailbound_bounded` | ✓ |
| `thm:tailbound` (ii) | `tailbound_light` | ✓ |
| `thm:tailbound` (iii) | `tailbound_heavy` | ✓ |

Notes. `limsup φ(x)/x = ρ < 1` is stated as "for every `ρ' > ρ`, eventually `φ(x) ≤ ρ'x`".
Part (ii) is proved with convexity of `exp` and induction instead of iterating (ub2) and
Hölder's inequality; the bound is the same. Part (iii) does not need `{Y_t}` to be heavy-tailed.

## Part B. Possibility result (Section 4) — `Pareto.lean`

| Result | Lean | Status |
|---|---|---|
| eq. (wj0) | `w0_eq_tsum` | ✓ |
| eq. (Wj), as the mean of `G^n w₀` over the geometric age distribution | `meanW_eq_tsum` | ✓ |
| eq. (clear) | `excess_eq`, `clearing_eq` | ✓ |
| `R̄ > 1`, `f(R) → ∞` as `R ↑ R̄`, existence of equilibrium in `(1, R̄)` | `one_lt_Rbar`, `f_tendsto_atTop`, `exists_equilibrium` | ✓ |
| `thm:Pareto` (i): some `β_j R > 1` (and some `β_k R < 1`) | `distinct_discount` | ✓ |
| `thm:Pareto` (i): `P(w ≥ G^n w₀) = (1-p)^n = (x/w₀)^{-α}`, eq. (zeta), `α_j > 1` | `geometric_tail`, `prob_wealth_ge`, `pareto_on_grid`, `alpha_eq`, `one_lt_alpha` | ✓ |
| `thm:Pareto` (ii) | `equal_discount` | ✓ |

Notes. The CRRA consumption rule and the law of motion (wdynamics) are taken from the literature.
An equilibrium is a root of `f` where the formulas are valid (`R̃_j > 1`, `(1-p_j)G_j < 1`); this
includes the paper's search interval `[1, R̄)`. The tail is computed exactly on the grid
`x = G_j^n w_{j0}`; the claim that the exponent of the mixture is the minimum over types is not
formalized.

## Part C. Consumption lower bound and AR(1) wealth bound (Section 3, as corrected)

`Coleman.lean`, `Existence.lean`, `BRRA.lean`, `Corrigendum.lean`.

| Result | Lean | Status |
|---|---|---|
| `lem:selfmap`: `K` well defined, Euler equation | `exists_unique_root`, `K_spec`, `K_eq_of_root`, `K_euler` | ✓ |
| `lem:selfmap`: `Kc ∈ 𝒞` (increasing, continuous, bounded distance) | `K_mono`, `K_continuousOn`, `K_mem` | ✓ |
| `lem:contraction` | `K_contraction`, `K_iterate_contraction` | ✓ |
| `lem:metric` + `prop:politer`: fixed point exists, is unique, is the limit of policy iteration | `exists_fixedPoint`, `existsUnique_fixedPoint`, `K_fixedPoint_unique` | ✓ |
| `prop:politer`: the fixed point is optimal (Euler equation, transversality, overtakes every feasible policy) | `T_eq_K`, `fixedPoint_optimal`, `prop_politer` (`Optimal.lean`) | ✓ |
| `lem:BRRA` (1) | `ratio_ge`, `consRatio_of_limsup_lt_top` | ✓ |
| `lem:BRRA` (2) | `ratio_lt_of_tendsto_top`, `exists_preimage`, `not_consRatio_of_tendsto_top` | ✓ |
| Scaling bound under Assumption 3' | `up_le_rpow_mul` | ✓ |
| Corrigendum Lemma 1 | `K_preserves_lower_bound`, `lemma1` | ✓ |
| Corrigendum Proposition 5' | `prop5'` | ✓ |
| eq. (accumulate), (aub1), (aub2) | `wealth_ar1_bound`, `wealth_ar1_bound_of_R_lt_one`, `ar1_of_budget`, `rho_eq` | ✓ |
| `prop:IF` | `prop_IF_bounded`, `prop_IF_light`, `prop_IF_heavy` | ✓ |
| `prop:PIH` (original Proposition 5), `lem:clb` | | ✗ (proof replaced by the corrigendum) |

Modeling choices.
* Only marginal utility `u'` enters, with derivative `u''` on `(0, ∞)`. Assumption 3' is
  `-x u''(x)/u'(x) ≤ γ` for all `x > 0`.
* Assumption 2' is generalized: the next state and income `(z', y')` have a joint law `Q z` given
  `z`, on a countable state space; `y' > 0` a.s. and `sup_z E[u'(y') | z] < ∞`. Finite `Z` with
  `y' = y(z', η')`, `η` i.i.d., is a special case.
* Candidate policies are defined on all of `ℝ × Z`, increasing with `c(a, z) ≤ a` everywhere
  (`c(a, z) = a` for `a ≤ 0`); on `a > 0` they are as in the corrigendum's `𝒞`.
* "The optimal consumption policy" is the fixed point of `K` in `𝒞`. That it is optimal is
  proved in `Optimal.lean` by embedding the model into the wealth-preference model of Ma and Toda
  (arXiv:2509.12195, formalized in the dependency `WealthPreference`) with `v' = 0` and constant
  `β`, `R`, where the time iteration operator equals `K`. This needs `Z` finite (as in
  Assumption 2'), `β < 1` and `E_z y' < ∞` in addition to `βR < 1`; optimality is in the
  overtaking sense, among policies whose expected `T`-period utilities are finite.
* The continuity of `Kc`, needed for `K𝒞 ⊆ 𝒞`, is not discussed in the paper or the corrigendum;
  it is proved here.

## Part D. Impossibility theorem (`thm:impossible`) — `Impossibility.lean`

| Result | Lean | Status |
|---|---|---|
| `(βR)^t u'(c_t)` is a supermartingale | `supermartingale_discounted` | ✓ |
| Martingale convergence theorem (nonnegative supermartingales) | `ae_tendsto_of_nonneg_supermartingale` | ✓ |
| `βR > 1` ⇒ `c_t → ∞` a.s. (Chamberlain–Wilson Thm. 2) | `consumption_tendsto_atTop` | ✓ |
| `βR ≤ 1`; `βR < 1` if `R ≠ 1/β` or under `asmp:CW` | `impatience`, `impatience_strict` | ✓ |
| `thm:impossible` (1), (2) | `exists_ar1`, `impossible_light`, `impossible_heavy` | ✓ |

Hypotheses standing in for steps outside the scope: the Euler inequality
`u'(c_t) ≥ βR E_t[u'(c_{t+1})]` for the consumption process; "consumption does not diverge
almost surely" (the general-equilibrium, finite-mean argument); and, for `βR = 1`, Chamberlain and
Wilson (2000, Theorem 4).

## Not formalized

* Original Proposition 5 (`prop:PIH`) and Lemma `lem:clb`: the corrigendum replaces the proof.
  (`lem:clb` also concerns the zero-income problem, which falls outside Assumption 2'.)
* Applications after `thm:impossible` (Aiyagari, Quadrini, Castañeda et al., Cagetti–De Nardi):
  informal.
* The equality in (expdecay) (Widder) and the polynomial decay equality: stated without proof in
  the paper and not used.
* Remarks on sharpness, Grey (1994), and Mirek (2011).

## Issues found in the source

* Step 1 of the proof of `prop:PIH`, eq. (liminf2): `u(x)` should be `u'(x)`.
* Proof of `lem:metric`: `‖u'∘c - φ‖ + ‖u'∘c - φ‖` should be `‖u'∘c - φ‖ + ‖u'∘d - φ‖`.
* `lem:selfmap` asserts `Kc ∈ 𝒞` but checks only monotonicity; under the corrigendum's `𝒞`
  continuity of `Kc` and the bounded distance `‖u'∘Kc - u'‖ < ∞` must also be checked. Both hold
  (`K_continuousOn`, `K_mem`).
* `thm:tailbound` (iii): the assumption that `{Y_t}` is heavy-tailed is not needed.
