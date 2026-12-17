import WealthImpossibility.Corrigendum

/-!
# Theorem `thm:impossible`: the impatience condition `βR ≤ 1`

The proof in Appendix A.3 has two parts.

1. `βR ≤ 1`. By the Euler equation `u'(c_t) ≥ βR E_t[u'(c_{t+1})]`, the process
   `M_t = (βR)^t u'(c_t) ≥ 0` is a supermartingale (`supermartingale_discounted`), so it converges
   almost surely to a finite limit (`ae_tendsto_of_nonneg_supermartingale`, the martingale
   convergence theorem). If `βR > 1`, then `u'(c_t) = (βR)^{-t} M_t → 0` and `c_t → ∞` almost
   surely (`consumption_tendsto_atTop`). In a model whose wealth distribution has a finite mean,
   consumption cannot diverge, so `βR ≤ 1` (`impatience`).
2. If `R ≠ 1/β`, then `βR < 1`, and Proposition `prop:IF` applies. With Assumption `asmp:CW`,
   Chamberlain and Wilson (2000, Theorem 4) give `c_t → ∞` also when `βR = 1`; we take that
   theorem as a hypothesis (`impatience_strict`).

`impossible_light` and `impossible_heavy` combine part 1 with Proposition `prop:IF`:
for `R < 1` with `ρ = R`, and for `R ≥ 1` with Proposition 5' and `ρ = (βR)^{1/γ}`.

**Modeling choices.** The general-equilibrium step ("aggregate consumption would diverge, which
is impossible with a finite-mean wealth distribution") enters as the hypothesis that consumption
does not tend to infinity almost surely. The Euler inequality for the consumption process is a
hypothesis (it is the Euler equation of the optimal policy along the realized path). The
consumption process is `C_t = c(A_t, z_t)` with `c` the optimal policy of Part C (a fixed point
of `K` in `𝒞`).
-/

open MeasureTheory Filter Topology Set Real

namespace WealthImpossibility

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m0}

/-- The discounted marginal utility `M_t = κ^t u'(c_t)` is a supermartingale when
`κ E_t[u'(c_{t+1})] ≤ u'(c_t)`. -/
theorem supermartingale_discounted [IsFiniteMeasure μ] {up : ℝ → ℝ} {c : ℕ → Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hadapt : StronglyAdapted ℱ fun t ω => up (c t ω))
    (hint : ∀ t, Integrable (fun ω => up (c t ω)) μ)
    (heuler : ∀ t, κ • μ[fun ω => up (c (t + 1) ω) | ℱ t] ≤ᵐ[μ] fun ω => up (c t ω)) :
    Supermartingale (fun t ω => κ ^ t * up (c t ω)) ℱ μ := by
  refine supermartingale_nat (fun t => (hadapt t).const_mul _) (fun t => (hint t).const_mul _)
    fun t => ?_
  have h1 : μ[fun ω => κ ^ (t + 1) * up (c (t + 1) ω) | ℱ t] =ᵐ[μ]
      κ ^ t • (κ • μ[fun ω => up (c (t + 1) ω) | ℱ t]) := by
    have := condExp_smul (𝕜 := ℝ) (κ ^ (t + 1)) (fun ω => up (c (t + 1) ω)) (ℱ t) (μ := μ)
    refine this.trans (Eventually.of_forall fun ω => ?_)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  filter_upwards [h1, heuler t] with ω h1 h2
  rw [h1]
  simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
  exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ t)

/-- **Martingale convergence theorem** for nonnegative supermartingales: they converge almost
surely to a finite limit. -/
theorem ae_tendsto_of_nonneg_supermartingale [IsFiniteMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Supermartingale M ℱ μ) (hnn : ∀ t ω, 0 ≤ M t ω) :
    ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => M t ω) atTop (𝓝 L) := by
  have hsub := hM.neg
  set B : NNReal := ⟨∫ ω, M 0 ω ∂μ, integral_nonneg (hnn 0)⟩
  have hbdd : ∀ n, eLpNorm ((-M) n) 1 μ ≤ (B : ENNReal) := by
    intro n
    have hint := hM.integrable n
    rw [Pi.neg_apply, eLpNorm_neg, eLpNorm_one_eq_lintegral_enorm,
      ← ofReal_integral_norm_eq_lintegral_enorm hint]
    swap; · exact hint.aestronglyMeasurable
    have hle : ∫ ω, M n ω ∂μ ≤ ∫ ω, M 0 ω ∂μ := by
      have := hM.setIntegral_le (Nat.zero_le n) MeasurableSet.univ
      simpa only [setIntegral_univ] using this
    have hnorm : ∫ ω, ‖M n ω‖ ∂μ = ∫ ω, M n ω ∂μ :=
      integral_congr_ae (Eventually.of_forall fun ω => Real.norm_of_nonneg (hnn n ω))
    rw [hnorm, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top, ENNReal.coe_toReal]
    exact hle
  filter_upwards [hsub.ae_tendsto_limitProcess hbdd] with ω hω
  exact ⟨-ℱ.limitProcess (-M) μ ω, by simpa using hω.neg⟩

/-- **`βR > 1` makes consumption diverge.** If `M_t = κ^t u'(c_t)` converges almost surely,
`κ > 1`, and `u'` is positive and strictly decreasing on `(0, ∞)`, then `c_t → ∞` almost surely
(Chamberlain and Wilson 2000, Theorem 2). -/
theorem consumption_tendsto_atTop {up : ℝ → ℝ} {c : ℕ → Ω → ℝ} {κ : ℝ} (hκ : 1 < κ)
    (hup : ∀ x, 0 < x → 0 < up x) (hanti : StrictAntiOn up (Ioi 0)) (hc : ∀ t ω, 0 < c t ω)
    (hconv : ∀ᵐ ω ∂μ, ∃ L, Tendsto (fun t => κ ^ t * up (c t ω)) atTop (𝓝 L)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop := by
  filter_upwards [hconv] with ω ⟨L, hL⟩
  have hκ0 : 0 < κ := by linarith
  -- `u'(c_t) = κ^{-t} M_t → 0`.
  have hpow : Tendsto (fun t : ℕ => κ⁻¹ ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hκ0.le) (inv_lt_one_of_one_lt₀ hκ)
  have hup0 : Tendsto (fun t => up (c t ω)) atTop (𝓝 0) := by
    have := hpow.mul hL
    rw [zero_mul] at this
    refine this.congr fun t => ?_
    rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero t hκ0.ne'), one_mul]
  rw [tendsto_atTop]
  intro K
  rcases le_or_gt K 0 with hK | hK
  · exact Eventually.of_forall fun t => hK.trans (hc t ω).le
  · filter_upwards [hup0.eventually (gt_mem_nhds (hup K hK))] with t ht
    exact ((hanti.lt_iff_gt (hc t ω) hK).1 ht).le

/-- **Impatience, `βR ≤ 1`** (first step of the proof of `thm:impossible`). If consumption
satisfies the Euler inequality `u'(c_t) ≥ βR E_t[u'(c_{t+1})]` and does not diverge almost
surely, then `βR ≤ 1`. -/
theorem impatience [IsFiniteMeasure μ] {up : ℝ → ℝ} {c : ℕ → Ω → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hup : ∀ x, 0 < x → 0 < up x) (hanti : StrictAntiOn up (Ioi 0)) (hc : ∀ t ω, 0 < c t ω)
    (hadapt : StronglyAdapted ℱ fun t ω => up (c t ω))
    (hint : ∀ t, Integrable (fun ω => up (c t ω)) μ)
    (heuler : ∀ t, κ • μ[fun ω => up (c (t + 1) ω) | ℱ t] ≤ᵐ[μ] fun ω => up (c t ω))
    (hbdd : ¬ ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop) : κ ≤ 1 := by
  by_contra hκ1
  replace hκ1 := not_le.1 hκ1
  have hM := supermartingale_discounted (ℱ := ℱ) hκ hadapt hint heuler
  have hconv := ae_tendsto_of_nonneg_supermartingale hM
    (fun t ω => mul_nonneg (pow_nonneg hκ t) (hup _ (hc t ω)).le)
  exact hbdd (consumption_tendsto_atTop hκ1 hup hanti hc hconv)

/-- `βR < 1` when `R ≠ 1/β`, or when consumption diverges at `βR = 1` (Chamberlain and Wilson
2000, Theorem 4, under Assumption `asmp:CW`, taken as the hypothesis `hCW`). -/
theorem impatience_strict [IsFiniteMeasure μ] {up : ℝ → ℝ} {c : ℕ → Ω → ℝ} {κ : ℝ}
    (hκ : 0 ≤ κ) (hup : ∀ x, 0 < x → 0 < up x) (hanti : StrictAntiOn up (Ioi 0))
    (hc : ∀ t ω, 0 < c t ω) (hadapt : StronglyAdapted ℱ fun t ω => up (c t ω))
    (hint : ∀ t, Integrable (fun ω => up (c t ω)) μ)
    (heuler : ∀ t, κ • μ[fun ω => up (c (t + 1) ω) | ℱ t] ≤ᵐ[μ] fun ω => up (c t ω))
    (hbdd : ¬ ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop)
    (hne : κ ≠ 1 ∨ (κ = 1 → ∀ᵐ ω ∂μ, Tendsto (fun t => c t ω) atTop atTop)) : κ < 1 := by
  have hle := impatience hκ hup hanti hc hadapt hint heuler hbdd
  rcases hle.lt_or_eq with h | h
  · exact h
  · rcases hne with hne | hCW
    · exact absurd h hne
    · exact absurd (hCW h) hbdd

section Capstone

open Coleman

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
  {Mdl : Model Z} {c : ℝ → Z → ℝ}

omit [Countable Z] [MeasurableSingletonClass Z] in
/-- The optimal policy consumes nothing at zero wealth: `c(0, z) = 0`. -/
lemma fixedPoint_zero (hfix : Mdl.K c = c) (z : Z) : c 0 z = 0 := by
  have := congrFun (congrFun hfix 0) z
  rw [K_of_nonpos c z le_rfl] at this
  exact this.symm

/-- **The AR(1) upper bound (eq. (accumulate)) along the optimal path.** If `βR < 1` and
Assumption 3' holds, wealth `A_{t+1} = R(A_t - c(A_t, z_t)) + Y_{t+1}` under the optimal policy
satisfies `A_{t+1} ≤ ρ A_t + Y_{t+1}` for some `ρ ∈ [0, 1)`: `ρ = R` if `R < 1`, and
`ρ = (βR)^{1/γ}` if `R ≥ 1`. -/
theorem exists_ar1 {upd : ℝ → ℝ} (hder : ∀ x, 0 < x → HasDerivAt Mdl.up (upd x) x) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ x, 0 < x → -x * upd x / Mdl.up x ≤ γ) (hβR : Mdl.β * Mdl.R < 1)
    (hc : InC Mdl c) (hfix : Mdl.K c = c) {A Y : ℕ → Ω → ℝ} {zs : ℕ → Ω → Z}
    (hA : ∀ t ω, 0 ≤ A t ω)
    (hbudget : ∀ t ω, A (t + 1) ω = Mdl.R * (A t ω - c (A t ω) (zs t ω)) + Y (t + 1) ω) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ t ω, A (t + 1) ω ≤ ρ * A t ω + Y (t + 1) ω := by
  have hcnn : ∀ a z, 0 ≤ a → 0 ≤ c a z := fun a z ha => by
    rcases ha.lt_or_eq with ha | ha
    · exact (hc.pos a z ha).le
    · rw [← ha, fixedPoint_zero hfix z]
  rcases lt_or_ge Mdl.R 1 with hR | hR
  · exact ⟨Mdl.R, Mdl.R_pos.le, hR, fun t ω => wealth_ar1_bound_of_R_lt_one Mdl.R_pos.le
      (hbudget t ω) (hcnn _ _ (hA t ω))⟩
  · obtain ⟨-, hm⟩ := prop5' hder hγ0 hγ hR hβR hc hfix
    obtain ⟨hρ, hρ0, hρ1⟩ := rho_eq Mdl.β_pos Mdl.R_pos hγ0 hβR
    refine ⟨(Mdl.β * Mdl.R) ^ γ⁻¹, hρ0.le, hρ1, fun t ω => ?_⟩
    rw [← hρ]
    refine wealth_ar1_bound Mdl.R_pos.le (hbudget t ω) ?_
    rcases (hA t ω).lt_or_eq with ha | ha
    · exact hm _ _ ha
    · rw [← ha, mul_zero, fixedPoint_zero hfix]

/-- **Theorem `thm:impossible` (1).** In the corrected setting (Assumptions 1, 2', 3') with
`βR < 1` (given by `impatience_strict`), if income is uniformly light-tailed, so is wealth. -/
theorem impossible_light [IsProbabilityMeasure μ] {upd : ℝ → ℝ}
    (hder : ∀ x, 0 < x → HasDerivAt Mdl.up (upd x) x) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ x, 0 < x → -x * upd x / Mdl.up x ≤ γ) (hβR : Mdl.β * Mdl.R < 1)
    (hc : InC Mdl c) (hfix : Mdl.K c = c) {A Y : ℕ → Ω → ℝ} {zs : ℕ → Ω → Z} {a₀ : ℝ}
    (hAm : ∀ t, Measurable (A t)) (hYm : ∀ t, Measurable (Y t)) (hA0 : ∀ ω, A 0 ω = a₀)
    (hA : ∀ t ω, 0 ≤ A t ω)
    (hbudget : ∀ t ω, A (t + 1) ω = Mdl.R * (A t ω - c (A t ω) (zs t ω)) + Y (t + 1) ω)
    (hY : UniformlyLightTailed μ (fun t => Y (t + 1))) :
    ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ UniformlyLightTailed μ (fun t => A (t + 1)) ∧
      ENNReal.ofReal (1 - ρ) * unifExpDecayRate μ (fun t => Y (t + 1)) ≤
        unifExpDecayRate μ (fun t => A (t + 1)) := by
  obtain ⟨ρ, hρ0, hρ1, hrec⟩ := exists_ar1 hder hγ0 hγ hβR hc hfix hA hbudget
  exact ⟨ρ, hρ0, hρ1, prop_IF_light hAm hYm hρ0 hρ1 hA0 hA hrec hY⟩

/-- **Theorem `thm:impossible` (2).** In the same setting, if `sup_t E[y_t] < ∞`, the polynomial
decay rate of wealth is at least that of income: `α' ≥ α`. -/
theorem impossible_heavy [IsProbabilityMeasure μ] {upd : ℝ → ℝ}
    (hder : ∀ x, 0 < x → HasDerivAt Mdl.up (upd x) x) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ x, 0 < x → -x * upd x / Mdl.up x ≤ γ) (hβR : Mdl.β * Mdl.R < 1)
    (hc : InC Mdl c) (hfix : Mdl.K c = c) {A Y : ℕ → Ω → ℝ} {zs : ℕ → Ω → Z} {a₀ : ℝ}
    (hAm : ∀ t, Measurable (A t)) (hYm : ∀ t, Measurable (Y t)) (ha₀ : 0 ≤ a₀)
    (hA0 : ∀ ω, A 0 ω = a₀) (hA : ∀ t ω, 0 ≤ A t ω) (hY : ∀ t ω, 0 ≤ Y t ω)
    (hbudget : ∀ t ω, A (t + 1) ω = Mdl.R * (A t ω - c (A t ω) (zs t ω)) + Y (t + 1) ω)
    (hY1 : unifPosMoment μ (fun t => Y (t + 1)) 1 < ⊤) :
    unifPolyDecayRate μ (fun t => Y (t + 1)) ≤ unifPolyDecayRate μ (fun t => A (t + 1)) := by
  obtain ⟨ρ, hρ0, hρ1, hrec⟩ := exists_ar1 hder hγ0 hγ hβR hc hfix hA hbudget
  exact prop_IF_heavy hAm hYm hρ0 hρ1 ha₀ hA0 hA hY hrec hY1

end Capstone

end WealthImpossibility
