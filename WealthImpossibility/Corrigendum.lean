import WealthImpossibility.Coleman
import WealthImpossibility.BRRA
import WealthImpossibility.TailBound

/-!
# The corrigendum: Lemma 1, Proposition 5', and the corrected Proposition `prop:IF`

* `K_preserves_lower_bound`: the invariance step `K𝒞₀ ⊆ 𝒞₀` in the proof of Lemma 1.
* `lemma1`: **Lemma 1 of the corrigendum.** If `βR < 1`, `m ∈ (0, 1)` and
  `u'(a) ≥ βR u'(R(1-m)a)` for all `a > 0` (eq. (suff_cond1)), then the optimal policy `c`
  (a fixed point of `K` in `𝒞`) satisfies `c(a, z) ≥ m a`.
  The proof follows the corrigendum: `𝒞₀ = {c ∈ 𝒞 | c ≥ ma}` is invariant under `K`, the iterates
  `Kⁿc₀` of `c₀(a, z) = a` stay in `𝒞₀`, and they converge to `c` (here: in the metric
  `sup |u'∘c - u'∘d|`, via `K_iterate_contraction`), which implies pointwise convergence.
* `prop5'`: **Proposition 5' of the corrigendum.** Under Assumption 3' (`γ = sup_x γ(x) < ∞`)
  and `1 ≤ R < 1/β`, the optimal policy satisfies `c(a, z) ≥ m a` with
  `m = 1 - β^{1/γ} R^{1/γ - 1} > 1 - 1/R ≥ 0`.
* `wealth_ar1_bound`, `prop_IF_bounded`, `prop_IF_light`, `prop_IF_heavy`: the AR(1) upper bound
  `a_{t+1} ≤ ρ a_t + y_{t+1}` (eq. (accumulate)) with `ρ = R(1-m) = (βR)^{1/γ}`, and the tail
  conclusions of Proposition `prop:IF`, via Theorem `thm:tailbound` with `φ(x) = ρ x`.
  The case `R < 1` (`ρ = R`) needs only `c ≥ 0`: `wealth_ar1_bound_of_R_lt_one`.
-/

open MeasureTheory Filter Topology Set Real

namespace WealthImpossibility.Coleman

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
  {M : Model Z} {c : ℝ → Z → ℝ}

/-- **Invariance step of Lemma 1.** If `c ∈ 𝒞` satisfies `c(a, z) ≥ ma`, so does `Kc`. -/
theorem K_preserves_lower_bound {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hcond : ∀ a, 0 < a → M.β * M.R * M.up (M.R * (1 - m) * a) ≤ M.up a)
    (hc : InC M c) (hcm : ∀ a z, 0 < a → m * a ≤ c a z) :
    ∀ a z, 0 < a → m * a ≤ M.K c a z := by
  intro a z ha
  by_contra hlt
  replace hlt := not_le.1 hlt
  set t := M.K c a z
  have hs := K_spec hc z ha
  have hma : m * a < a := by nlinarith
  have he := K_euler_interior hc z ha (lt_trans hlt hma)
  -- `E[u'(c(R(a - t) + y'))] ≤ u'(m R (1-m) a)`.
  have hx : 0 < M.R * (1 - m) * (m * a) := by
    have := M.R_pos; have : 0 < 1 - m := by linarith
    positivity
  have hF : M.F c z a t ≤ M.up (M.R * (1 - m) * (m * a)) := by
    calc M.F c z a t ≤ ∫ _q, M.up (M.R * (1 - m) * (m * a)) ∂(M.Q z) := by
          refine integral_mono_ae (integrand_integrable hc hs.1.2 z) (integrable_const _) ?_
          filter_upwards [M.y_pos z] with q hq
          have harg : M.R * (1 - m) * a ≤ M.R * (a - t) + q.2 := by
            have := mul_le_mul_of_nonneg_left (show (1 - m) * a ≤ a - t by nlinarith) M.R_pos.le
            nlinarith
          have hpos : 0 < M.R * (a - t) + q.2 := by
            have := mul_nonneg M.R_pos.le (sub_nonneg.2 hs.1.2); linarith
          have h1 : M.R * (1 - m) * (m * a) ≤ c (M.R * (a - t) + q.2) q.1 := by
            have := hcm _ q.1 hpos
            nlinarith
          exact up_le_up hx h1
      _ = M.up (M.R * (1 - m) * (m * a)) := by simp
  have h1 : M.up (m * a) < M.up t := up_lt_up hs.1.1 hlt
  have h2 := hcond (m * a) (mul_pos hm0 ha)
  have h3 := mul_le_mul_of_nonneg_left hF (βR_pos (M := M)).le
  linarith

omit [Countable Z] [MeasurableSingletonClass Z] in
/-- The policy `c₀(a, z) = a` ("consume everything") is in `𝒞`. -/
theorem id_mem : InC M (fun a _ => a) :=
  ⟨fun _ => monotone_id, fun _ _ ha => ha, fun _ _ => le_rfl, fun _ => continuousOn_id,
    ⟨0, fun a z _ => by simp⟩⟩

/-- **Lemma 1 of the corrigendum.** -/
theorem lemma1 (hβR : M.β * M.R < 1) {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    (hcond : ∀ a, 0 < a → M.β * M.R * M.up (M.R * (1 - m) * a) ≤ M.up a)
    (hc : InC M c) (hfix : M.K c = c) : ∀ a z, 0 < a → m * a ≤ c a z := by
  set c₀ : ℝ → Z → ℝ := fun a _ => a
  -- The iterates `Kⁿ c₀` stay in `𝒞₀`.
  have hiter : ∀ n : ℕ, InC M (M.K^[n] c₀) ∧ ∀ a z, 0 < a → m * a ≤ (M.K^[n] c₀) a z := by
    intro n
    induction n with
    | zero =>
      refine ⟨id_mem, fun a z ha => ?_⟩
      simp only [Function.iterate_zero, id, c₀]
      nlinarith
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨K_mem ih.1, K_preserves_lower_bound hm0 hm1 hcond ih.1 ih.2⟩
  -- Distance from `c₀` to `c`.
  obtain ⟨Kc, hKc⟩ := hc.bdd
  have hδ : ∀ a z, 0 < a → |M.up (c₀ a z) - M.up (c a z)| ≤ |Kc| := fun a z ha => by
    rw [abs_sub_comm]; exact (hKc a z ha).trans (le_abs_self _)
  intro a z ha
  have hclose : ∀ n : ℕ, M.up (c a z) - M.up (m * a) ≤ (M.β * M.R) ^ n * |Kc| := by
    intro n
    have h1 := (K_iterate_contraction id_mem hc (abs_nonneg _) hδ n).2.2 a z ha
    rw [Function.iterate_fixed hfix] at h1
    have h2 : M.up ((M.K^[n] c₀) a z) ≤ M.up (m * a) :=
      up_le_up (mul_pos hm0 ha) ((hiter n).2 a z ha)
    have h3 := (abs_le.1 h1).1
    linarith
  have hlim : Tendsto (fun n : ℕ => (M.β * M.R) ^ n * |Kc|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (βR_pos (M := M)).le hβR).mul_const |Kc|
  have hle : M.up (c a z) - M.up (m * a) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hclose)
  exact le_of_up_le (hc.pos a z ha) (mul_pos hm0 ha) (by linarith)

/-- **Proposition 5' of the corrigendum.** Suppose `u'` has derivative `u''` on `(0, ∞)` and
relative risk aversion `-x u''(x)/u'(x) ≤ γ` for all `x > 0` (Assumption 3'), with `γ > 0`. If
`1 ≤ R < 1/β`, then the optimal policy satisfies `c(a, z) ≥ m a` for
`m = 1 - (βR)^{1/γ}/R = 1 - β^{1/γ} R^{1/γ - 1}`, and `1 > m > 1 - 1/R ≥ 0`. -/
theorem prop5' {upd : ℝ → ℝ} (hder : ∀ x, 0 < x → HasDerivAt M.up (upd x) x) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ : ∀ x, 0 < x → -x * upd x / M.up x ≤ γ)
    (hR1 : 1 ≤ M.R) (hβR : M.β * M.R < 1) (hc : InC M c) (hfix : M.K c = c) :
    (1 - 1 / M.R < 1 - (M.β * M.R) ^ γ⁻¹ / M.R ∧ 1 - (M.β * M.R) ^ γ⁻¹ / M.R < 1 ∧
      0 ≤ 1 - 1 / M.R) ∧
    ∀ a z, 0 < a → (1 - (M.β * M.R) ^ γ⁻¹ / M.R) * a ≤ c a z := by
  set κ := M.β * M.R
  have hκ0 : 0 < κ := βR_pos
  set l := κ ^ γ⁻¹
  have hl0 : 0 < l := rpow_pos_of_pos hκ0 _
  have hl1 : l < 1 := rpow_lt_one hκ0.le hβR (inv_pos.2 hγ0)
  have hR0 := M.R_pos
  set m := 1 - l / M.R
  have hm1 : m < 1 := by simp only [m]; have := div_pos hl0 hR0; linarith
  have hmR : 1 - 1 / M.R < m := by
    simp only [m]; have := div_lt_div_of_pos_right hl1 hR0; linarith
  have hR' : 0 ≤ 1 - 1 / M.R := by
    rw [sub_nonneg, div_le_one hR0]; exact hR1
  refine ⟨⟨hmR, hm1, hR'⟩, ?_⟩
  have hm0 : 0 < m := lt_of_le_of_lt hR' hmR
  have hRm : M.R * (1 - m) = l := by simp only [m]; field_simp; ring
  -- Condition (suff_cond1): `βR u'((βR)^{1/γ} a) ≤ u'(a)`.
  have hcond : ∀ a, 0 < a → M.β * M.R * M.up (M.R * (1 - m) * a) ≤ M.up a := by
    intro a ha
    rw [hRm]
    have h := BRRA.up_le_rpow_mul M.up_pos hder hγ ha hl0 hl1.le
    have hpow : l ^ (-γ) = κ⁻¹ := by
      simp only [l]
      rw [← rpow_mul hκ0.le, inv_mul_eq_div, neg_div, div_self hγ0.ne', rpow_neg_one]
    rw [hpow] at h
    calc κ * M.up (l * a) ≤ κ * (κ⁻¹ * M.up a) := mul_le_mul_of_nonneg_left h hκ0.le
      _ = M.up a := by field_simp
  exact lemma1 hβR hm0 hm1 hcond hc hfix

end WealthImpossibility.Coleman

namespace WealthImpossibility

/-- **Eq. (accumulate).** If `a_{t+1} = R(a_t - c_t) + y_{t+1}` and `c_t ≥ m a_t`, then
`a_{t+1} ≤ R(1-m) a_t + y_{t+1}`. -/
theorem wealth_ar1_bound {R m a c y' a' : ℝ} (hR : 0 ≤ R) (hbudget : a' = R * (a - c) + y')
    (hc : m * a ≤ c) : a' ≤ R * (1 - m) * a + y' := by
  rw [hbudget]
  have := mul_le_mul_of_nonneg_left hc hR
  nlinarith

/-- **Eq. (aub1).** If `c_t ≥ 0`, then `a_{t+1} ≤ R a_t + y_{t+1}` (the case `R < 1`). -/
theorem wealth_ar1_bound_of_R_lt_one {R a c y' a' : ℝ} (hR : 0 ≤ R)
    (hbudget : a' = R * (a - c) + y') (hc : 0 ≤ c) : a' ≤ R * a + y' := by
  rw [hbudget]
  have := mul_nonneg hR hc
  nlinarith

section PropIF

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A Y C : ℕ → Ω → ℝ} {a₀ ρ R m : ℝ}

omit [MeasurableSpace Ω] in
/-- Hypotheses of Proposition `prop:IF` in the form used below: wealth `A_t ≥ 0` with
`A_0 = a₀`, income `Y_t ≥ 0`, consumption `C_t`, the budget constraint
`A_{t+1} = R(A_t - C_t) + Y_{t+1}` (eq. (IFbudget)) and `C_t ≥ m A_t`, with `ρ = R(1-m) ∈ [0, 1)`.
Then `A_{t+1} ≤ ρ A_t + Y_{t+1}`, which is eq. (ub1) with `φ(x) = ρx`. -/
theorem ar1_of_budget (hR : 0 ≤ R)
    (hbudget : ∀ t ω, A (t + 1) ω = R * (A t ω - C t ω) + Y (t + 1) ω)
    (hcm : ∀ t ω, m * A t ω ≤ C t ω) :
    ∀ t ω, A (t + 1) ω ≤ (fun x => R * (1 - m) * x) (A t ω) + Y (t + 1) ω :=
  fun t ω => wealth_ar1_bound hR (hbudget t ω) (hcm t ω)

lemma linear_hyps (hρ0 : 0 ≤ ρ) :
    (∀ x, 0 ≤ x → 0 ≤ ρ * x) ∧ (∀ b, ∃ M, ∀ x ∈ Icc 0 b, ρ * x ≤ M) ∧
      (∀ ρ' > ρ, ∀ᶠ x in atTop, ρ * x ≤ ρ' * x) := by
  refine ⟨fun x hx => mul_nonneg hρ0 hx, fun b => ⟨ρ * b, fun x hx =>
    mul_le_mul_of_nonneg_left hx.2 hρ0⟩, fun ρ' hρ' => ?_⟩
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact mul_le_mul_of_nonneg_right hρ'.le hx

omit [MeasurableSpace Ω] in
/-- **Proposition `prop:IF`, bounded income.** -/
theorem prop_IF_bounded (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA0 : ∀ ω, A 0 ω = a₀) (hA : ∀ t ω, 0 ≤ A t ω)
    (hrec : ∀ t ω, A (t + 1) ω ≤ ρ * A t ω + Y (t + 1) ω)
    (hYb : ∃ B, ∀ t ω, Y (t + 1) ω ≤ B) : ∃ B', ∀ t ω, A (t + 1) ω ≤ B' := by
  obtain ⟨h0, hb, hs⟩ := linear_hyps hρ0
  exact tailbound_bounded (φ := fun x => ρ * x) h0 hb hρ1 hs hA0 hA hrec hYb

/-- **Proposition `prop:IF` (1).** If income is uniformly light-tailed, so is wealth, with
exponential decay rate at least `(1-ρ)` times that of income. -/
theorem prop_IF_light [IsProbabilityMeasure μ] (hAm : ∀ t, Measurable (A t))
    (hYm : ∀ t, Measurable (Y t)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hA0 : ∀ ω, A 0 ω = a₀)
    (hA : ∀ t ω, 0 ≤ A t ω) (hrec : ∀ t ω, A (t + 1) ω ≤ ρ * A t ω + Y (t + 1) ω)
    (hY : UniformlyLightTailed μ (fun t => Y (t + 1))) :
    UniformlyLightTailed μ (fun t => A (t + 1)) ∧
      ENNReal.ofReal (1 - ρ) * unifExpDecayRate μ (fun t => Y (t + 1)) ≤
        unifExpDecayRate μ (fun t => A (t + 1)) := by
  obtain ⟨h0, hb, hs⟩ := linear_hyps hρ0
  exact tailbound_light (φ := fun x => ρ * x) hAm hYm h0 hb hρ1 hs hA0 hA hrec hY

/-- **Proposition `prop:IF` (2).** If `sup_t E[y_t] < ∞`, the polynomial decay rate of wealth is
at least that of income. -/
theorem prop_IF_heavy [IsProbabilityMeasure μ] (hAm : ∀ t, Measurable (A t))
    (hYm : ∀ t, Measurable (Y t)) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ha₀ : 0 ≤ a₀)
    (hA0 : ∀ ω, A 0 ω = a₀) (hA : ∀ t ω, 0 ≤ A t ω) (hY : ∀ t ω, 0 ≤ Y t ω)
    (hrec : ∀ t ω, A (t + 1) ω ≤ ρ * A t ω + Y (t + 1) ω)
    (hY1 : unifPosMoment μ (fun t => Y (t + 1)) 1 < ⊤) :
    unifPolyDecayRate μ (fun t => Y (t + 1)) ≤ unifPolyDecayRate μ (fun t => A (t + 1)) := by
  obtain ⟨h0, hb, hs⟩ := linear_hyps hρ0
  exact tailbound_heavy (φ := fun x => ρ * x) hAm hYm h0 hb hρ1 hs ha₀ hA0 hA hY hrec hY1

end PropIF

/-- The coefficient of Proposition `prop:IF` for `R ≥ 1` under Proposition 5':
`ρ = R(1-m) = (βR)^{1/γ} ∈ (0, 1)`. -/
theorem rho_eq {β R γ : ℝ} (hβ : 0 < β) (hR : 0 < R) (hγ : 0 < γ) (hβR : β * R < 1) :
    R * (1 - (1 - (β * R) ^ γ⁻¹ / R)) = (β * R) ^ γ⁻¹ ∧
      0 < (β * R) ^ γ⁻¹ ∧ (β * R) ^ γ⁻¹ < 1 := by
  refine ⟨by field_simp; ring, rpow_pos_of_pos (mul_pos hβ hR) _,
    rpow_lt_one (mul_pos hβ hR).le hβR (inv_pos.2 hγ)⟩

end WealthImpossibility
