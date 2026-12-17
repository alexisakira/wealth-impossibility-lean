import WealthImpossibility.Coleman

/-!
# Proposition `prop:politer`: existence of the fixed point by policy function iteration

If `βR < 1`, iterating `K` from `c₀(a, z) = a` converges: `u'(Kⁿc₀) → u'(c)` uniformly, and `c`
is a fixed point of `K` in `𝒞`. Together with `K_fixedPoint_unique` this gives a unique fixed
point. The completeness argument of Lemma `lem:metric` is carried out inline: the pointwise limit
`L` of `u'(Kⁿc₀)` is turned back into a policy by solving `u'(c(a, z)) = L(a, z)` with
`c(a, z) ∈ (0, a]`, and `c` is shown to be increasing, continuous (as `L` is a uniform limit of
continuous functions) and at bounded distance from `u'`.
-/

open MeasureTheory Filter Topology Set

namespace WealthImpossibility.Coleman

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
  {M : Model Z}

omit [Countable Z] [MeasurableSingletonClass Z] in
/-- For `a > 0` and `L ≥ u'(a)`, there is a unique `x ∈ (0, a]` with `u'(x) = L`. -/
lemma exists_up_eq {a L : ℝ} (ha : 0 < a) (hL : M.up a ≤ L) : ∃ x ∈ Ioc 0 a, M.up x = L := by
  obtain ⟨ε, hεL, hε0, hεa⟩ : ∃ ε, L ≤ M.up ε ∧ 0 < ε ∧ ε < a := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ M.up t := M.up_zero.eventually (eventually_ge_atTop L)
    obtain ⟨ε, h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT ha)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  obtain ⟨x, hx, hxL⟩ := intermediate_value_Icc' hεa.le
    (M.up_cont.mono fun t ht => lt_of_lt_of_le hε0 ht.1) ⟨hL, hεL⟩
  exact ⟨x, ⟨lt_of_lt_of_le hε0 hx.1, hx.2⟩, hxL⟩

/-- **Proposition `prop:politer`.** If `βR < 1`, `K` has a fixed point `c ∈ 𝒞`, and
`u'(Kⁿc₀) → u'(c)` uniformly on `a > 0` for `c₀(a, z) = a`. -/
theorem exists_fixedPoint (hβR : M.β * M.R < 1) :
    ∃ c, InC M c ∧ M.K c = c ∧ ∃ C, ∀ n : ℕ, ∀ a z, 0 < a →
      |M.up ((M.K^[n] (fun a _ => a)) a z) - M.up (c a z)| ≤ C * (M.β * M.R) ^ n := by
  set r := M.β * M.R
  have hr0 : 0 ≤ r := (βR_pos (M := M)).le
  set c₀ : ℝ → Z → ℝ := fun a _ => a
  have hc₀ : InC M c₀ :=
    ⟨fun _ => monotone_id, fun _ _ ha => ha, fun _ _ => le_rfl, fun _ => continuousOn_id,
      ⟨0, fun a z _ => by simp [c₀]⟩⟩
  set cs : ℕ → ℝ → Z → ℝ := fun n => M.K^[n] c₀
  have hmem : ∀ n, InC M (cs n) := by
    intro n
    induction n with
    | zero => exact hc₀
    | succ n ih => simp only [cs, Function.iterate_succ_apply']; exact K_mem ih
  -- `|u'(c_{n+1}) - u'(c_n)| ≤ δ₀ rⁿ`.
  obtain ⟨K₁, hK₁⟩ := (K_mem hc₀).bdd
  set δ₀ := |K₁|
  have hδ₀ : ∀ a z, 0 < a → |M.up (cs 1 a z) - M.up (cs 0 a z)| ≤ δ₀ := fun a z ha =>
    (hK₁ a z ha).trans (le_abs_self _)
  have hstep : ∀ n a z, 0 < a → |M.up (cs (n + 1) a z) - M.up (cs n a z)| ≤ δ₀ * r ^ n := by
    intro n a z ha
    have := (K_iterate_contraction (K_mem hc₀) hc₀ (abs_nonneg _) hδ₀ n).2.2 a z ha
    simp only [cs, ← Function.iterate_succ_apply] at this ⊢
    rw [mul_comm]
    exact this
  -- Pointwise limit `L(a, z)` of `u'(c_n(a, z))`.
  have hcauchy : ∀ a z, 0 < a → CauchySeq (fun n => M.up (cs n a z)) := fun a z ha =>
    cauchySeq_of_le_geometric r δ₀ hβR fun n => by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep n a z ha
  choose! L hL using fun (p : ℝ × Z) => fun (hp : 0 < p.1) => cauchySeq_tendsto_of_complete
    (hcauchy p.1 p.2 hp)
  have hLlim : ∀ a z, 0 < a → Tendsto (fun n => M.up (cs n a z)) atTop (𝓝 (L (a, z))) :=
    fun a z ha => hL (a, z) ha
  have hLdist : ∀ n a z, 0 < a → |M.up (cs n a z) - L (a, z)| ≤ δ₀ * r ^ n / (1 - r) :=
    fun n a z ha => by
      have := dist_le_of_le_geometric_of_tendsto r δ₀ hβR (fun n => by
        rw [Real.dist_eq, abs_sub_comm]; exact hstep n a z ha) (hLlim a z ha) n
      rwa [Real.dist_eq] at this
  have hLge : ∀ a z, 0 < a → M.up a ≤ L (a, z) := fun a z ha =>
    ge_of_tendsto (hLlim a z ha) (Eventually.of_forall fun n =>
      up_le_up (M := M) ((hmem n).pos a z ha) ((hmem n).le a z))
  -- The limit policy.
  have hex : ∀ a z, 0 < a → ∃ x ∈ Ioc 0 a, M.up x = L (a, z) := fun a z ha =>
    exists_up_eq ha (hLge a z ha)
  choose! x hx using hex
  classical
  set c : ℝ → Z → ℝ := fun a z => if 0 < a then x a z else a
  have hc_pos : ∀ a z, 0 < a → c a z ∈ Ioc 0 a ∧ M.up (c a z) = L (a, z) := fun a z ha => by
    simp only [c, ha, ↓reduceIte]; exact hx a z ha
  have hc_neg : ∀ a z, a ≤ 0 → c a z = a := fun a z ha => by
    simp only [c, not_lt.2 ha, ↓reduceIte]
  -- `c ∈ 𝒞`.
  have hLanti : ∀ z a₁ a₂, 0 < a₁ → a₁ ≤ a₂ → L (a₂, z) ≤ L (a₁, z) := fun z a₁ a₂ h1 h =>
    le_of_tendsto_of_tendsto' (hLlim a₂ z (lt_of_lt_of_le h1 h)) (hLlim a₁ z h1) fun n =>
      up_le_up ((hmem n).pos a₁ z h1) ((hmem n).mono z h)
  have hcmono : ∀ z, Monotone (fun a => c a z) := by
    intro z a₁ a₂ h
    simp only
    rcases le_or_gt a₁ 0 with h1 | h1
    · rw [hc_neg a₁ z h1]
      rcases le_or_gt a₂ 0 with h2 | h2
      · rw [hc_neg a₂ z h2]; exact h
      · exact h1.trans (hc_pos a₂ z h2).1.1.le
    · have h2 : 0 < a₂ := lt_of_lt_of_le h1 h
      have e1 := hc_pos a₁ z h1
      have e2 := hc_pos a₂ z h2
      refine le_of_up_le (M := M) e2.1.1 e1.1.1 ?_
      rw [e1.2, e2.2]
      exact hLanti z a₁ a₂ h1 h
  -- Uniform convergence and continuity of `L`.
  have hLcont : ∀ z, ContinuousOn (fun a => L (a, z)) (Ioi 0) := by
    intro z
    refine TendstoUniformlyOn.continuousOn (F := fun n a => M.up (cs n a z)) (p := atTop) ?_
      (Frequently.of_forall fun n => ?_)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => δ₀ * r ^ n / (1 - r)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hβR).const_mul δ₀).div_const (1 - r)
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn a ha
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hLdist n a z ha) hn
    · exact M.up_cont.comp ((hmem n).cont z) fun a ha => (hmem n).pos a z ha
  have hccont : ∀ z, ContinuousOn (fun a => c a z) (Ioi 0) := by
    intro z a₀ ha₀
    have ha₀ : 0 < a₀ := ha₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    have e0 := hc_pos a₀ z ha₀
    have hLc : Tendsto (fun a => L (a, z)) (𝓝 a₀) (𝓝 (L (a₀, z))) :=
      (hLcont z).continuousAt (Ioi_mem_nhds ha₀)
    have hlow : ∀ᶠ a in 𝓝 a₀, c a₀ z - ε < c a z := by
      rcases le_or_gt (c a₀ z - ε) 0 with h | h
      · filter_upwards [Ioi_mem_nhds ha₀] with a ha
        exact lt_of_le_of_lt h (hc_pos a z ha).1.1
      · have hup : L (a₀, z) < M.up (c a₀ z - ε) := by
          rw [← e0.2]; exact up_lt_up h (by linarith)
        filter_upwards [hLc.eventually (gt_mem_nhds hup), Ioi_mem_nhds ha₀] with a h1 ha
        have := (hc_pos a z ha)
        rw [← this.2] at h1
        exact lt_of_up_lt this.1.1 h h1
    have hupb : ∀ᶠ a in 𝓝 a₀, c a z < c a₀ z + ε := by
      have hpos : 0 < c a₀ z := e0.1.1
      have hup : M.up (c a₀ z + ε) < L (a₀, z) := by
        rw [← e0.2]; exact up_lt_up hpos (by linarith)
      filter_upwards [hLc.eventually (lt_mem_nhds hup), Ioi_mem_nhds ha₀] with a h1 ha
      have := (hc_pos a z ha)
      rw [← this.2] at h1
      exact lt_of_up_lt (by linarith) this.1.1 h1
    filter_upwards [hlow, hupb] with a h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcbdd : ∀ a z, 0 < a → |M.up (c a z) - M.up a| ≤ δ₀ / (1 - r) := by
    intro a z ha
    have := hLdist 0 a z ha
    simp only [pow_zero, mul_one, cs, Function.iterate_zero, id, c₀] at this
    rw [(hc_pos a z ha).2, abs_sub_comm]
    exact this
  have hc : InC M c := ⟨hcmono, fun a z ha => (hc_pos a z ha).1.1, fun a z => by
    rcases le_or_gt a 0 with h | h
    · rw [hc_neg a z h]
    · exact (hc_pos a z h).1.2, hccont, ⟨_, hcbdd⟩⟩
  -- `u'(c_n) → u'(c)` uniformly.
  have hconv : ∀ n a z, 0 < a → |M.up (cs n a z) - M.up (c a z)| ≤ δ₀ / (1 - r) * r ^ n := by
    intro n a z ha
    rw [(hc_pos a z ha).2, div_mul_eq_mul_div]
    exact hLdist n a z ha
  -- `c` is a fixed point.
  have hfix : M.K c = c := by
    funext a z
    rcases le_or_gt a 0 with ha | ha
    · rw [K_of_nonpos c z ha, hc_neg a z ha]
    · have hle : ∀ n : ℕ, |M.up (M.K c a z) - M.up (c a z)| ≤
          r * (δ₀ / (1 - r) * r ^ n) + δ₀ / (1 - r) * r ^ (n + 1) := by
        intro n
        have hr1 : 0 < 1 - r := by linarith
        have h1 := K_contraction (δ := δ₀ / (1 - r) * r ^ n) hc (hmem n)
          (mul_nonneg (div_nonneg (abs_nonneg _) hr1.le) (pow_nonneg hr0 n)) (fun a z ha => by
          rw [abs_sub_comm]; exact hconv n a z ha) a z ha
        have h2 := hconv (n + 1) a z ha
        simp only [cs, Function.iterate_succ_apply'] at h2
        calc |M.up (M.K c a z) - M.up (c a z)|
            ≤ |M.up (M.K c a z) - M.up (M.K (M.K^[n] c₀) a z)| +
                |M.up (M.K (M.K^[n] c₀) a z) - M.up (c a z)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add h1 h2
      have hlim : Tendsto (fun n : ℕ => r * (δ₀ / (1 - r) * r ^ n) + δ₀ / (1 - r) * r ^ (n + 1))
          atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hβR
        have h' : Tendsto (fun n : ℕ => r ^ (n + 1)) atTop (𝓝 0) :=
          h.comp (tendsto_add_atTop_nat 1)
        simpa using ((h.const_mul (δ₀ / (1 - r))).const_mul r).add (h'.const_mul (δ₀ / (1 - r)))
      have h0 : |M.up (M.K c a z) - M.up (c a z)| ≤ 0 :=
        ge_of_tendsto hlim (Eventually.of_forall hle)
      have heq : M.up (M.K c a z) = M.up (c a z) := by
        have := abs_nonpos_iff.1 h0; linarith
      have hK := K_spec hc z ha
      have hcp := hc_pos a z ha
      rcases lt_trichotomy (M.K c a z) (c a z) with h | h | h
      · exact absurd heq (up_lt_up hK.1.1 h).ne'
      · exact h
      · exact absurd heq (up_lt_up hcp.1.1 h).ne
  exact ⟨c, hc, hfix, δ₀ / (1 - r), hconv⟩

/-- **Proposition `prop:politer`** (existence and uniqueness). -/
theorem existsUnique_fixedPoint (hβR : M.β * M.R < 1) :
    ∃ c, InC M c ∧ M.K c = c ∧ ∀ d, InC M d → M.K d = d → ∀ a z, 0 < a → d a z = c a z := by
  obtain ⟨c, hc, hfix, -⟩ := exists_fixedPoint hβR
  exact ⟨c, hc, hfix, fun d hd hKd => K_fixedPoint_unique hβR hd hc hKd hfix⟩

end WealthImpossibility.Coleman
