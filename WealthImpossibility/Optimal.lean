import WealthImpossibility.Existence
import WealthPreference

/-!
# The fixed point of the Coleman operator is the optimal policy

In `Coleman.lean` "the optimal consumption policy" was taken to mean "the fixed point of `K` in
`𝒞`" (Ma, Stachurski and Toda 2020, Theorem 2.2). Here we prove it, using the companion
formalization of Ma and Toda, "Wealth Preferences and the Upper Tail of Consumption"
(arXiv:2509.12195; Lean package `WealthPreference`), whose Theorem `thm:existence` (iii) shows
that the fixed point of the time iteration operator satisfies the Euler equation and the
transversality condition and overtakes every feasible policy.

**Embedding.** For a finite state space `Z` (as in Assumption 2' of the corrigendum), the model
of this paper is the special case of the wealth-preference model with no wealth utility
(`v' = 0`), constant discount factor `β̂ = β` and return `R̂ = R`, and the joint law of
`(Ẑ, Ŷ)` given by `Q z`: `toWP` builds that model. Its candidate set `𝒞` is the same, and its
operator `T` coincides with `K` (`T_eq_K`), so a fixed point of `K` is a fixed point of `T`.

**Assumptions.** Assumption `asmp:Euler` of the wealth-preference paper becomes, here,
* (i): `βR < 1` and `E_z u'(Ŷ) < ∞` (already part of the model);
* (ii): `β < 1` and `E_z Ŷ < ∞`.
Condition (ii) is used only for the transversality condition; Remark 1 of the wealth-preference
paper shows that it cannot simply be dropped (with `E Ŷ = ∞` transversality can fail).

**Optimality** is in the overtaking sense (Brock 1970), comparing the expected utility
`V_{c,T}(a, z) = E Σ_{t ≤ T} β^t u(c_t)` of the first `T + 1` periods, for policies whose
`V_{c,T}` are finite (`fixedPoint_optimal`).
-/

open MeasureTheory Filter Topology Set

namespace WealthImpossibility.Coleman

open WealthPreference (sz sβ sR sY nextW)

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] (M : Model Z)

/-- Embedding of the shock `(ẑ, ŷ)` into the wealth-preference shock `(ẑ, β, R, ŷ)`. -/
def embed (q : Z × ℝ) : Z × ℝ × ℝ × ℝ := (q.1, M.β, M.R, q.2)

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
lemma measurable_embed : Measurable (embed M) :=
  measurable_fst.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_snd))

namespace Model

/-- The model as a wealth-preference model with `v' = 0` and constant `β`, `R`. -/
noncomputable def toWP : WealthPreference.Model Z where
  up := M.up
  vp := fun _ => 0
  Q z := (M.Q z).map (embed M)
  isProb _ := inferInstance
  up_meas := M.up_meas
  vp_meas := measurable_const
  up_pos := M.up_pos
  up_anti := M.up_anti
  up_cont := M.up_cont
  up_zero := M.up_zero
  vp_nonneg := fun _ _ => le_rfl
  vp_anti := fun _ _ _ _ _ => le_rfl
  vp_cont := continuousOn_const
  β_nonneg _ := (ae_map_iff (measurable_embed M).aemeasurable
    (measurableSet_le measurable_const measurable_snd.fst)).2 (ae_of_all _ fun _ => M.β_pos.le)
  R_nonneg _ := (ae_map_iff (measurable_embed M).aemeasurable
    (measurableSet_le measurable_const measurable_snd.snd.fst)).2
      (ae_of_all _ fun _ => M.R_pos.le)
  Y_pos z := (ae_map_iff (measurable_embed M).aemeasurable
    (measurableSet_lt measurable_const measurable_snd.snd.snd)).2 (M.y_pos z)

end Model

variable {M}

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
@[simp] lemma toWP_up : M.toWP.up = M.up := rfl

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
@[simp] lemma toWP_vp : M.toWP.vp = fun _ => 0 := rfl

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
lemma toWP_Q (z : Z) : M.toWP.Q z = (M.Q z).map (embed M) := rfl

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
/-- `β̂ = β` and `R̂ = R` almost surely. -/
lemma toWP_βR (z : Z) : ∀ᵐ q ∂(M.toWP.Q z), sβ q = M.β ∧ sR q = M.R := by
  rw [toWP_Q]
  refine (ae_map_iff (measurable_embed M).aemeasurable ?_).2 (ae_of_all _ fun _ => ⟨rfl, rfl⟩)
  exact (measurableSet_eq_fun measurable_snd.fst measurable_const).inter
    (measurableSet_eq_fun measurable_snd.snd.fst measurable_const)

omit [Fintype Z] [DecidableEq Z] [MeasurableSingletonClass Z] in
/-- The candidate sets coincide. -/
lemma inC_toWP {c : ℝ → Z → ℝ} (hc : InC M c) : WealthPreference.InC M.toWP c :=
  ⟨hc.mono, hc.pos, hc.le, hc.cont, hc.bdd⟩

/-- **Assumption `asmp:Euler` (i)** for the embedded model: `βR < 1` (with `Z` nonempty). -/
lemma asm2i_toWP [Nonempty Z] (hβR : M.β * M.R < 1) : WealthPreference.Asm2i M.toWP where
  int_βR z := by
    rw [toWP_Q]
    refine (integrable_map_measure (by fun_prop) (measurable_embed M).aemeasurable).2 ?_
    exact integrable_const (M.β * M.R)
  int_βRup z := by
    rw [toWP_Q]
    refine (integrable_map_measure
      ((measurable_snd.fst.mul measurable_snd.snd.fst).mul
        (M.up_meas.comp measurable_snd.snd.snd)).aestronglyMeasurable
      (measurable_embed M).aemeasurable).2 ?_
    exact (M.up_y_int z).const_mul (M.β * M.R)
  int_βRvp z := by
    simp only [toWP_vp, mul_zero]
    exact integrable_zero _ _ _
  spec := by
    rw [(WealthPreference.exmp_const_beta_R M.β_pos.le M.R_pos toWP_βR 0).2.1]
    exact ENNReal.ofReal_lt_one.2 hβR

/-- **Assumption `asmp:Euler` (ii)** for the embedded model: `β < 1` and `E_z Ŷ < ∞`. -/
lemma asm2ii_toWP [Nonempty Z] (hβ : M.β < 1)
    (hy : ∀ z, Integrable (fun q : Z × ℝ => q.2) (M.Q z)) : WealthPreference.Asm2ii M.toWP where
  int_β z := by
    rw [toWP_Q]
    refine (integrable_map_measure (by fun_prop) (measurable_embed M).aemeasurable).2 ?_
    exact integrable_const M.β
  int_βY z := by
    rw [toWP_Q]
    refine (integrable_map_measure (by fun_prop) (measurable_embed M).aemeasurable).2 ?_
    exact (hy z).const_mul M.β
  spec := by
    rw [(WealthPreference.exmp_const_beta_R M.β_pos.le M.R_pos toWP_βR 0).1]
    exact ENNReal.ofReal_lt_one.2 hβ

/-- `g_c(a - t, z) = βR F_c(z, a, t)` in the embedded model. -/
lemma toWP_g {c : ℝ → Z → ℝ} (hc : InC M c) (z : Z) (a t : ℝ) :
    M.toWP.g c z (a - t) = M.β * M.R * M.F c z a t := by
  simp only [WealthPreference.Model.g, WealthPreference.Model.integrand, toWP_Q, Model.F]
  rw [integral_map (measurable_embed M).aemeasurable]
  · simp only [embed, sβ, sR, nextW, sY, sz, toWP_up, toWP_vp, add_zero]
    rw [integral_const_mul]
  · refine Measurable.aestronglyMeasurable ?_
    exact WealthPreference.integrand_measurable (M := M.toWP) hc.mono _

/-- **The time iteration operator of the wealth-preference model is the Coleman operator.** -/
theorem T_eq_K [Nonempty Z] (hβR : M.β * M.R < 1) {c : ℝ → Z → ℝ} (hc : InC M c) :
    M.toWP.T c = M.K c := by
  funext a z
  rcases le_or_gt a 0 with ha | ha
  · rw [K_of_nonpos c z ha]
    simp [WealthPreference.Model.T, not_lt.2 ha]
  · obtain ⟨hmem, hroot⟩ := K_spec hc z ha
    refine WealthPreference.T_eq_of_root (asm2i_toWP hβR) (inC_toWP hc) z ha hmem ?_
    simp only [WealthPreference.Model.G, toWP_g hc]
    simpa [Model.g] using hroot

/-- **The fixed point of `K` is the optimal policy.** Let `Z` be finite, `βR < 1`, `β < 1` and
`E_z ŷ < ∞`, and let `u` be a utility with `u' = up`. Then a fixed point `c ∈ 𝒞` of `K`
satisfies the Euler equation and the transversality condition, and overtakes every feasible
policy `c₂` (for which the expected `T`-period utilities are finite). -/
theorem fixedPoint_optimal [Nonempty Z] (hβ : M.β < 1) (hβR : M.β * M.R < 1)
    (hy : ∀ z, Integrable (fun q : Z × ℝ => q.2) (M.Q z)) {u : ℝ → ℝ}
    (hu : ∀ x, 0 < x → HasDerivAt u (M.up x) x) {c : ℝ → Z → ℝ} (hc : InC M c)
    (hfix : M.K c = c) :
    WealthPreference.Model.EulerEq M.toWP c ∧ WealthPreference.Model.Transversality M.toWP c ∧
      ∀ c₂, WealthPreference.Feasible c₂ →
        (∀ T w z, 0 < w → Integrable (WealthPreference.dsum (WealthPreference.polStep c)
          (fun x => u (c x.1 x.2) + 0) T (w, z)) (M.toWP.path T z)) →
        (∀ T w z, 0 < w → Integrable (WealthPreference.dsum (WealthPreference.polStep c₂)
          (fun x => u (c₂ x.1 x.2) + 0) T (w, z)) (M.toWP.path T z)) →
        WealthPreference.Model.Overtakes M.toWP u (fun _ => 0) c c₂ := by
  have hfixT : M.toWP.T c = c := by rw [T_eq_K hβR hc, hfix]
  exact WealthPreference.thm_existence_iii (M := M.toWP) hu (fun _ _ => hasDerivAt_const _ _)
    (asm2i_toWP hβR) (asm2ii_toWP hβ hy) (inC_toWP hc) hfixT

/-- **Existence of the optimal policy** (Proposition `prop:politer`, optimality included): under
the same assumptions, `K` has a unique fixed point in `𝒞`, and it is optimal. -/
theorem prop_politer [Nonempty Z] (hβ : M.β < 1) (hβR : M.β * M.R < 1)
    (hy : ∀ z, Integrable (fun q : Z × ℝ => q.2) (M.Q z)) {u : ℝ → ℝ}
    (hu : ∀ x, 0 < x → HasDerivAt u (M.up x) x) :
    ∃ c, InC M c ∧ M.K c = c ∧ (∀ d, InC M d → M.K d = d → d = c) ∧
      WealthPreference.Model.EulerEq M.toWP c ∧ WealthPreference.Model.Transversality M.toWP c ∧
      ∀ c₂, WealthPreference.Feasible c₂ →
        (∀ T w z, 0 < w → Integrable (WealthPreference.dsum (WealthPreference.polStep c)
          (fun x => u (c x.1 x.2) + 0) T (w, z)) (M.toWP.path T z)) →
        (∀ T w z, 0 < w → Integrable (WealthPreference.dsum (WealthPreference.polStep c₂)
          (fun x => u (c₂ x.1 x.2) + 0) T (w, z)) (M.toWP.path T z)) →
        WealthPreference.Model.Overtakes M.toWP u (fun _ => 0) c c₂ := by
  obtain ⟨c, hc, hfix, huniq⟩ := existsUnique_fixedPoint (M := M) hβR
  refine ⟨c, hc, hfix, fun d hd hKd => funext fun a => funext fun z => ?_,
    fixedPoint_optimal hβ hβR hy hu hc hfix⟩
  rcases le_or_gt a 0 with ha | ha
  · rw [← hKd, ← hfix, K_of_nonpos d z ha, K_of_nonpos c z ha]
  · exact huniq d hd hKd a z ha

end WealthImpossibility.Coleman
