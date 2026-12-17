import Mathlib

/-!
# The Coleman (policy function) operator and Lemma 1 of the corrigendum

We work with marginal utility `u' = up` directly; the utility function itself never enters.

**Model** (Assumption 1 of the paper and Assumption 2' of the corrigendum).
* `up : ℝ → ℝ` is positive, continuous and strictly decreasing on `(0, ∞)`, with `up(0+) = ∞`
  (and measurable on `ℝ`; its values on `(-∞, 0]` are never used).
* `β > 0`, `R > 0`.
* The state `z` lives in a countable set `Z` with measurable singletons. Given today's state `z`,
  the joint law of tomorrow's state and income `(z', y')` is a probability measure `Q z` on
  `Z × ℝ`. Assumption 2' (`Z` finite, `y' = y(z', η')` with `η` i.i.d.) is the special case
  `Q z = Σ_{z'} Π(z, z') δ_{z'} ⊗ law(y(z', η))`.
* `y' > 0` almost surely and `sup_z E[u'(y') | z] < ∞`. (With the convention `u'(0) = ∞` of the
  corrigendum, the bound `sup_z E[u'(y') | z] < ∞` already forces `y' > 0` a.s.)

**Candidate policies** `𝒞` (`InC`): `c : ℝ → Z → ℝ` is increasing in `a`, positive and
continuous on `a > 0`, `c(a, z) ≤ a`, and `sup_{a > 0, z} |u'(c(a, z)) - u'(a)| < ∞`. (The paper
defines `c` only on `a > 0`; we ask `c` to be increasing with `c(a, z) ≤ a` on all of `ℝ`, which any
`c` in the paper's `𝒞` satisfies after setting `c(a, z) = a` for `a ≤ 0`.)

**Coleman operator** (eq. (coleman)): for `a > 0`, `(Kc)(a, z)` is the unique `t ∈ (0, a]` with
`u'(t) = max {βR E[u'(c(R(a - t) + y', z')) | z], u'(a)}`; for `a ≤ 0` we set `(Kc)(a, z) = a`.

Results:
* `exists_unique_root`, `K_spec`, `K_eq_of_root`: `K` is well defined (Lemma `lem:selfmap`,
  first part, using continuity of the candidate policy and the intermediate value theorem).
* `K_mem`: `K` maps `𝒞` into `𝒞` (Lemma `lem:selfmap`; continuity of `Kc` is proved here, it is
  not discussed in the paper).
* `K_contraction`: `sup |u'∘Kc - u'∘Kd| ≤ βR sup |u'∘c - u'∘d|` (Lemma `lem:contraction`).
* `K_fixedPoint_unique`: `K` has at most one fixed point in `𝒞` when `βR < 1`.
* `lemma1`: **Lemma 1 of the corrigendum.** If `βR < 1`, `m ∈ (0, 1)` and
  `u'(a) ≥ βR u'(R(1-m)a)` for all `a > 0`, then every fixed point `c` of `K` in `𝒞` satisfies
  `c(a, z) ≥ m a`.

**Modeling choice.** By Ma, Stachurski and Toda (2020, Theorem 2.2), under these assumptions and
`βR < 1` the operator `K` has a unique fixed point in `𝒞`, and it is the optimal consumption
policy. We do not formalize that theorem (nor existence of the fixed point): "the optimal policy"
is taken to mean "a fixed point of `K` in `𝒞`".
-/

open MeasureTheory Filter Topology Set

namespace WealthImpossibility.Coleman

/-- Primitives of the income fluctuation problem, in terms of marginal utility. -/
structure Model (Z : Type*) [MeasurableSpace Z] where
  up : ℝ → ℝ
  β : ℝ
  R : ℝ
  Q : Z → Measure (Z × ℝ)
  isProb : ∀ z, IsProbabilityMeasure (Q z)
  up_meas : Measurable up
  up_pos : ∀ x, 0 < x → 0 < up x
  up_anti : StrictAntiOn up (Ioi 0)
  up_cont : ContinuousOn up (Ioi 0)
  up_zero : Tendsto up (𝓝[>] 0) atTop
  β_pos : 0 < β
  R_pos : 0 < R
  y_pos : ∀ z, ∀ᵐ q ∂(Q z), 0 < q.2
  up_y_int : ∀ z, Integrable (fun q : Z × ℝ => up q.2) (Q z)
  up_y_bdd : ∃ B, ∀ z, ∫ q, up q.2 ∂(Q z) ≤ B

variable {Z : Type*} [MeasurableSpace Z] [Countable Z] [MeasurableSingletonClass Z]
  (M : Model Z)

attribute [instance] Model.isProb

/-- The set `𝒞` of candidate consumption policies. -/
structure InC (c : ℝ → Z → ℝ) : Prop where
  mono : ∀ z, Monotone (fun a => c a z)
  pos : ∀ a z, 0 < a → 0 < c a z
  le : ∀ a z, c a z ≤ a
  cont : ∀ z, ContinuousOn (fun a => c a z) (Ioi 0)
  bdd : ∃ K, ∀ a z, 0 < a → |M.up (c a z) - M.up a| ≤ K

namespace Model

/-- `E[u'(c(R(a - t) + y', z')) | z]`. -/
noncomputable def F (c : ℝ → Z → ℝ) (z : Z) (a t : ℝ) : ℝ :=
  ∫ q, M.up (c (M.R * (a - t) + q.2) q.1) ∂(M.Q z)

/-- The function whose root defines `(Kc)(a, z)`: `u'(t) - max {βR F, u'(a)}`. -/
noncomputable def g (c : ℝ → Z → ℝ) (z : Z) (a t : ℝ) : ℝ :=
  M.up t - max (M.β * M.R * M.F c z a t) (M.up a)

end Model

open Model

variable {M}

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma up_lt_up {x y : ℝ} (hx : 0 < x) (hxy : x < y) : M.up y < M.up x :=
  M.up_anti hx (lt_trans hx hxy : 0 < y) hxy

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma up_le_up {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : M.up y ≤ M.up x :=
  M.up_anti.antitoneOn hx (lt_of_lt_of_le hx hxy : 0 < y) hxy

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma lt_of_up_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : M.up x < M.up y) : y < x :=
  (M.up_anti.lt_iff_gt hx hy).1 h

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma le_of_up_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : M.up x ≤ M.up y) : y ≤ x :=
  (M.up_anti.le_iff_ge hx hy).1 h

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma βR_pos : 0 < M.β * M.R := mul_pos M.β_pos M.R_pos

/-- Measurability of the integrand. -/
lemma integrand_measurable {c : ℝ → Z → ℝ} (hc : ∀ z, Monotone (fun a => c a z)) (a t : ℝ) :
    Measurable (fun q : Z × ℝ => M.up (c (M.R * (a - t) + q.2) q.1)) := by
  refine measurable_from_prod_countable_right fun z => ?_
  exact M.up_meas.comp ((hc z).measurable.comp (measurable_const.add measurable_id))

variable {c d : ℝ → Z → ℝ}

omit [Countable Z] [MeasurableSingletonClass Z] in
/-- Pointwise bounds on the integrand: `0 < u'(c(x, z')) ≤ u'(y') + K` when `x ≥ y' > 0`. -/
lemma integrand_bound (hc : InC M c) {K : ℝ} (hK : ∀ a z, 0 < a → |M.up (c a z) - M.up a| ≤ K)
    {a t : ℝ} (hta : t ≤ a) (z : Z) :
    ∀ᵐ q ∂(M.Q z), 0 < M.up (c (M.R * (a - t) + q.2) q.1) ∧
      M.up (c (M.R * (a - t) + q.2) q.1) ≤ M.up q.2 + K := by
  filter_upwards [M.y_pos z] with q hq
  have hx : q.2 ≤ M.R * (a - t) + q.2 := by
    have := mul_nonneg M.R_pos.le (sub_nonneg.2 hta); linarith
  have hx0 : 0 < M.R * (a - t) + q.2 := lt_of_lt_of_le hq hx
  refine ⟨M.up_pos _ (hc.pos _ _ hx0), ?_⟩
  have h1 := hK _ q.1 hx0
  have h2 := up_le_up (M := M) hq hx
  have := (abs_le.1 h1).2
  linarith

lemma integrand_integrable (hc : InC M c) {a t : ℝ} (hta : t ≤ a) (z : Z) :
    Integrable (fun q : Z × ℝ => M.up (c (M.R * (a - t) + q.2) q.1)) (M.Q z) := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine Integrable.mono' ((M.up_y_int z).add (integrable_const K))
    (integrand_measurable hc.mono a t).aestronglyMeasurable ?_
  filter_upwards [integrand_bound hc hK hta z] with q hq
  rw [Real.norm_of_nonneg hq.1.le]
  exact hq.2

omit [Countable Z] [MeasurableSingletonClass Z] in
/-- `F` is nonnegative. -/
lemma F_nonneg (hc : InC M c) {a t : ℝ} (hta : t ≤ a) (z : Z) : 0 ≤ M.F c z a t := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine integral_nonneg_of_ae ?_
  filter_upwards [integrand_bound hc hK hta z] with q hq
  exact hq.1.le

/-- `F ≤ B + K` uniformly. -/
lemma F_le (hc : InC M c) {B K : ℝ} (hB : ∀ z, ∫ q, M.up q.2 ∂(M.Q z) ≤ B)
    (hK : ∀ a z, 0 < a → |M.up (c a z) - M.up a| ≤ K) {a t : ℝ} (hta : t ≤ a) (z : Z) :
    M.F c z a t ≤ B + K := by
  calc M.F c z a t ≤ ∫ q, (M.up q.2 + K) ∂(M.Q z) := by
        refine integral_mono_ae (integrand_integrable hc hta z)
          ((M.up_y_int z).add (integrable_const K)) ?_
        filter_upwards [integrand_bound hc hK hta z] with q hq
        exact hq.2
    _ = ∫ q, M.up q.2 ∂(M.Q z) + K := by
        rw [integral_add (M.up_y_int z) (integrable_const K)]
        simp
    _ ≤ B + K := by linarith [hB z]

/-- `F` is monotone: if `a₁ - t₁ ≥ a₂ - t₂ ≥ 0`, then `F(a₁, t₁) ≤ F(a₂, t₂)`. -/
lemma F_mono (hc : InC M c) {a₁ t₁ a₂ t₂ : ℝ} (h1 : t₁ ≤ a₁) (h2 : t₂ ≤ a₂)
    (h : a₂ - t₂ ≤ a₁ - t₁) (z : Z) : M.F c z a₁ t₁ ≤ M.F c z a₂ t₂ := by
  refine integral_mono_ae (integrand_integrable hc h1 z) (integrand_integrable hc h2 z) ?_
  filter_upwards [M.y_pos z] with q hq
  have hx0 : 0 < M.R * (a₂ - t₂) + q.2 := by
    have := mul_nonneg M.R_pos.le (sub_nonneg.2 h2); linarith
  have hle : M.R * (a₂ - t₂) + q.2 ≤ M.R * (a₁ - t₁) + q.2 := by
    have := mul_le_mul_of_nonneg_left h M.R_pos.le; linarith
  exact up_le_up (hc.pos _ _ hx0) (hc.mono q.1 hle)

/-- `F` is jointly continuous on `{(a, t) | t ≤ a}` (dominated convergence). -/
lemma F_continuousOn (hc : InC M c) (z : Z) :
    ContinuousOn (fun p : ℝ × ℝ => M.F c z p.1 p.2) {p | p.2 ≤ p.1} := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine continuousOn_of_dominated (bound := fun q => M.up q.2 + K)
    (fun p _ => (integrand_measurable hc.mono p.1 p.2).aestronglyMeasurable) ?_
    ((M.up_y_int z).add (integrable_const K)) ?_
  · intro p hp
    filter_upwards [integrand_bound hc hK hp z] with q hq
    rw [Real.norm_of_nonneg hq.1.le]
    exact hq.2
  · filter_upwards [M.y_pos z] with q hq
    have hmaps : MapsTo (fun p : ℝ × ℝ => M.R * (p.1 - p.2) + q.2) {p | p.2 ≤ p.1} (Ioi 0) := by
      intro p hp
      have := mul_nonneg M.R_pos.le (sub_nonneg.2 (show p.2 ≤ p.1 from hp))
      simp only [mem_Ioi]
      linarith
    have hin : ContinuousOn (fun p : ℝ × ℝ => M.R * (p.1 - p.2) + q.2) {p | p.2 ≤ p.1} :=
      ((continuous_const.mul (continuous_fst.sub continuous_snd)).add continuous_const).continuousOn
    have hcz : ContinuousOn (fun p : ℝ × ℝ => c (M.R * (p.1 - p.2) + q.2) q.1) {p | p.2 ≤ p.1} :=
      (hc.cont q.1).comp hin hmaps
    have hmaps2 : MapsTo (fun p : ℝ × ℝ => c (M.R * (p.1 - p.2) + q.2) q.1) {p | p.2 ≤ p.1}
        (Ioi 0) := fun p hp => hc.pos _ _ (hmaps hp)
    exact M.up_cont.comp hcz hmaps2

/-- `t ↦ F(a, t)` is continuous on `(-∞, a]`. -/
lemma F_continuousOn_t (hc : InC M c) (z : Z) (a : ℝ) :
    ContinuousOn (fun t => M.F c z a t) (Iic a) := by
  refine (F_continuousOn hc z).comp (continuous_const.prodMk continuous_id).continuousOn ?_
  intro t ht
  exact ht

/-- `a ↦ F(a, t)` is continuous on `[t, ∞)`. -/
lemma F_continuousOn_a (hc : InC M c) (z : Z) (t : ℝ) :
    ContinuousOn (fun a => M.F c z a t) (Ici t) := by
  refine (F_continuousOn hc z).comp (continuous_id.prodMk continuous_const).continuousOn ?_
  intro a ha
  exact ha

/-- `t ↦ g(a, t)` is strictly decreasing on `(0, a]`. -/
lemma g_strictAntiOn (hc : InC M c) (z : Z) (a : ℝ) :
    StrictAntiOn (fun t => M.g c z a t) (Ioc 0 a) := by
  intro t₁ h₁ t₂ h₂ hlt
  have hF : M.F c z a t₁ ≤ M.F c z a t₂ := F_mono hc h₁.2 h₂.2 (by linarith) z
  have hmax : max (M.β * M.R * M.F c z a t₁) (M.up a) ≤ max (M.β * M.R * M.F c z a t₂) (M.up a) :=
    max_le_max (mul_le_mul_of_nonneg_left hF (βR_pos (M := M)).le) le_rfl
  have hup := up_lt_up (M := M) h₁.1 hlt
  simp only [g]
  linarith

lemma g_continuousOn (hc : InC M c) (z : Z) (a : ℝ) :
    ContinuousOn (fun t => M.g c z a t) (Ioc 0 a) := by
  refine (M.up_cont.mono fun t ht => ht.1).sub
    (continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const))
  exact continuousOn_const.mul ((F_continuousOn_t hc z a).mono fun t ht => ht.2)

/-- **Lemma `lem:selfmap`, first part.** For `a > 0` the equation `g(a, t) = 0` has exactly one
root `t ∈ (0, a]`. -/
theorem exists_unique_root (hc : InC M c) (z : Z) {a : ℝ} (ha : 0 < a) :
    ∃! t, t ∈ Ioc 0 a ∧ M.g c z a t = 0 := by
  obtain ⟨B, hB⟩ := M.up_y_bdd
  obtain ⟨K, hK⟩ := hc.bdd
  set L := max (M.β * M.R * (B + K)) (M.up a)
  -- `g(a, a) ≤ 0`.
  have hga : M.g c z a a ≤ 0 := by simp only [g]; linarith [le_max_right (M.β * M.R * M.F c z a a) (M.up a)]
  -- Some `ε ∈ (0, a]` has `g(a, ε) ≥ 0`.
  obtain ⟨ε, hεL, hε0, hεa⟩ : ∃ ε, L ≤ M.up ε ∧ 0 < ε ∧ ε < a := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ M.up t := M.up_zero.eventually (eventually_ge_atTop L)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
    obtain ⟨ε, h1, h2⟩ := (h1.and h2).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  have hgε : 0 ≤ M.g c z a ε := by
    simp only [g]
    have hF := F_le hc hB hK hεa.le z
    have : max (M.β * M.R * M.F c z a ε) (M.up a) ≤ L :=
      max_le_max (mul_le_mul_of_nonneg_left hF (βR_pos (M := M)).le) le_rfl
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' hεa.le
    ((g_continuousOn hc z a).mono fun t ht => ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩) ⟨hga, hgε⟩
  have htmem : t ∈ Ioc 0 a := ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩
  refine ⟨t, ⟨htmem, hgt⟩, fun s hs => ?_⟩
  exact (g_strictAntiOn hc z a).injOn hs.1 htmem (hs.2.trans hgt.symm)

namespace Model

variable (M) in
open Classical in
/-- **The Coleman operator** (eq. (coleman)). -/
noncomputable def K (c : ℝ → Z → ℝ) (a : ℝ) (z : Z) : ℝ :=
  if h : 0 < a ∧ ∃ t, t ∈ Ioc 0 a ∧ M.g c z a t = 0 then Classical.choose h.2 else a

end Model

/-- Defining property of `Kc` for `a > 0`. -/
theorem K_spec (hc : InC M c) (z : Z) {a : ℝ} (ha : 0 < a) :
    M.K c a z ∈ Ioc 0 a ∧ M.g c z a (M.K c a z) = 0 := by
  have h : 0 < a ∧ ∃ t, t ∈ Ioc 0 a ∧ M.g c z a t = 0 :=
    ⟨ha, (exists_unique_root hc z ha).exists⟩
  simp only [K, h]
  exact Classical.choose_spec h.2

theorem K_eq_of_root (hc : InC M c) (z : Z) {a t : ℝ} (ha : 0 < a) (ht : t ∈ Ioc 0 a)
    (hg : M.g c z a t = 0) : M.K c a z = t :=
  (exists_unique_root hc z ha).unique (K_spec hc z ha) ⟨ht, hg⟩

omit [Countable Z] [MeasurableSingletonClass Z] in
lemma K_of_nonpos (c : ℝ → Z → ℝ) (z : Z) {a : ℝ} (ha : a ≤ 0) : M.K c a z = a := by
  classical
  simp only [K]
  rw [dite_eq_right_iff.2 (fun h => absurd h.1 (not_lt.2 ha))]

/-- The Euler equation satisfied by `Kc`. -/
theorem K_euler (hc : InC M c) (z : Z) {a : ℝ} (ha : 0 < a) :
    M.up (M.K c a z) = max (M.β * M.R * M.F c z a (M.K c a z)) (M.up a) := by
  have := (K_spec hc z ha).2
  simp only [g] at this
  linarith

/-- If `Kc(a, z) < a`, the borrowing constraint does not bind:
`u'(Kc) = βR E[u'(c(R(a - Kc) + y', z')) | z]`. -/
theorem K_euler_interior (hc : InC M c) (z : Z) {a : ℝ} (ha : 0 < a) (hlt : M.K c a z < a) :
    M.up (M.K c a z) = M.β * M.R * M.F c z a (M.K c a z) := by
  have h := K_euler hc z ha
  have hup : M.up a < M.up (M.K c a z) := up_lt_up (K_spec hc z ha).1.1 hlt
  rw [h] at hup ⊢
  exact max_eq_left (le_of_lt (lt_max_iff.1 hup |>.resolve_right (lt_irrefl _)))

/-- `Kc` is increasing in `a` (Lemma `lem:selfmap`). -/
theorem K_mono (hc : InC M c) (z : Z) : Monotone (fun a => M.K c a z) := by
  intro a₁ a₂ h
  simp only
  rcases le_or_gt a₁ 0 with h1 | h1
  · rw [K_of_nonpos c z h1]
    rcases le_or_gt a₂ 0 with h2 | h2
    · rw [K_of_nonpos c z h2]; exact h
    · exact h1.trans (K_spec hc z h2).1.1.le
  · have h2 : 0 < a₂ := lt_of_lt_of_le h1 h
    by_contra hlt
    replace hlt := not_le.1 hlt
    set t₁ := M.K c a₁ z
    set t₂ := M.K c a₂ z
    have hs1 := K_spec hc z h1
    have hs2 := K_spec hc z h2
    have hup : M.up t₁ < M.up t₂ := up_lt_up hs2.1.1 hlt
    have hF : M.F c z a₂ t₂ ≤ M.F c z a₁ t₁ :=
      F_mono hc hs2.1.2 hs1.1.2 (by linarith) z
    have hmax : max (M.β * M.R * M.F c z a₂ t₂) (M.up a₂) ≤
        max (M.β * M.R * M.F c z a₁ t₁) (M.up a₁) :=
      max_le_max (mul_le_mul_of_nonneg_left hF (βR_pos (M := M)).le) (up_le_up h1 h)
    rw [← K_euler hc z h1, ← K_euler hc z h2] at hmax
    linarith

/-- `Kc` is continuous in `a` on `(0, ∞)` (needed for `Kc ∈ 𝒞`). -/
theorem K_continuousOn (hc : InC M c) (z : Z) : ContinuousOn (fun a => M.K c a z) (Ioi 0) := by
  intro a₀ ha₀
  have ha₀ : 0 < a₀ := ha₀
  refine ContinuousAt.continuousWithinAt ?_
  set t₀ := M.K c a₀ z
  have hs := K_spec hc z ha₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- Continuity of `a ↦ g(a, s)` at `a₀`, for fixed `s < a₀`.
  have hgcont : ∀ s, 0 < s → s < a₀ → ContinuousAt (fun a => M.g c z a s) a₀ := by
    intro s hs0 hsa
    have hFc : ContinuousAt (fun a => M.F c z a s) a₀ :=
      (F_continuousOn_a hc z s).continuousAt (Ici_mem_nhds hsa)
    exact continuousAt_const.sub ((continuousAt_const.mul hFc).max
      (M.up_cont.continuousAt (Ioi_mem_nhds ha₀)))
  -- Lower bound: `Kc(a) > t₀ - ε` for `a` near `a₀`.
  have hlow : ∀ᶠ a in 𝓝 a₀, t₀ - ε < M.K c a z := by
    rcases le_or_gt (t₀ - ε) 0 with hle | hlt
    · filter_upwards [Ioi_mem_nhds ha₀] with a ha
      exact lt_of_le_of_lt hle (K_spec hc z ha).1.1
    · set s := t₀ - ε
      have hsa : s < a₀ := by linarith [hs.1.2]
      have hgs : 0 < M.g c z a₀ s := by
        have := (g_strictAntiOn hc z a₀) ⟨hlt, hsa.le⟩ hs.1 (by linarith)
        simp only [hs.2] at this; exact this
      filter_upwards [(hgcont s hlt hsa).eventually (Ioi_mem_nhds hgs), Ioi_mem_nhds hsa]
        with a hga hsa'
      have ha : 0 < a := lt_trans hlt hsa'
      have hsa : s ≤ a := hsa'.le
      by_contra hle
      replace hle := not_lt.1 hle
      have hKs := K_spec hc z ha
      have := (g_strictAntiOn hc z a).antitoneOn ⟨hKs.1.1, hKs.1.2⟩ ⟨hlt, hsa⟩ hle
      simp only [hKs.2] at this
      exact absurd (hga : 0 < M.g c z a s) (not_lt.2 this)
  -- Upper bound: `Kc(a) < t₀ + ε` for `a` near `a₀`.
  have hup : ∀ᶠ a in 𝓝 a₀, M.K c a z < t₀ + ε := by
    rcases hs.1.2.lt_or_eq with hlt | heq
    · set s := min (t₀ + ε / 2) ((t₀ + a₀) / 2)
      have hs1 : t₀ < s := lt_min (by linarith) (by linarith)
      have hs2 : s < a₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hs3 : s < t₀ + ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs0 : 0 < s := lt_trans hs.1.1 hs1
      have hgs : M.g c z a₀ s < 0 := by
        have := (g_strictAntiOn hc z a₀) hs.1 ⟨hs0, hs2.le⟩ hs1
        simp only [hs.2] at this; exact this
      filter_upwards [(hgcont s hs0 hs2).eventually (Iio_mem_nhds hgs), Ioi_mem_nhds hs2]
        with a hga hsa
      have ha : 0 < a := lt_trans hs0 hsa
      by_contra hle
      replace hle := not_lt.1 hle
      have hKs := K_spec hc z ha
      have hle' : s ≤ M.K c a z := le_trans hs3.le hle
      have := (g_strictAntiOn hc z a).antitoneOn ⟨hs0, hsa.le⟩ ⟨hKs.1.1, hKs.1.2⟩ hle'
      simp only [hKs.2] at this
      exact absurd (hga : M.g c z a s < 0) (not_lt.2 this)
    · filter_upwards [Ioi_mem_nhds ha₀, Iio_mem_nhds (by linarith : a₀ < a₀ + ε)] with a ha ha'
      have := (K_spec hc z ha).1.2
      rw [show t₀ = a₀ from heq]
      exact lt_of_le_of_lt this ha'
  filter_upwards [hlow, hup] with a h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma `lem:selfmap`.** `K` maps `𝒞` into `𝒞`. -/
theorem K_mem (hc : InC M c) : InC M (M.K c) := by
  obtain ⟨B, hB⟩ := M.up_y_bdd
  obtain ⟨K, hK⟩ := hc.bdd
  refine ⟨K_mono hc, fun a z ha => (K_spec hc z ha).1.1, fun a z => ?_, K_continuousOn hc,
    ⟨M.β * M.R * (B + K), fun a z ha => ?_⟩⟩
  · rcases le_or_gt a 0 with h | h
    · rw [K_of_nonpos c z h]
    · exact (K_spec hc z h).1.2
  · have hs := K_spec hc z ha
    have hge : M.up a ≤ M.up (M.K c a z) := up_le_up hs.1.1 hs.1.2
    have hF := F_le hc hB hK hs.1.2 z
    have hF0 := F_nonneg hc hs.1.2 z
    rw [abs_of_nonneg (by linarith), K_euler hc z ha]
    rcases le_total (M.β * M.R * M.F c z a (M.K c a z)) (M.up a) with h | h
    · rw [max_eq_right h]
      have := mul_nonneg (βR_pos (M := M)).le (show 0 ≤ B + K by linarith)
      linarith
    · rw [max_eq_left h]
      have := mul_le_mul_of_nonneg_left hF (βR_pos (M := M)).le
      linarith [M.up_pos a ha]

/-- **Lemma `lem:contraction`.** If `|u'(c) - u'(d)| ≤ δ` on `a > 0`, then
`|u'(Kc) - u'(Kd)| ≤ βR δ` on `a > 0`. -/
theorem K_contraction (hc : InC M c) (hd : InC M d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a z, 0 < a → |M.up (c a z) - M.up (d a z)| ≤ δ) :
    ∀ a z, 0 < a → |M.up (M.K c a z) - M.up (M.K d a z)| ≤ M.β * M.R * δ := by
  -- One-sided bound, then symmetry.
  have key : ∀ {c d : ℝ → Z → ℝ}, InC M c → InC M d →
      (∀ a z, 0 < a → |M.up (c a z) - M.up (d a z)| ≤ δ) →
      ∀ a z, 0 < a → M.up (M.K c a z) - M.up (M.K d a z) ≤ M.β * M.R * δ := by
    intro c d hc hd h a z ha
    set t₁ := M.K c a z
    set t₂ := M.K d a z
    have hs1 := K_spec hc z ha
    have hs2 := K_spec hd z ha
    rcases le_or_gt (M.up t₁) (M.up t₂) with hle | hlt
    · have := mul_nonneg (βR_pos (M := M)).le hδ
      linarith
    · have ht : t₁ < t₂ := lt_of_up_lt hs2.1.1 hs1.1.1 hlt
      have he1 := K_euler_interior hc z ha (lt_of_lt_of_le ht hs2.1.2)
      have he2 : M.β * M.R * M.F d z a t₂ ≤ M.up t₂ := by
        rw [K_euler hd z ha]; exact le_max_left _ _
      have hFd : M.F d z a t₁ ≤ M.F d z a t₂ := F_mono hd hs1.1.2 hs2.1.2 (by linarith) z
      have hdiff : M.F c z a t₁ - M.F d z a t₁ ≤ δ := by
        rw [F, F, ← integral_sub (integrand_integrable hc hs1.1.2 z)
          (integrand_integrable hd hs1.1.2 z)]
        calc ∫ q, (M.up (c (M.R * (a - t₁) + q.2) q.1) - M.up (d (M.R * (a - t₁) + q.2) q.1))
              ∂(M.Q z) ≤ ∫ _q, δ ∂(M.Q z) := by
              refine integral_mono_ae ((integrand_integrable hc hs1.1.2 z).sub
                (integrand_integrable hd hs1.1.2 z)) (integrable_const δ) ?_
              filter_upwards [M.y_pos z] with q hq
              have hx0 : 0 < M.R * (a - t₁) + q.2 := by
                have := mul_nonneg M.R_pos.le (sub_nonneg.2 hs1.1.2); linarith
              exact (abs_le.1 (h _ q.1 hx0)).2
          _ = δ := by simp
      have := mul_le_mul_of_nonneg_left hFd (βR_pos (M := M)).le
      have := mul_le_mul_of_nonneg_left hdiff (βR_pos (M := M)).le
      rw [he1]
      nlinarith
  intro a z ha
  rw [abs_le]
  constructor
  · have := key hd hc (fun a z ha => by rw [abs_sub_comm]; exact h a z ha) a z ha
    linarith
  · exact key hc hd h a z ha

/-- Iterating the contraction. -/
theorem K_iterate_contraction (hc : InC M c) (hd : InC M d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a z, 0 < a → |M.up (c a z) - M.up (d a z)| ≤ δ) (n : ℕ) :
    InC M (M.K^[n] c) ∧ InC M (M.K^[n] d) ∧ ∀ a z, 0 < a →
      |M.up ((M.K^[n] c) a z) - M.up ((M.K^[n] d) a z)| ≤ (M.β * M.R) ^ n * δ := by
  induction n with
  | zero => simpa using ⟨hc, hd, h⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨K_mem h1, K_mem h2, fun a z ha => ?_⟩
    have := K_contraction h1 h2 (mul_nonneg (pow_nonneg (βR_pos (M := M)).le n) hδ) h3 a z ha
    rw [pow_succ]
    linarith [show M.β * M.R * ((M.β * M.R) ^ n * δ) = (M.β * M.R) ^ n * (M.β * M.R) * δ by ring]

/-- If `|x| ≤ rⁿ δ` for all `n`, with `0 ≤ r < 1`, then `x = 0`. -/
lemma eq_zero_of_abs_le_pow {x r δ : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (h : ∀ n : ℕ, |x| ≤ r ^ n * δ) :
    x = 0 := by
  have hlim : Tendsto (fun n : ℕ => r ^ n * δ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const δ
  have : |x| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall h)
  exact abs_nonpos_iff.1 this

/-- `K` has at most one fixed point in `𝒞` when `βR < 1`. -/
theorem K_fixedPoint_unique (hβR : M.β * M.R < 1) (hc : InC M c) (hd : InC M d)
    (hKc : M.K c = c) (hKd : M.K d = d) : ∀ a z, 0 < a → c a z = d a z := by
  obtain ⟨Kc, hKc'⟩ := hc.bdd
  obtain ⟨Kd, hKd'⟩ := hd.bdd
  have hδ : ∀ a z, 0 < a → |M.up (c a z) - M.up (d a z)| ≤ |Kc| + |Kd| := by
    intro a z ha
    calc |M.up (c a z) - M.up (d a z)|
        ≤ |M.up (c a z) - M.up a| + |M.up a - M.up (d a z)| := abs_sub_le _ _ _
      _ ≤ |Kc| + |Kd| := by
        rw [abs_sub_comm (M.up a)]
        exact add_le_add ((hKc' a z ha).trans (le_abs_self _)) ((hKd' a z ha).trans (le_abs_self _))
  intro a z ha
  have hiter := fun n => (K_iterate_contraction hc hd (by positivity) hδ n).2.2 a z ha
  simp only [Function.iterate_fixed hKc, Function.iterate_fixed hKd] at hiter
  have h0 := eq_zero_of_abs_le_pow (βR_pos (M := M)).le hβR hiter
  have hc0 := hc.pos a z ha
  have hd0 := hd.pos a z ha
  rcases lt_trichotomy (c a z) (d a z) with h | h | h
  · exact absurd (sub_eq_zero.1 h0) (up_lt_up hc0 h).ne'
  · exact h
  · exact absurd (sub_eq_zero.1 h0) (up_lt_up hd0 h).ne

end WealthImpossibility.Coleman
