import Theorems.FisherTippettGnedenko.A
import Theorems.FisherTippettGnedenko.B
import Theorems.FisherTippettGnedenko.Equiv

/-!
# Fisher–Tippett–Gnedenko: proof (Euler)

We prove the elementary form `B.Statement` and transfer it to `A.Statement` through the locked
equivalence `equiv`. Route (classical, no generalised inverses):
1. `affine_unique`: a non-degenerate distribution function has only the trivial affine
   self-representation `G = G ∘ (ρ·+σ)` (ρ = 1, σ = 0).
2. `conv_types`: convergence of types (Khinchin), existence form, via a convergent subsequence of
   the affine maps (`IsCompact.tendsto_subseq'`) and a sandwich at continuity points.
3. `max_stable_nat`, `stable_rat`, `stable_real`: `G ^ t = G ∘ (affine)` for integer, rational,
   then real `t > 0` (the last step reuses `conv_types` with `Hₙ = G`).
4. `classify`: write `G ^ t = G (α t * x + β t)`; uniqueness makes `t ↦ (α t, β t)` a
   homomorphism, a bounded Cauchy equation (`additive_linear`) gives `α t = t ^ θ`; `θ = 0` gives
   Gumbel, `θ ≠ 0` gives a common fixed point `p` and Fréchet (`θ < 0`) or Weibull (`θ > 0`).
-/

open Filter Topology Set

namespace TuriMath.FisherTippettGnedenko.Proof

open B

/-- If `g(t) = g(r t)` for all `t`, `r > 1`, and `g` is a distribution function shifted so that its
only possible jump is at `0`, then `g` is degenerate: contradiction with a value in `(0,1)`. -/
lemma not_mid_of_scale {G : ℝ → ℝ} (hG : IsDistFun G) {p r : ℝ} (hr : 1 < r)
    (h : ∀ t, G (p + t) = G (p + r * t)) (x0 : ℝ) (h0 : 0 < G x0) (h1 : G x0 < 1) : False := by
  have hk : ∀ (k : ℕ) t, G (p + t) = G (p + r ^ k * t) := by
    intro k
    induction k with
    | zero => intro t; simp
    | succ k ih =>
      intro t
      rw [ih t, h (r ^ k * t)]
      congr 2
      ring
  have hrk : Tendsto (fun k : ℕ => r ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hr
  have hpos : ∀ t, 0 < t → G (p + t) = 1 := by
    intro t ht
    have h1 : Tendsto (fun k : ℕ => G (p + r ^ k * t)) atTop (𝓝 1) :=
      hG.2.2.2.comp (tendsto_atTop_add_const_left _ _ (hrk.atTop_mul_const ht))
    have : (fun k : ℕ => G (p + r ^ k * t)) = fun _ => G (p + t) := funext fun k => (hk k t).symm
    rw [this] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hneg : ∀ t, t < 0 → G (p + t) = 0 := by
    intro t ht
    have h1 : Tendsto (fun k : ℕ => G (p + r ^ k * t)) atTop (𝓝 0) :=
      hG.2.2.1.comp (tendsto_atBot_add_const_left _ _ (hrk.atTop_mul_const_of_neg ht))
    have : (fun k : ℕ => G (p + r ^ k * t)) = fun _ => G (p + t) := funext fun k => (hk k t).symm
    rw [this] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  -- value at p by right-continuity
  have hp : G p = 1 := by
    have hc := hG.2.1 p
    have h2 : Tendsto G (𝓝[>] p) (𝓝 (G p)) := hc.mono Ioi_subset_Ici_self
    have h3 : Tendsto G (𝓝[>] p) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have := hpos (y - p) (by simpa using hy)
      simpa using this.symm
    exact tendsto_nhds_unique h2 h3
  rcases lt_trichotomy x0 p with hx | hx | hx
  · have := hneg (x0 - p) (by linarith); simp at this; linarith
  · subst hx; linarith
  · have := hpos (x0 - p) (by linarith); simp at this; linarith

/-- A non-degenerate distribution function has only the trivial affine self-representation. -/
lemma affine_unique {G : ℝ → ℝ} (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1)
    {ρ σ : ℝ} (hρ : 0 < ρ) (h : ∀ y, G y = G (ρ * y + σ)) : ρ = 1 ∧ σ = 0 := by
  obtain ⟨x0, h0, h1⟩ := hmid
  by_cases hρ1 : ρ = 1
  · subst hρ1
    refine ⟨rfl, ?_⟩
    by_contra hσ
    have hk : ∀ (k : ℕ) y, G y = G (y + k * σ) := by
      intro k
      induction k with
      | zero => intro y; simp
      | succ k ih =>
        intro y
        rw [ih y, h (y + k * σ)]
        congr 1
        push_cast; ring
    rcases lt_or_gt_of_ne hσ with hs | hs
    · have h2 : Tendsto (fun k : ℕ => G (x0 + k * σ)) atTop (𝓝 0) :=
        hG.2.2.1.comp (tendsto_atBot_add_const_left _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hs))
      have : (fun k : ℕ => G (x0 + k * σ)) = fun _ => G x0 := funext fun k => (hk k x0).symm
      rw [this] at h2
      have := tendsto_nhds_unique tendsto_const_nhds h2
      linarith
    · have h2 : Tendsto (fun k : ℕ => G (x0 + k * σ)) atTop (𝓝 1) :=
        hG.2.2.2.comp (tendsto_atTop_add_const_left _ _
          (tendsto_natCast_atTop_atTop.atTop_mul_const hs))
      have : (fun k : ℕ => G (x0 + k * σ)) = fun _ => G x0 := funext fun k => (hk k x0).symm
      rw [this] at h2
      have := tendsto_nhds_unique tendsto_const_nhds h2
      linarith
  · exfalso
    set p := σ / (1 - ρ) with hp
    have hT : ∀ t, G (p + t) = G (p + ρ * t) := by
      intro t
      rw [h (p + t)]
      congr 1
      have : (1 - ρ) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ1)
      rw [hp]; field_simp; ring
    rcases lt_or_gt_of_ne hρ1 with hlt | hgt
    · refine not_mid_of_scale hG (p := p) (r := ρ⁻¹) (one_lt_inv₀ hρ |>.2 hlt) (fun t => ?_) x0 h0 h1
      rw [hT (ρ⁻¹ * t)]
      congr 2
      field_simp
    · exact not_mid_of_scale hG hgt hT x0 h0 h1

/-! ### Elementary facts about distribution functions -/

section Helpers

variable {G : ℝ → ℝ}

lemma df_nonneg (hG : IsDistFun G) (x : ℝ) : 0 ≤ G x := hG.1.le_of_tendsto hG.2.2.1 x

lemma df_le_one (hG : IsDistFun G) (x : ℝ) : G x ≤ 1 := hG.1.ge_of_tendsto hG.2.2.2 x

lemma df_dense (hG : IsDistFun G) : Dense {x | ContinuousAt G x} := by
  have := (hG.1.countable_not_continuousAt).dense_compl ℝ
  simpa [Set.compl_ofPred] using this

lemma df_between (hG : IsDistFun G) {a b : ℝ} (h : a < b) :
    ∃ z, a < z ∧ z < b ∧ ContinuousAt G z := by
  obtain ⟨z, hz, h1, h2⟩ := (df_dense hG).exists_between h
  exact ⟨z, h1, h2, hz⟩

lemma df_large (hG : IsDistFun G) {v : ℝ} (hv : v < 1) : ∃ M, ∀ y, M ≤ y → v < G y :=
  eventually_atTop.1 ((tendsto_order.1 hG.2.2.2).1 v hv)

lemma df_small (hG : IsDistFun G) {v : ℝ} (hv : 0 < v) : ∃ m, ∀ y, y ≤ m → G y < v :=
  eventually_atBot.1 ((tendsto_order.1 hG.2.2.1).2 v hv)

lemma df_right (hG : IsDistFun G) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y, x ≤ y → y < x + δ → G y < G x + ε := by
  have h := (tendsto_order.1 (hG.2.1 x)).2 (G x + ε) (by linarith)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 h
  simp only [mem_Ioi] at hu
  exact ⟨u - x, by linarith, fun y h1 h2 => hsub ⟨h1, by linarith⟩⟩

lemma df_two_points (hG : IsDistFun G) (hm : ∃ x, 0 < G x ∧ G x < 1) :
    ∃ x1 x2, x1 < x2 ∧ ContinuousAt G x1 ∧ ContinuousAt G x2 ∧
      0 < G x1 ∧ G x1 < 1 ∧ 0 < G x2 ∧ G x2 < 1 := by
  obtain ⟨x0, h0, h1⟩ := hm
  obtain ⟨δ, hδ, hr⟩ := df_right hG x0 (ε := 1 - G x0) (by linarith)
  obtain ⟨x1, hx1, hx1', hc1⟩ := df_between hG (show x0 < x0 + δ / 2 by linarith)
  obtain ⟨x2, hx2, hx2', hc2⟩ := df_between hG hx1'
  have g1 := hG.1 hx1.le
  have g2 := hG.1 (hx1.trans hx2).le
  have r1 := hr x1 hx1.le (by linarith)
  have r2 := hr x2 (by linarith) (by linarith)
  exact ⟨x1, x2, hx2, hc1, hc2, by linarith, by linarith, by linarith, by linarith⟩

end Helpers

/-! ### Convergence of types (existence form) -/

section ConvTypes

variable {G G' : ℝ → ℝ} {H : ℕ → ℝ → ℝ}

lemma eventually_bounded (hH : ∀ n, Monotone (H n)) (hG : IsDistFun G)
    (h1 : ∀ x, ContinuousAt G x → Tendsto (fun n => H n x) atTop (𝓝 (G x)))
    {y : ℕ → ℝ} {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1)
    (hy : Tendsto (fun n => H n (y n)) atTop (𝓝 L)) :
    ∃ lo hi, ∀ᶠ n in atTop, y n ∈ Icc lo hi := by
  obtain ⟨M, hM⟩ := df_large hG hL1
  obtain ⟨z, hz, -, hzc⟩ := df_between hG (show M < M + 1 by linarith)
  obtain ⟨m, hm⟩ := df_small hG hL0
  obtain ⟨z', -, hz', hzc'⟩ := df_between hG (show m - 1 < m by linarith)
  have gz := hM z hz.le
  have gz' := hm z' hz'.le
  refine ⟨z', z, ?_⟩
  have a1 : ∀ᶠ n in atTop, H n (y n) < (L + G z) / 2 := (tendsto_order.1 hy).2 _ (by linarith)
  have a2 : ∀ᶠ n in atTop, (L + G z) / 2 < H n z := (tendsto_order.1 (h1 z hzc)).1 _ (by linarith)
  have a3 : ∀ᶠ n in atTop, (L + G z') / 2 < H n (y n) := (tendsto_order.1 hy).1 _ (by linarith)
  have a4 : ∀ᶠ n in atTop, H n z' < (L + G z') / 2 :=
    (tendsto_order.1 (h1 z' hzc')).2 _ (by linarith)
  filter_upwards [a1, a2, a3, a4] with n b1 b2 b3 b4
  constructor
  · by_contra hc
    have := hH n (not_le.1 hc).le; linarith
  · by_contra hc
    have := hH n (not_le.1 hc).le; linarith

lemma upper_ident (hH : ∀ n, Monotone (H n))
    (h1 : ∀ x, ContinuousAt G x → Tendsto (fun n => H n x) atTop (𝓝 (G x)))
    {c d : ℕ → ℝ} {c0 d0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hd : Tendsto d atTop (𝓝 d0))
    {x : ℝ} (h2 : Tendsto (fun n => H n (c n * x + d n)) atTop (𝓝 (G' x)))
    {z : ℝ} (hz : ContinuousAt G z) (hlt : c0 * x + d0 < z) : G' x ≤ G z := by
  have hl : Tendsto (fun n => c n * x + d n) atTop (𝓝 (c0 * x + d0)) := (hc.mul_const x).add hd
  have ev : ∀ᶠ n in atTop, c n * x + d n < z := (tendsto_order.1 hl).2 z hlt
  exact le_of_tendsto_of_tendsto h2 (h1 z hz) (ev.mono fun n hn => hH n hn.le)

lemma lower_ident (hH : ∀ n, Monotone (H n))
    (h1 : ∀ x, ContinuousAt G x → Tendsto (fun n => H n x) atTop (𝓝 (G x)))
    {c d : ℕ → ℝ} {c0 d0 : ℝ} (hc : Tendsto c atTop (𝓝 c0)) (hd : Tendsto d atTop (𝓝 d0))
    {x : ℝ} (h2 : Tendsto (fun n => H n (c n * x + d n)) atTop (𝓝 (G' x)))
    {z : ℝ} (hz : ContinuousAt G z) (hlt : z < c0 * x + d0) : G z ≤ G' x := by
  have hl : Tendsto (fun n => c n * x + d n) atTop (𝓝 (c0 * x + d0)) := (hc.mul_const x).add hd
  have ev : ∀ᶠ n in atTop, z < c n * x + d n := (tendsto_order.1 hl).1 z hlt
  exact le_of_tendsto_of_tendsto (h1 z hz) h2 (ev.mono fun n hn => hH n hn.le)

/-- **Convergence of types** (Khinchin), existence form: if `Hₙ → G` and `Hₙ(cₙ x + dₙ) → G'`
at continuity points, with `G`, `G'` non-degenerate, then `G'` is an affine image of `G`. -/
theorem conv_types (hH : ∀ n, Monotone (H n))
    (hG : IsDistFun G) (hG' : IsDistFun G') (hmG : ∃ x, 0 < G x ∧ G x < 1)
    (hmG' : ∃ x, 0 < G' x ∧ G' x < 1) {c d : ℕ → ℝ} (hc : ∀ n, 0 < c n)
    (h1 : ∀ x, ContinuousAt G x → Tendsto (fun n => H n x) atTop (𝓝 (G x)))
    (h2 : ∀ x, ContinuousAt G' x → Tendsto (fun n => H n (c n * x + d n)) atTop (𝓝 (G' x))) :
    ∃ c0 > 0, ∃ d0 : ℝ, ∀ x, G' x = G (c0 * x + d0) := by
  obtain ⟨x1, x2, hx12, hc1, hc2, p1, q1, p2, q2⟩ := df_two_points hG' hmG'
  obtain ⟨lo1, hi1, e1⟩ := eventually_bounded hH hG h1 p1 q1 (h2 x1 hc1)
  obtain ⟨lo2, hi2, e2⟩ := eventually_bounded hH hG h1 p2 q2 (h2 x2 hc2)
  have hK : IsCompact (Icc lo1 hi1 ×ˢ Icc lo2 hi2) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨⟨Y1, Y2⟩, -, φ, hφ, hlim⟩ := hK.tendsto_subseq'
    (x := fun n => (c n * x1 + d n, c n * x2 + d n))
    ((e1.and e2).mono fun n hn => ⟨hn.1, hn.2⟩).frequently
  have hY1 : Tendsto (fun n => c (φ n) * x1 + d (φ n)) atTop (𝓝 Y1) :=
    (continuous_fst.tendsto _).comp hlim
  have hY2 : Tendsto (fun n => c (φ n) * x2 + d (φ n)) atTop (𝓝 Y2) :=
    (continuous_snd.tendsto _).comp hlim
  have hx : x2 - x1 ≠ 0 := sub_ne_zero.2 hx12.ne'
  obtain ⟨c0, hc0def⟩ : ∃ c0, c0 = (Y2 - Y1) / (x2 - x1) := ⟨_, rfl⟩
  obtain ⟨d0, hd0def⟩ : ∃ d0, d0 = Y1 - c0 * x1 := ⟨_, rfl⟩
  have hcφ : Tendsto (fun n => c (φ n)) atTop (𝓝 c0) := by
    rw [hc0def]
    refine ((hY2.sub hY1).div_const (x2 - x1)).congr fun n => ?_
    field_simp; ring
  have hdφ : Tendsto (fun n => d (φ n)) atTop (𝓝 d0) := by
    rw [hd0def]
    refine (hY1.sub (hcφ.mul_const x1)).congr fun n => ?_
    ring
  have hc0 : 0 ≤ c0 := ge_of_tendsto' hcφ fun n => (hc _).le
  have k1 : ∀ x, ContinuousAt G x → Tendsto (fun n => H (φ n) x) atTop (𝓝 (G x)) :=
    fun x hx => (h1 x hx).comp hφ.tendsto_atTop
  have k2 : ∀ x, ContinuousAt G' x →
      Tendsto (fun n => H (φ n) (c (φ n) * x + d (φ n))) atTop (𝓝 (G' x)) :=
    fun x hx => (h2 x hx).comp hφ.tendsto_atTop
  have up : ∀ x, ContinuousAt G' x → ∀ z, ContinuousAt G z → c0 * x + d0 < z → G' x ≤ G z :=
    fun x hx z hz hlt => upper_ident (fun n => hH (φ n)) k1 hcφ hdφ (k2 x hx) hz hlt
  have low : ∀ x, ContinuousAt G' x → ∀ z, ContinuousAt G z → z < c0 * x + d0 → G z ≤ G' x :=
    fun x hx z hz hlt => lower_ident (fun n => hH (φ n)) k1 hcφ hdφ (k2 x hx) hz hlt
  have hc0' : 0 < c0 := by
    rcases hc0.lt_or_eq with h | h
    · exact h
    exfalso
    obtain ⟨x0, g0, g1⟩ := hmG
    have top1 : ∀ z, ContinuousAt G z → d0 < z → 1 ≤ G z := by
      intro z hz hdz
      by_contra hlt
      obtain ⟨M, hM⟩ := df_large hG' (not_le.1 hlt)
      obtain ⟨x, hx, -, hxc⟩ := df_between hG' (show M < M + 1 by linarith)
      have := up x hxc z hz (by rw [← h, zero_mul, zero_add]; exact hdz)
      have := hM x hx.le; linarith
    have bot0 : ∀ z, ContinuousAt G z → z < d0 → G z ≤ 0 := by
      intro z hz hdz
      by_contra hlt
      obtain ⟨m, hm⟩ := df_small hG' (not_le.1 hlt)
      obtain ⟨x, -, hx, hxc⟩ := df_between hG' (show m - 1 < m by linarith)
      have := low x hxc z hz (by rw [← h, zero_mul, zero_add]; exact hdz)
      have := hm x hx.le; linarith
    rcases lt_or_ge x0 d0 with hlt | hge
    · obtain ⟨z, hz1, hz2, hzc⟩ := df_between hG hlt
      have := bot0 z hzc hz2; have := hG.1 hz1.le; linarith
    · obtain ⟨δ, hδ, hr⟩ := df_right hG x0 (ε := 1 - G x0) (by linarith)
      obtain ⟨z, hz1, hz2, hzc⟩ := df_between hG (show x0 < x0 + δ by linarith)
      have := top1 z hzc (by linarith); have := hr z hz1.le hz2; linarith
  refine ⟨c0, hc0', d0, fun x => le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨δ, hδ, hr⟩ := df_right hG (c0 * x + d0) hε
    obtain ⟨z, hz1, hz2, hzc⟩ := df_between hG (show c0 * x + d0 < c0 * x + d0 + δ by linarith)
    have hpos : 0 < (z - (c0 * x + d0)) / c0 := div_pos (by linarith) hc0'
    obtain ⟨x', hx1, hx2, hxc⟩ := df_between hG'
      (show x < x + (z - (c0 * x + d0)) / c0 by linarith)
    have hlt : c0 * x' + d0 < z := by
      have e : c0 * (x + (z - (c0 * x + d0)) / c0) = c0 * x + (z - (c0 * x + d0)) := by
        field_simp
      have := mul_lt_mul_of_pos_left hx2 hc0'
      linarith
    have := up x' hxc z hzc hlt
    have := hG'.1 hx1.le
    have := hr z hz1.le hz2
    linarith
  · refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨δ, hδ, hr⟩ := df_right hG' x hε
    obtain ⟨x', hx1, hx2, hxc⟩ := df_between hG' (show x < x + δ by linarith)
    have hu : c0 * x + d0 < c0 * x' + d0 := by
      have := mul_lt_mul_of_pos_left hx1 hc0'; linarith
    obtain ⟨z, hz1, hz2, hzc⟩ := df_between hG hu
    have := low x' hxc z hzc hz2
    have := hG.1 hz1.le
    have := hr x' hx1.le hx2
    linarith

end ConvTypes

/-! ### Max-stability -/

section MaxStable

variable {G : ℝ → ℝ}

lemma df_pow (hG : IsDistFun G) {k : ℕ} (hk : 1 ≤ k) : IsDistFun (fun x => G x ^ k) := by
  refine ⟨fun x y h => pow_le_pow_left₀ (df_nonneg hG x) (hG.1 h) k, fun x => (hG.2.1 x).pow k,
    ?_, ?_⟩
  · have := hG.2.2.1.pow k; rwa [zero_pow (by omega)] at this
  · have := hG.2.2.2.pow k; rwa [one_pow] at this

lemma df_rpow (hG : IsDistFun G) {t : ℝ} (ht : 0 < t) : IsDistFun (fun x => G x ^ t) := by
  refine ⟨fun x y h => Real.rpow_le_rpow (df_nonneg hG x) (hG.1 h) ht.le,
    fun x => (hG.2.1 x).rpow_const (Or.inr ht.le), ?_, ?_⟩
  · have := hG.2.2.1.rpow_const (p := t) (Or.inr ht.le); rwa [Real.zero_rpow ht.ne'] at this
  · have := hG.2.2.2.rpow_const (p := t) (Or.inr ht.le); rwa [Real.one_rpow] at this

lemma mid_rpow (hG : IsDistFun G) (hm : ∃ x, 0 < G x ∧ G x < 1) {t : ℝ} (ht : 0 < t) :
    ∃ x, 0 < G x ^ t ∧ G x ^ t < 1 := by
  obtain ⟨x, h0, h1⟩ := hm
  exact ⟨x, Real.rpow_pos_of_pos h0 t, Real.rpow_lt_one h0.le h1 ht⟩

lemma cont_of_pow (hG : IsDistFun G) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (h : ContinuousAt (fun x => G x ^ k) x) : ContinuousAt G x := by
  have e : G = fun y => (G y ^ k) ^ ((k : ℝ)⁻¹) :=
    funext fun y => (Real.pow_rpow_inv_natCast (df_nonneg hG y) (by omega)).symm
  rw [e]
  exact h.rpow_const (Or.inr (by positivity))

/-- Step 3: a non-degenerate limit law is max-stable for integer powers. -/
theorem max_stable_nat {F : ℝ → ℝ} {a b : ℕ → ℝ} (hF : IsDistFun F) (hG : IsDistFun G)
    (hm : ∃ x, 0 < G x ∧ G x < 1) (ha : ∀ n, 0 < a n)
    (hconv : ∀ x, ContinuousAt G x →
      Tendsto (fun n : ℕ => F (a n * x + b n) ^ n) atTop (𝓝 (G x)))
    {k : ℕ} (hk : 1 ≤ k) : ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ k = G (A * x + B) := by
  have hmk : Tendsto (fun n : ℕ => n * k) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hk) tendsto_id
  have hk' : ∃ x, 0 < G x ^ k ∧ G x ^ k < 1 := by
    obtain ⟨x, h0, h1⟩ := hm
    exact ⟨x, pow_pos h0 k, pow_lt_one₀ h0.le h1 (by omega)⟩
  obtain ⟨A, hA, B, hAB⟩ := conv_types (G := G) (G' := fun x => G x ^ k)
    (H := fun n x => F (a (n * k) * x + b (n * k)) ^ (n * k))
    (c := fun n => a n / a (n * k)) (d := fun n => (b n - b (n * k)) / a (n * k))
    (fun n x y hxy => pow_le_pow_left₀ (df_nonneg hF _)
      (hF.1 (by have := ha (n * k); nlinarith)) _)
    hG (df_pow hG hk) hm hk' (fun n => div_pos (ha n) (ha _))
    (fun x hx => (hconv x hx).comp hmk)
    (fun x hx => by
      have := ((hconv x (cont_of_pow hG hk hx)).pow k)
      refine this.congr fun n => ?_
      have hn := (ha (n * k)).ne'
      show _ = F (a (n * k) * (a n / a (n * k) * x + (b n - b (n * k)) / a (n * k)) + b (n * k)) ^ (n * k)
      rw [← pow_mul]
      congr 2
      field_simp
      ring)
  exact ⟨A, hA, B, hAB⟩

/-- Roots: from `G^k = G ∘ (A·+B)` get `G^(1/k) = G ∘ ((· - B)/A)`. -/
lemma root_stable (hG : IsDistFun G) {k : ℕ} (hk : 1 ≤ k) {A B : ℝ} (hA : 0 < A)
    (h : ∀ x, G x ^ k = G (A * x + B)) (x : ℝ) : G x ^ ((k : ℝ)⁻¹) = G ((x - B) / A) := by
  have e : G x = G ((x - B) / A) ^ k := by
    rw [h]; congr 1; field_simp; ring
  rw [e, Real.pow_rpow_inv_natCast (df_nonneg hG _) (by omega)]

theorem stable_rat (hG : IsDistFun G)
    (hst : ∀ k : ℕ, 1 ≤ k → ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ k = G (A * x + B))
    {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ ((m : ℝ) / k) = G (A * x + B) := by
  obtain ⟨Ak, hAk, Bk, hk'⟩ := hst k hk
  obtain ⟨Am, hAm, Bm, hm'⟩ := hst m hm
  refine ⟨Am / Ak, div_pos hAm hAk, Bm - Am * Bk / Ak, fun x => ?_⟩
  rw [div_eq_inv_mul, Real.rpow_mul (df_nonneg hG x), Real.rpow_natCast,
    root_stable hG hk hAk hk', hm']
  congr 1
  field_simp
  ring

/-- Step 3c: max-stability for every real exponent `t > 0`. -/
theorem stable_real (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1)
    (hst : ∀ k : ℕ, 1 ≤ k → ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ k = G (A * x + B))
    {t : ℝ} (ht : 0 < t) : ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ t = G (A * x + B) := by
  have hm : ∀ j : ℕ, 1 ≤ ⌈((j : ℝ) + 1) * t⌉₊ := fun j =>
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hs : ∀ j : ℕ, ∃ A > 0, ∃ B : ℝ, ∀ x,
      G x ^ ((⌈((j : ℝ) + 1) * t⌉₊ : ℝ) / ((j + 1 : ℕ) : ℝ)) = G (A * x + B) :=
    fun j => stable_rat hG hst (hm j) (by omega)
  choose A hA B hB using hs
  set r : ℕ → ℝ := fun j => (⌈((j : ℝ) + 1) * t⌉₊ : ℝ) / ((j + 1 : ℕ) : ℝ) with hr
  have hrt : Tendsto r atTop (𝓝 t) := by
    have hu : Tendsto (fun j : ℕ => t + 1 / ((j : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun j => ?_)
      (fun j => ?_)
    · have h1 := Nat.le_ceil (((j : ℝ) + 1) * t)
      simp only [hr]
      rw [le_div_iff₀ (by positivity)]
      push_cast; linarith
    · have h1 := Nat.ceil_lt_add_one (show 0 ≤ ((j : ℝ) + 1) * t by positivity)
      simp only [hr]
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (1 / ((j : ℝ) + 1)) * ((j : ℝ) + 1) = 1 := by field_simp
      nlinarith
  obtain ⟨c0, hc0, d0, h⟩ := conv_types (G := G) (G' := fun x => G x ^ t) (H := fun _ => G)
    (c := A) (d := B) (fun _ => hG.1) hG (df_rpow hG ht) hmid (mid_rpow hG hmid ht) hA
    (fun x _ => tendsto_const_nhds)
    (fun x _ => by
      have := (tendsto_const_nhds (x := G x)).rpow hrt (Or.inr ht)
      refine this.congr fun j => ?_
      exact hB j x)
  exact ⟨c0, hc0, d0, h⟩

end MaxStable

/-! ### Cauchy's equation with a one-sided bound -/

lemma additive_linear {f : ℝ → ℝ} (hadd : ∀ x y, f (x + y) = f x + f y)
    {M : ℝ} (hb : ∀ x, 0 ≤ x → x ≤ 1 → f x ≤ M) (x : ℝ) : f x = f 1 * x := by
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ y, g y = f y - f 1 * y := ⟨_, fun _ => rfl⟩
  have gadd : ∀ x y, g (x + y) = g x + g y := by intro x y; rw [hg, hg, hg, hadd]; ring
  have g0 : g 0 = 0 := by have := gadd 0 0; rw [add_zero] at this; linarith
  have gneg : ∀ y, g (-y) = - g y := by
    intro y; have := gadd y (-y); rw [add_neg_cancel, g0] at this; linarith
  have gnat : ∀ (n : ℕ) y, g (n * y) = n * g y := by
    intro n
    induction n with
    | zero => intro y; simp [g0]
    | succ n ih => intro y; push_cast; rw [add_mul, one_mul, gadd, ih]; ring
  have g1 : g 1 = 0 := by rw [hg]; ring
  have gint : ∀ k : ℤ, g k = 0 := by
    intro k
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · have := gnat n 1; rw [mul_one, g1, mul_zero] at this; exact_mod_cast this
    · have := gnat n 1; rw [mul_one, g1, mul_zero] at this; push_cast; rw [gneg, this, neg_zero]
  have gbdd : ∀ y, g y ≤ M + |f 1| := by
    intro y
    have e : g y = g (Int.fract y) := by
      conv_lhs => rw [← Int.fract_add_floor y]
      rw [gadd, gint, add_zero]
    have h0 := Int.fract_nonneg y
    have h1 := (Int.fract_lt_one y).le
    have hm := hb _ h0 h1
    have ha : -(f 1 * Int.fract y) ≤ |f 1| := by
      have := neg_le_abs (f 1 * Int.fract y)
      rw [abs_mul, abs_of_nonneg h0] at this
      have := mul_le_of_le_one_right (abs_nonneg (f 1)) h1
      linarith
    rw [e, hg]; linarith
  have gle : ∀ y, g y ≤ 0 := by
    intro y
    by_contra h
    push_neg at h
    obtain ⟨n, hn⟩ := exists_nat_gt ((M + |f 1|) / g y)
    have := gbdd (n * y)
    rw [gnat] at this
    rw [div_lt_iff₀ h] at hn
    linarith
  have := gle x
  have h2 := gle (-x)
  rw [gneg] at h2
  have : g x = 0 := by linarith
  rw [hg] at this; linarith

/-! ### Classification of max-stable laws -/

section Classify

variable {G : ℝ → ℝ}

lemma affine_eq (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1) {A B A' B' : ℝ}
    (hA : 0 < A) (hA' : 0 < A') (h : ∀ x, G (A * x + B) = G (A' * x + B')) :
    A = A' ∧ B = B' := by
  obtain ⟨h1, h2⟩ := affine_unique hG hmid (ρ := A' / A) (σ := B' - A' / A * B)
    (div_pos hA' hA) (fun y => by
      have := h ((y - B) / A)
      rw [show A * ((y - B) / A) + B = y by field_simp; ring,
        show A' * ((y - B) / A) + B' = A' / A * y + (B' - A' / A * B) by field_simp; ring] at this
      exact this)
  have hAA : A' = A := (div_eq_one_iff_eq hA.ne').1 h1
  rw [hAA, div_self hA.ne', one_mul] at h2
  exact ⟨hAA.symm, by linarith⟩

variable {α β : ℝ → ℝ}

lemma stab_hom (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1) (hα : ∀ t, 0 < α t)
    (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    α (s * t) = α t * α s ∧ β (s * t) = α t * β s + β t := by
  refine affine_eq hG hmid (hα _) (mul_pos (hα t) (hα s)) (fun x => ?_)
  rw [← hst _ (mul_pos hs ht), Real.rpow_mul (df_nonneg hG x), hst s hs, hst t ht]
  congr 1; ring

lemma stab_bound (hG : IsDistFun G) (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t))
    {x T : ℝ} (h0 : 0 < G x) (h1 : G x < 1) :
    ∃ m M, ∀ t, 1 ≤ t → t ≤ T → m < α t * x + β t ∧ α t * x + β t < M := by
  obtain ⟨M, hM⟩ := df_large hG h1
  obtain ⟨m, hm⟩ := df_small hG (Real.rpow_pos_of_pos h0 T)
  refine ⟨m, M, fun t ht1 htT => ⟨?_, ?_⟩⟩
  · by_contra hc
    have := hm _ (not_lt.1 hc)
    rw [← hst t (by linarith)] at this
    have : G x ^ T ≤ G x ^ t := Real.rpow_le_rpow_of_exponent_ge h0 h1.le htT
    linarith
  · by_contra hc
    have := hM _ (not_lt.1 hc)
    rw [← hst t (by linarith)] at this
    have : G x ^ t ≤ G x := by simpa using Real.rpow_le_rpow_of_exponent_ge h0 h1.le ht1
    linarith

lemma power_form (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1) (hα : ∀ t, 0 < α t)
    (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) :
    ∃ θ : ℝ, ∀ t, 0 < t → α t = t ^ θ := by
  obtain ⟨x1, x2, hx12, -, -, p1, q1, p2, q2⟩ := df_two_points hG hmid
  obtain ⟨m1, M1, b1⟩ := stab_bound hG hst (T := Real.exp 1) p1 q1
  obtain ⟨m2, M2, b2⟩ := stab_bound hG hst (T := Real.exp 1) p2 q2
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, ∀ u, f u = Real.log (α (Real.exp u)) := ⟨_, fun _ => rfl⟩
  have fadd : ∀ u v, f (u + v) = f u + f v := by
    intro u v
    rw [hf, hf, hf, Real.exp_add, (stab_hom hG hmid hα hst (Real.exp_pos u) (Real.exp_pos v)).1,
      Real.log_mul (hα _).ne' (hα _).ne']
    ring
  have fb : ∀ u, 0 ≤ u → u ≤ 1 → f u ≤ Real.log ((M2 - m1) / (x2 - x1)) := by
    intro u hu0 hu1
    have ht1 : 1 ≤ Real.exp u := Real.one_le_exp hu0
    have htT : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.2 hu1
    have e1 := (b1 _ ht1 htT).1
    have e2 := (b2 _ ht1 htT).2
    have hpos := hα (Real.exp u)
    rw [hf]
    apply Real.log_le_log hpos
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  refine ⟨f 1, fun t ht => ?_⟩
  have := additive_linear fadd fb (Real.log t)
  rw [hf, Real.exp_log ht] at this
  rw [Real.rpow_def_of_pos ht, mul_comm, ← this, Real.exp_log (hα t)]

lemma gumbel_case (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1) (hα : ∀ t, 0 < α t)
    (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) (h1 : ∀ t, 0 < t → α t = 1) :
    ∃ c > 0, ∃ d : ℝ, ∀ x, G x = gumbel (c * x + d) := by
  obtain ⟨x0, g0, g1⟩ := hmid
  obtain ⟨m, M, bd⟩ := stab_bound hG hst (T := Real.exp 1) g0 g1
  obtain ⟨h, hh⟩ : ∃ h : ℝ → ℝ, ∀ u, h u = β (Real.exp u) := ⟨_, fun _ => rfl⟩
  have hadd : ∀ u v, h (u + v) = h u + h v := by
    intro u v
    rw [hh, hh, hh, Real.exp_add,
      (stab_hom hG ⟨x0, g0, g1⟩ hα hst (Real.exp_pos u) (Real.exp_pos v)).2,
      h1 _ (Real.exp_pos v), one_mul]
  have hb : ∀ u, 0 ≤ u → u ≤ 1 → h u ≤ M - x0 := by
    intro u hu0 hu1
    have := (bd _ (Real.one_le_exp hu0) (Real.exp_le_exp.2 hu1)).2
    rw [h1 _ (Real.exp_pos u), one_mul] at this
    rw [hh]; linarith
  have hlin := additive_linear hadd hb
  have key : ∀ t, 0 < t → ∀ x, G x ^ t = G (x + h 1 * Real.log t) := by
    intro t ht x
    rw [hst t ht, h1 t ht, one_mul]
    have := hlin (Real.log t)
    rw [hh, Real.exp_log ht] at this
    rw [this, mul_comm]
  have hbneg : h 1 < 0 := by
    by_contra hc
    push_neg at hc
    have e := key (Real.exp 1) (Real.exp_pos 1) x0
    rw [Real.log_exp, mul_one] at e
    have hlt : G x0 ^ Real.exp 1 < G x0 ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt g0 g1 (by linarith [Real.add_one_lt_exp one_ne_zero])
    rw [Real.rpow_one] at hlt
    have := hG.1 (show x0 ≤ x0 + h 1 by linarith)
    linarith
  have hL : Real.log (G x0) < 0 := Real.log_neg g0 g1
  have hb0 : h 1 ≠ 0 := hbneg.ne
  refine ⟨-1 / h 1, div_pos_of_neg_of_neg (by norm_num) hbneg,
    x0 / h 1 - Real.log (-Real.log (G x0)), fun y => ?_⟩
  have e := key (Real.exp ((y - x0) / h 1)) (Real.exp_pos _) x0
  rw [Real.log_exp, show x0 + h 1 * ((y - x0) / h 1) = y by field_simp; ring] at e
  rw [← e, Real.rpow_def_of_pos g0, gumbel]
  congr 1
  rw [show -(-1 / h 1 * y + (x0 / h 1 - Real.log (-Real.log (G x0))))
      = Real.log (-Real.log (G x0)) + (y - x0) / h 1 by field_simp; ring,
    Real.exp_add, Real.exp_log (by linarith)]
  ring

lemma pow_aux {w z θ : ℝ} (hw : 0 < w) (hz : 0 ≤ z) (hθ : θ ≠ 0) :
    (w ^ θ * z) ^ θ⁻¹ = w * z ^ θ⁻¹ := by
  rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) hz, Real.rpow_rpow_inv hw.le hθ]

lemma fixed_case (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1) (hα : ∀ t, 0 < α t)
    (hst : ∀ t, 0 < t → ∀ x, G x ^ t = G (α t * x + β t)) {θ : ℝ} (hθ : θ ≠ 0)
    (hpow : ∀ t, 0 < t → α t = t ^ θ) :
    ∃ c > 0, ∃ d : ℝ, (∃ a > 0, ∀ x, G x = frechet a (c * x + d)) ∨
      (∃ a > 0, ∀ x, G x = weibull a (c * x + d)) := by
  have he := Real.exp_pos 1
  have hαe : α (Real.exp 1) ≠ 1 := by
    rw [hpow _ he, Real.exp_one_rpow]
    intro h; exact hθ (Real.exp_eq_one_iff _ |>.1 h)
  have hden : 1 - α (Real.exp 1) ≠ 0 := sub_ne_zero.2 (Ne.symm hαe)
  obtain ⟨p, hp⟩ : ∃ p, p = β (Real.exp 1) / (1 - α (Real.exp 1)) := ⟨_, rfl⟩
  have hβ : ∀ t, 0 < t → β t = p * (1 - α t) := by
    intro t ht
    have h1 := (stab_hom hG hmid hα hst he ht).2
    have h2 := (stab_hom hG hmid hα hst ht he).2
    rw [mul_comm] at h2
    rw [h1] at h2
    rw [hp]
    field_simp
    linarith
  have key : ∀ t, 0 < t → ∀ x, G x ^ t = G (p + t ^ θ * (x - p)) := by
    intro t ht x
    rw [hst t ht, hβ t ht, hpow t ht]
    congr 1; ring
  have Gp : G p = 0 ∨ G p = 1 := by
    have := key 2 two_pos p
    rw [sub_self, mul_zero, add_zero, Real.rpow_two] at this
    have : G p * (G p - 1) = 0 := by nlinarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  obtain ⟨x0, g0, g1⟩ := hmid
  have hL : Real.log (G x0) < 0 := Real.log_neg g0 g1
  have hw : 0 < -Real.log (G x0) := by linarith
  have hsq : G x0 ^ (2 : ℝ) < G x0 := by rw [Real.rpow_two]; nlinarith
  rcases lt_trichotomy x0 p with hx | hx | hx
  · -- Weibull side
    have hθp : 0 < θ := by
      rcases lt_or_gt_of_ne hθ with hneg | hpos
      · exfalso
        have h2 : (2 : ℝ) ^ θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
        have h2' : 0 < (2 : ℝ) ^ θ := Real.rpow_pos_of_pos two_pos _
        have := key 2 two_pos x0
        have hmono := hG.1 (show x0 ≤ p + 2 ^ θ * (x0 - p) by nlinarith)
        linarith
      · exact hpos
    have Gp1 : G p = 1 := by
      rcases Gp with h | h
      · have := hG.1 hx.le; linarith
      · exact h
    have hc : 0 < (-Real.log (G x0)) ^ θ / (p - x0) :=
      div_pos (Real.rpow_pos_of_pos hw _) (by linarith)
    refine ⟨_, hc, -p * ((-Real.log (G x0)) ^ θ / (p - x0)), Or.inr ⟨θ⁻¹, inv_pos.2 hθp,
      fun y => ?_⟩⟩
    have hcy : (-Real.log (G x0)) ^ θ / (p - x0) * y + -p * ((-Real.log (G x0)) ^ θ / (p - x0))
        = -((-Real.log (G x0)) ^ θ * ((p - y) / (p - x0))) := by field_simp; ring
    rw [hcy]
    by_cases hy : y < p
    · have hz : 0 < (p - y) / (p - x0) := div_pos (by linarith) (by linarith)
      have hneg : -((-Real.log (G x0)) ^ θ * ((p - y) / (p - x0))) < 0 := by
        have := mul_pos (Real.rpow_pos_of_pos hw θ) hz; linarith
      rw [weibull, if_pos hneg, neg_neg, pow_aux hw hz.le hθ]
      have e := key (((p - y) / (p - x0)) ^ θ⁻¹) (Real.rpow_pos_of_pos hz _) x0
      rw [Real.rpow_inv_rpow hz.le hθ,
        show p + (p - y) / (p - x0) * (x0 - p) = y by field_simp; ring] at e
      rw [← e, Real.rpow_def_of_pos g0]
      congr 1; ring
    · have hnn : ¬ -((-Real.log (G x0)) ^ θ * ((p - y) / (p - x0))) < 0 := by
        have : (p - y) / (p - x0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hw θ).le this
        linarith
      rw [weibull, if_neg hnn]
      exact le_antisymm (df_le_one hG y) (Gp1 ▸ hG.1 (not_lt.1 hy))
  · exfalso
    subst hx
    rcases Gp with h | h <;> linarith
  · -- Fréchet side
    have hθn : θ < 0 := by
      rcases lt_or_gt_of_ne hθ with hneg | hpos
      · exact hneg
      · exfalso
        have h2 : 1 < (2 : ℝ) ^ θ := Real.one_lt_rpow one_lt_two hpos
        have := key 2 two_pos x0
        have hmono := hG.1 (show x0 ≤ p + 2 ^ θ * (x0 - p) by nlinarith)
        linarith
    have Gp0 : G p = 0 := by
      rcases Gp with h | h
      · exact h
      · have := hG.1 hx.le; linarith
    have hc : 0 < (-Real.log (G x0)) ^ θ / (x0 - p) :=
      div_pos (Real.rpow_pos_of_pos hw _) (by linarith)
    refine ⟨_, hc, -p * ((-Real.log (G x0)) ^ θ / (x0 - p)), Or.inl ⟨-θ⁻¹, by
      simpa using hθn, fun y => ?_⟩⟩
    have hcy : (-Real.log (G x0)) ^ θ / (x0 - p) * y + -p * ((-Real.log (G x0)) ^ θ / (x0 - p))
        = (-Real.log (G x0)) ^ θ * ((y - p) / (x0 - p)) := by field_simp; ring
    rw [hcy]
    by_cases hy : p < y
    · have hz : 0 < (y - p) / (x0 - p) := div_pos (by linarith) (by linarith)
      have hpos : 0 < (-Real.log (G x0)) ^ θ * ((y - p) / (x0 - p)) :=
        mul_pos (Real.rpow_pos_of_pos hw θ) hz
      rw [frechet, if_pos hpos, neg_neg, pow_aux hw hz.le hθ]
      have e := key (((y - p) / (x0 - p)) ^ θ⁻¹) (Real.rpow_pos_of_pos hz _) x0
      rw [Real.rpow_inv_rpow hz.le hθ,
        show p + (y - p) / (x0 - p) * (x0 - p) = y by field_simp; ring] at e
      rw [← e, Real.rpow_def_of_pos g0]
      congr 1; ring
    · have hnn : ¬ 0 < (-Real.log (G x0)) ^ θ * ((y - p) / (x0 - p)) := by
        have : (y - p) / (x0 - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hw θ).le this
        linarith
      rw [frechet, if_neg hnn]
      exact le_antisymm (Gp0 ▸ hG.1 (not_lt.1 hy)) (df_nonneg hG y)

theorem classify (hG : IsDistFun G) (hmid : ∃ x, 0 < G x ∧ G x < 1)
    (hst : ∀ t : ℝ, 0 < t → ∃ A > 0, ∃ B : ℝ, ∀ x, G x ^ t = G (A * x + B)) :
    ∃ c > 0, ∃ d : ℝ,
      (∀ x, G x = gumbel (c * x + d)) ∨
      (∃ a > 0, ∀ x, G x = frechet a (c * x + d)) ∨
      (∃ a > 0, ∀ x, G x = weibull a (c * x + d)) := by
  have hst' : ∀ t : ℝ, ∃ A > 0, ∃ B : ℝ, 0 < t → ∀ x, G x ^ t = G (A * x + B) := by
    intro t
    by_cases ht : 0 < t
    · obtain ⟨A, hA, B, h⟩ := hst t ht; exact ⟨A, hA, B, fun _ => h⟩
    · exact ⟨1, one_pos, 0, fun h => absurd h ht⟩
  choose α hα β hβ using hst'
  obtain ⟨θ, hθ⟩ := power_form hG hmid hα hβ
  by_cases h0 : θ = 0
  · obtain ⟨c, hc, d, h⟩ := gumbel_case hG hmid hα hβ
      (fun t ht => by rw [hθ t ht, h0, Real.rpow_zero])
    exact ⟨c, hc, d, Or.inl h⟩
  · obtain ⟨c, hc, d, h⟩ := fixed_case hG hmid hα hβ h0 hθ
    exact ⟨c, hc, d, Or.inr h⟩

end Classify

/-- The theorem in the elementary form `B.Statement`. -/
theorem statementB : B.Statement := by
  intro F G a b hF hG hmid ha hconv
  exact classify hG hmid fun t ht =>
    stable_real hG hmid (fun k hk => max_stable_nat hF hG hmid ha hconv hk) ht

end TuriMath.FisherTippettGnedenko.Proof

namespace TuriMath.FisherTippettGnedenko

/-- **Fisher–Tippett–Gnedenko theorem.** -/
theorem main : A.Statement := equiv.mpr Proof.statementB

end TuriMath.FisherTippettGnedenko
