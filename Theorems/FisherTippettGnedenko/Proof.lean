import Theorems.FisherTippettGnedenko.A
import Theorems.FisherTippettGnedenko.B
import Theorems.FisherTippettGnedenko.Equiv

/-!
# Fisher–Tippett–Gnedenko: proof (Euler) -- WORK IN PROGRESS

Plan (work on the elementary form `B.Statement`, then transfer through `equiv`):
1. `affine_unique`: a non-degenerate distribution function has a unique affine self-representation.
2. Convergence of types (Khinchin).
3. Max-stability: `G ^ k (x) = G (A k * x + B k)` from step 2.
4. Classification of max-stable laws as Gumbel/Fréchet/Weibull.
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

end TuriMath.FisherTippettGnedenko.Proof
