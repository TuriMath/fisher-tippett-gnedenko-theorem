import Mathlib

/-!
# Fisher–Tippett–Gnedenko theorem — statement B (Gauss)

Elementary phrasing: distribution functions are plain functions `ℝ → ℝ` with the four
defining properties (no measures), and the conclusion lists the three named families
(Gumbel, Fréchet, Weibull) separately, each up to an affine change `x ↦ c * x + d`, `c > 0`.

## Mapping from the source quote (Wikipedia, *Statement*; de Haan–Ferreira Thm 1.1.3)

* "X₁, …, Xₙ i.i.d. … each of whose cumulative distribution function is F"
  ↦ `F : ℝ → ℝ` with `IsDistFun F`; the law of the maximum of `n` copies is `F ^ n`, so we use
  the quote's second ("equivalent") hypothesis form.
* "two sequences of real numbers aₙ > 0 and bₙ ∈ ℝ" ↦ `a b : ℕ → ℝ`, `∀ n, 0 < a n`.
* "lim (F(aₙ x + bₙ))ⁿ = G(x)" ↦ `Tendsto (fun n => F (a n * x + b n) ^ n) atTop (𝓝 (G x))`,
  required only at continuity points `ContinuousAt G x` (convergence in distribution, (1.1.1)).
* "a … distribution function G" ↦ `IsDistFun G` (non-decreasing, right-continuous, limit 0 at
  −∞, limit 1 at +∞).
* "non-degenerate" ↦ `∃ x, 0 < G x ∧ G x < 1`. For a distribution function this is the same as
  "not the distribution function of a point mass": a distribution function with values only in
  {0, 1} is the indicator of `[c, ∞)`, i.e. a point mass at `c`.
* "G is the cdf of a distribution belonging to either the Gumbel, the Fréchet, or the Weibull
  family", "up to a linear change of coordinates" ↦ `∃ c > 0, ∃ d, (∀ x, G x = gumbel (c*x+d)) ∨
  (∃ α > 0, ∀ x, G x = frechet α (c*x+d)) ∨ (∃ α > 0, ∀ x, G x = weibull α (c*x+d))`.
* "G_γ(x) = exp(−(1+γx)^(−1/γ)), γ ≠ 0; G₀(x) = exp(−exp(−x))": the same family. γ = 0 is
  `gumbel`. For γ > 0, `G_γ(y) = frechet (1/γ) (1 + γ y)`; for γ < 0,
  `G_γ(y) = weibull (−1/γ) (−1 − γ y)`; both inner maps are affine with positive slope, so
  they are absorbed into `c, d`. Conversely `frechet α` and `weibull α` are affine
  reparametrisations of `G_{1/α}` and `G_{−1/α}`.
-/

namespace TuriMath.FisherTippettGnedenko.B

open Filter Topology

/-- `F` is a (cumulative) distribution function on `ℝ`: non-decreasing, right-continuous,
tends to `0` at `−∞` and to `1` at `+∞`. -/
def IsDistFun (F : ℝ → ℝ) : Prop :=
  Monotone F ∧ (∀ x, ContinuousWithinAt F (Set.Ici x) x) ∧
    Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 1)

/-- Standard Gumbel distribution function `Λ(y) = exp(−e^{−y})`. -/
noncomputable def gumbel (y : ℝ) : ℝ := Real.exp (-Real.exp (-y))

/-- Standard Fréchet distribution function with shape `α > 0`:
`Φ_α(y) = 0` for `y ≤ 0`, `exp(−y^{−α})` for `y > 0`. -/
noncomputable def frechet (α y : ℝ) : ℝ :=
  if 0 < y then Real.exp (-(y ^ (-α))) else 0

/-- Standard (reversed) Weibull distribution function with shape `α > 0`:
`Ψ_α(y) = exp(−(−y)^α)` for `y < 0`, `1` for `y ≥ 0`. -/
noncomputable def weibull (α y : ℝ) : ℝ :=
  if y < 0 then Real.exp (-((-y) ^ α)) else 1

/-- **Fisher–Tippett–Gnedenko.** If `F(aₙ x + bₙ)ⁿ → G(x)` at every continuity point of a
non-degenerate distribution function `G`, then `G` is Gumbel, Fréchet or Weibull up to an
affine change of variable with positive slope. -/
def Statement : Prop :=
  ∀ (F G : ℝ → ℝ) (a b : ℕ → ℝ),
    IsDistFun F → IsDistFun G → (∃ x, 0 < G x ∧ G x < 1) → (∀ n, 0 < a n) →
    (∀ x, ContinuousAt G x → Tendsto (fun n : ℕ => F (a n * x + b n) ^ n) atTop (𝓝 (G x))) →
    ∃ c > 0, ∃ d : ℝ,
      (∀ x, G x = gumbel (c * x + d)) ∨
      (∃ α > 0, ∀ x, G x = frechet α (c * x + d)) ∨
      (∃ α > 0, ∀ x, G x = weibull α (c * x + d))

/-! ## Sanity section: the hypotheses can all hold at once -/

lemma gumbel_isDistFun : IsDistFun gumbel := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y h
    unfold gumbel
    gcongr
  · intro x
    have : Continuous gumbel := by unfold gumbel; fun_prop
    exact this.continuousAt.continuousWithinAt
  · unfold gumbel
    exact Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))
  · unfold gumbel
    have h : Tendsto (fun y : ℝ => -Real.exp (-y)) atTop (𝓝 0) := by
      simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
    have := (Real.continuous_exp.tendsto 0).comp h
    rwa [Real.exp_zero] at this

/-- Max-stability of Gumbel: `Λ(x + log n)ⁿ = Λ(x)` for `n ≥ 1`. -/
lemma gumbel_pow (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    gumbel (1 * x + Real.log n) ^ n = gumbel x := by
  unfold gumbel
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_nat_mul, one_mul, neg_add, Real.exp_add, Real.exp_neg (Real.log n),
    Real.exp_log hn']
  congr 1
  field_simp

/-- All hypotheses of `Statement` hold together: `F = G = Λ`, `aₙ = 1`, `bₙ = log n`. -/
example : ∃ (F G : ℝ → ℝ) (a b : ℕ → ℝ),
    IsDistFun F ∧ IsDistFun G ∧ (∃ x, 0 < G x ∧ G x < 1) ∧ (∀ n, 0 < a n) ∧
    (∀ x, ContinuousAt G x → Tendsto (fun n : ℕ => F (a n * x + b n) ^ n) atTop (𝓝 (G x))) := by
  refine ⟨gumbel, gumbel, fun _ => 1, fun n => Real.log n, gumbel_isDistFun, gumbel_isDistFun,
    ⟨0, ?_, ?_⟩, fun _ => one_pos, ?_⟩
  · unfold gumbel; positivity
  · unfold gumbel; simp
  · intro x _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (gumbel_pow n hn x).symm

/-- …and the conclusion holds there with `c = 1`, `d = 0`, Gumbel. -/
example : ∃ c > (0 : ℝ), ∃ d : ℝ, ∀ x, gumbel x = gumbel (c * x + d) :=
  ⟨1, one_pos, 0, fun x => by simp⟩

/-! ## Concrete checks -/

/-- Λ(0) = e⁻¹. -/
example : gumbel 0 = Real.exp (-1) := by simp [gumbel]

/-- Φ₁(1) = e⁻¹, and Φ_α vanishes on `(−∞, 0]`, e.g. Φ₂(−3) = 0. -/
example : frechet 1 1 = Real.exp (-1) := by simp [frechet]
example : frechet 2 (-3) = 0 := by norm_num [frechet]

/-- Ψ₁(−1) = e⁻¹, and Ψ_α is 1 on `[0, ∞)`, e.g. Ψ₂(5) = 1. -/
example : weibull 1 (-1) = Real.exp (-1) := by simp [weibull]
example : weibull 2 5 = 1 := by norm_num [weibull]

/-- The γ-form agrees with Fréchet: for γ = 1, `G₁(y) = exp(−(1+y)^{−1}) = Φ₁(1 + y)`;
at y = 1 both are exp(−1/2). -/
example : frechet 1 (1 + 1) = Real.exp (-(1 + 1 * 1 : ℝ) ^ (-1 / 1 : ℝ)) := by
  simp [frechet]

/-- Degenerate example excluded: the point mass at 0 never takes a value strictly in (0,1). -/
example : ¬ ∃ x : ℝ, 0 < (if 0 ≤ x then (1 : ℝ) else 0) ∧ (if 0 ≤ x then (1 : ℝ) else 0) < 1 := by
  rintro ⟨x, h1, h2⟩
  split_ifs at h1 h2 <;> linarith

end TuriMath.FisherTippettGnedenko.B
