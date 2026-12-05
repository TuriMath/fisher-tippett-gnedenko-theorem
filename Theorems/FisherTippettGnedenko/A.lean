import Mathlib

/-!
# Fisher–Tippett–Gnedenko theorem: statement A (Noether)

Source: Wikipedia, "Fisher–Tippett–Gnedenko theorem" (section *Statement*), read as in
de Haan & Ferreira, *Extreme Value Theory*, Thm 1.1.3 with (1.1.1) (see issue #1).
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace TuriMath.FisherTippettGnedenko.A

/-- The standard extreme-value distribution function `G_γ` (von Mises / Jenkinson form).

* `γ = 0`: `G₀(y) = exp (-exp (-y))` (Gumbel).
* `γ ≠ 0`: `G_γ(y) = exp (-(1 + γ y) ^ (-1/γ))` where `1 + γ y > 0`; outside that region it takes
  its limiting value: `0` if `γ > 0` (Fréchet, `y ≤ -1/γ`) and `1` if `γ < 0` (Weibull, `y ≥ -1/γ`). -/
noncomputable def evd (γ y : ℝ) : ℝ :=
  if γ = 0 then Real.exp (-Real.exp (-y))
  else if 0 < 1 + γ * y then Real.exp (-(1 + γ * y) ^ (-1 / γ))
  else if 0 < γ then 0 else 1

/-- **Fisher–Tippett–Gnedenko theorem** (extremal types theorem).

Mapping from the source quote to the Lean:
* "independent and identically-distributed random variables, each of whose cumulative distribution
  function is F": `μ`, a probability measure on `ℝ` (the common law); `F = cdf μ`. We use the
  quote's second, equivalent hypothesis form `(F(aₙ x + bₙ))ⁿ → G(x)`, which only depends on `F`.
* "two sequences of real numbers aₙ > 0 and bₙ ∈ ℝ": `a b : ℕ → ℝ`, `∀ n, 0 < a n`.
* "a … distribution function G": `G = cdf ν` for a probability measure `ν` on `ℝ` (every
  distribution function arises this way, `cdf_measure_stieltjesFunction`).
* "non-degenerate": `∀ c, ν ≠ Measure.dirac c` (G is not the distribution function of a point mass).
* "lim_{n→∞} (F(aₙ x + bₙ))ⁿ = G(x)": the limit holds at every continuity point `x` of `G`
  (convergence in distribution, de Haan–Ferreira (1.1.1)); `n` ranges over all of `ℕ`, the term
  `n = 0` does not affect the limit.
* "up to a linear change of coordinates G(x) will assume … the form G_γ": there exist `α > 0`, `β`,
  `γ` with `G x = evd γ (α * x + β)` for every real `x`.
* "G_γ(x) = exp(-(1+γx)^(-1/γ)) for γ ≠ 0 … G₀(x) = exp(-exp(-x)) for γ = 0": `evd` above
  (γ > 0, = 0, < 0: Fréchet, Gumbel, Weibull families).
-/
def Statement : Prop :=
  ∀ (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (a b : ℕ → ℝ),
    (∀ n, 0 < a n) →
    (∀ c : ℝ, ν ≠ Measure.dirac c) →
    (∀ x : ℝ, ContinuousAt (cdf ν) x →
      Tendsto (fun n : ℕ => (cdf μ (a n * x + b n)) ^ n) atTop (𝓝 (cdf ν x))) →
    ∃ α : ℝ, 0 < α ∧ ∃ β γ : ℝ, ∀ x : ℝ, cdf ν x = evd γ (α * x + β)

/-! ## Sanity section

The hypotheses can all hold at once: take `μ = ν =` the standard Gumbel law,
`aₙ = 1`, `bₙ = log n`. Then `F(x + log n)ⁿ = exp (-n e^{-x} / n) = F(x)` for `n ≥ 1`. -/

section Sanity

/-- The Gumbel distribution function `x ↦ exp (-exp (-x))` as a Stieltjes function. -/
noncomputable def gumbelCdf : StieltjesFunction ℝ where
  toFun x := Real.exp (-Real.exp (-x))
  mono' := fun x y hxy => by
    simp only [Real.exp_le_exp, neg_le_neg_iff]
    exact hxy
  right_continuous' := fun x => by
    apply Continuous.continuousWithinAt
    fun_prop

lemma gumbelCdf_apply (x : ℝ) : gumbelCdf x = Real.exp (-Real.exp (-x)) := rfl

lemma gumbelCdf_atBot : Tendsto gumbelCdf atBot (𝓝 0) := by
  have : Tendsto (fun x : ℝ => -Real.exp (-x)) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop)
  exact Real.tendsto_exp_atBot.comp this

lemma gumbelCdf_atTop : Tendsto gumbelCdf atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 (-0)) :=
    (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have := (Real.continuous_exp.tendsto _).comp h
  simp only [neg_zero, Real.exp_zero] at this
  exact this

instance : IsProbabilityMeasure gumbelCdf.measure :=
  gumbelCdf.isProbabilityMeasure gumbelCdf_atBot gumbelCdf_atTop

lemma cdf_gumbel : cdf gumbelCdf.measure = gumbelCdf :=
  cdf_measure_stieltjesFunction _ gumbelCdf_atBot gumbelCdf_atTop

/-- All hypotheses of `Statement` hold simultaneously for the Gumbel law. -/
example :
    ∃ (μ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν) (a b : ℕ → ℝ),
      (∀ n, 0 < a n) ∧
      (∀ c : ℝ, ν ≠ Measure.dirac c) ∧
      (∀ x : ℝ, ContinuousAt (cdf ν) x →
        Tendsto (fun n : ℕ => (cdf μ (a n * x + b n)) ^ n) atTop (𝓝 (cdf ν x))) := by
  refine ⟨gumbelCdf.measure, gumbelCdf.measure, inferInstance, inferInstance,
    fun _ => 1, fun n => Real.log n, fun _ => one_pos, ?_, ?_⟩
  · intro c hc
    have h1 : cdf gumbelCdf.measure c = 1 := by
      rw [cdf_eq_real, hc]; simp
    rw [cdf_gumbel, gumbelCdf_apply] at h1
    have : Real.exp (-Real.exp (-c)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.mpr (Real.exp_pos _))
    linarith
  · intro x _
    rw [cdf_gumbel]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [gumbelCdf_apply, gumbelCdf_apply, one_mul, ← Real.exp_nat_mul]
    congr 1
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log n), Real.exp_log hn']
    field_simp

end Sanity

end TuriMath.FisherTippettGnedenko.A
