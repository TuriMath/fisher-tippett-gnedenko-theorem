import Theorems.FisherTippettGnedenko.A
import Theorems.FisherTippettGnedenko.B

/-!
# Fisher–Tippett–Gnedenko: statements A and B are equivalent (Euler)

Both directions take the other statement as a hypothesis and translate hypotheses and conclusion:
measures ↔ distribution functions (via `cdf` / `StieltjesFunction.measure`), "not a Dirac mass" ↔
"some value strictly in (0,1)", and `evd γ` ↔ Gumbel/Fréchet/Weibull up to affine maps.
No instance of the theorem itself is proved here.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TuriMath.FisherTippettGnedenko

/-! ### The extreme-value family versus the three named laws -/

lemma evd_zero (y : ℝ) : A.evd 0 y = B.gumbel y := by
  simp [A.evd, B.gumbel]

lemma evd_pos {γ : ℝ} (hγ : 0 < γ) (y : ℝ) : A.evd γ y = B.frechet (1 / γ) (1 + γ * y) := by
  have h0 : γ ≠ 0 := hγ.ne'
  unfold A.evd B.frechet
  simp only [h0, if_false, hγ, if_true]
  have : -(1 / γ) = -1 / γ := by ring
  rw [this]

lemma evd_neg {γ : ℝ} (hγ : γ < 0) (y : ℝ) :
    A.evd γ y = B.weibull (-1 / γ) (-(1 + γ * y)) := by
  have h0 : γ ≠ 0 := hγ.ne
  have hn : ¬ 0 < γ := not_lt.2 hγ.le
  unfold A.evd B.weibull
  by_cases h : 0 < 1 + γ * y
  · have h' : -(1 + γ * y) < 0 := by linarith
    simp only [h0, if_false, h, if_true, h']
    rw [neg_neg]
  · have h' : ¬ -(1 + γ * y) < 0 := by intro hh; apply h; linarith
    simp only [h0, if_false, h, hn, h', if_false]

/-! ### Distribution functions versus probability measures -/

/-- The Stieltjes function of a `B.IsDistFun`. -/
noncomputable def toStieltjes (F : ℝ → ℝ) (h : B.IsDistFun F) : StieltjesFunction ℝ where
  toFun := F
  mono' := h.1
  right_continuous' := h.2.1

lemma cdf_toStieltjes (F : ℝ → ℝ) (h : B.IsDistFun F) :
    cdf (toStieltjes F h).measure = toStieltjes F h :=
  cdf_measure_stieltjesFunction _ h.2.2.1 h.2.2.2

lemma isDistFun_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] : B.IsDistFun (cdf ν) :=
  ⟨(cdf ν).mono, (cdf ν).right_continuous, tendsto_cdf_atBot ν, tendsto_cdf_atTop ν⟩

/-- A distribution function taking a value strictly between 0 and 1 is not that of a point mass
(here as a statement about `cdf`). -/
lemma not_dirac_of_mid (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∃ x, 0 < cdf ν x ∧ cdf ν x < 1) (c : ℝ) : ν ≠ Measure.dirac c := by
  rintro rfl
  obtain ⟨x, h0, h1⟩ := h
  rw [cdf_eq_real, measureReal_def, Measure.dirac_apply' _ measurableSet_Iic] at h0 h1
  by_cases hc : c ∈ Iic x
  · simp [hc] at h1
  · simp [hc] at h0

/-- Conversely: if `ν` is not a point mass, `cdf ν` takes a value strictly between 0 and 1. -/
lemma exists_mid (ν : Measure ℝ) [IsProbabilityMeasure ν] (h : ∀ c : ℝ, ν ≠ Measure.dirac c) :
    ∃ x, 0 < cdf ν x ∧ cdf ν x < 1 := by
  by_contra hcon
  push_neg at hcon
  have h01 : ∀ x, cdf ν x = 0 ∨ cdf ν x = 1 := fun x => by
    rcases (cdf_nonneg ν x).eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm (cdf_le_one ν x) (hcon x h0))
  set S : Set ℝ := {x | cdf ν x = 1} with hS
  have hne : S.Nonempty := by
    have := (tendsto_order.1 (tendsto_cdf_atTop ν)).1 (1/2) (by norm_num)
    obtain ⟨x, hx⟩ := this.exists
    refine ⟨x, ?_⟩
    rcases h01 x with h0 | h0
    · rw [h0] at hx; norm_num at hx
    · exact h0
  have hbdd : BddBelow S := by
    have := (tendsto_order.1 (tendsto_cdf_atBot ν)).2 (1/2) (by norm_num)
    obtain ⟨N, hN⟩ := eventually_atBot.1 this
    refine ⟨N, fun x hx => ?_⟩
    by_contra hlt
    have := hN x (not_le.1 hlt).le
    rw [show cdf ν x = 1 from hx] at this
    norm_num at this
  set c := sInf S with hc
  have hge : ∀ x, cdf ν x = 1 → c ≤ x := fun x hx => csInf_le hbdd hx
  have hgt : ∀ x, c < x → cdf ν x = 1 := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx
    exact le_antisymm (cdf_le_one ν x) (by
      have := (cdf ν).mono hsx.le
      rw [show cdf ν s = 1 from hs] at this
      exact this)
  have hcc : cdf ν c = 1 := by
    rcases h01 c with h0 | h0
    · exfalso
      have := (tendsto_order.1 ((cdf ν).right_continuous c)).2 (1/2) (by rw [h0]; norm_num)
      obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1 this
      have hm : (c + u) / 2 ∈ Ico c u := ⟨by simp at hu; linarith, by simp at hu; linarith⟩
      have h1 : cdf ν ((c + u) / 2) < 1 / 2 := hsub hm
      rw [hgt _ (by simp at hu; linarith)] at h1
      norm_num at h1
    · exact h0
  have key : ∀ x, cdf ν x = if c ≤ x then 1 else 0 := by
    intro x
    split_ifs with hx
    · rcases hx.eq_or_lt with rfl | hx
      · exact hcc
      · exact hgt x hx
    · rcases h01 x with h0 | h0
      · exact h0
      · exact absurd (hge x h0) hx
  refine h c (Measure.ext_of_Iic _ _ fun x => ?_)
  rw [← ofReal_cdf, key, Measure.dirac_apply' _ measurableSet_Iic]
  by_cases hx : c ≤ x <;> simp [hx]

/-! ### The equivalence -/

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A ⇒ B
    intro hA F G a b hF hG hmid ha hconv
    haveI : IsProbabilityMeasure (toStieltjes F hF).measure :=
      (toStieltjes F hF).isProbabilityMeasure hF.2.2.1 hF.2.2.2
    haveI : IsProbabilityMeasure (toStieltjes G hG).measure :=
      (toStieltjes G hG).isProbabilityMeasure hG.2.2.1 hG.2.2.2
    have eF := cdf_toStieltjes F hF
    have eG := cdf_toStieltjes G hG
    have hFf : ∀ x, cdf (toStieltjes F hF).measure x = F x := fun x => by rw [eF]; rfl
    have hGf : ∀ x, cdf (toStieltjes G hG).measure x = G x := fun x => by rw [eG]; rfl
    have hcG : cdf (toStieltjes G hG).measure = G := funext hGf
    obtain ⟨α, hα, β, γ, hγ⟩ := hA (toStieltjes F hF).measure (toStieltjes G hG).measure a b ha
      (not_dirac_of_mid _ (by obtain ⟨x, hx⟩ := hmid; exact ⟨x, by rw [hGf]; exact hx⟩))
      (fun x hx => by
        simp only [hFf, hGf]
        rw [hcG] at hx
        exact hconv x hx)
    have hγ' : ∀ x, G x = A.evd γ (α * x + β) := fun x => by rw [← hGf]; exact hγ x
    rcases lt_trichotomy γ 0 with hneg | hzero | hpos
    · refine ⟨-γ * α, by nlinarith, -1 - γ * β, Or.inr (Or.inr ⟨-1 / γ, ?_, fun x => ?_⟩)⟩
      · exact div_pos_of_neg_of_neg (by norm_num) hneg
      · rw [hγ', evd_neg hneg]
        congr 1
        ring
    · subst hzero
      refine ⟨α, hα, β, Or.inl fun x => ?_⟩
      rw [hγ', evd_zero]
    · refine ⟨γ * α, by positivity, 1 + γ * β, Or.inr (Or.inl ⟨1 / γ, by positivity, fun x => ?_⟩)⟩
      rw [hγ', evd_pos hpos]
      congr 1
      ring
  · -- B ⇒ A
    intro hB μ ν _ _ a b ha hν hconv
    obtain ⟨c, hc, d, h⟩ := hB (cdf μ) (cdf ν) a b (isDistFun_cdf μ) (isDistFun_cdf ν)
      (exists_mid ν hν) ha hconv
    rcases h with h | ⟨α', hα', h⟩ | ⟨α', hα', h⟩
    · exact ⟨c, hc, d, 0, fun x => by rw [h x, evd_zero]⟩
    · have hγ : 0 < 1 / α' := by positivity
      refine ⟨c * α', by positivity, (d - 1) * α', 1 / α', fun x => ?_⟩
      rw [h x, evd_pos hγ, one_div_one_div]
      congr 1
      field_simp
      ring
    · have hγ : -(1 / α') < 0 := by
        have : 0 < 1 / α' := by positivity
        linarith
      refine ⟨c * α', by positivity, (d + 1) * α', -(1 / α'), fun x => ?_⟩
      rw [h x, evd_neg hγ]
      have e : -1 / -(1 / α') = α' := by field_simp
      rw [e]
      congr 1
      field_simp
      ring

end TuriMath.FisherTippettGnedenko
