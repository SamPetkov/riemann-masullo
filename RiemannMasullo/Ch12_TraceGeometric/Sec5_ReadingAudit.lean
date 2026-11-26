module

public import RiemannMasullo.Ch12_TraceGeometric.Sec5
import RiemannMasullo.AppB_AnalyticNT.Sec4b
import RiemannMasullo.Ch03_IdelicZeta.Sec1
import RiemannMasullo.Ch03_IdelicZeta.Sec2
import RiemannMasullo.Ch06_LocalGlobal.Sec3
import RiemannMasullo.Ch10_TraceSpectral.Sec1
import RiemannMasullo.Ch10_TraceSpectral.Sec2
import RiemannMasullo.Ch10_TraceSpectral.Sec3
import RiemannMasullo.Ch10_TraceSpectral.Sec4a
import RiemannMasullo.ForMathlib.Analysis.Complex.ExpSumUniqueness
import RiemannMasullo.ForMathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Reading audit for Theorem 12.5.1.1

Formalizes independence of the conclusion in `#7361` and `#7363` from two reading choices in
Theorem 12.5.1.1 (pp. 519–520):

* **Row 2 (quantifiers: norm section `τ`, free `χ` on p. 520, and `S`, ERRATA I401):**
  - `hasSum_exteriorZeros_iff_of_section` and `isEmpty_exteriorZeros_iff_of_section` show that
    changing the continuous norm section `τ` induces a term-preserving bijection on exterior zeros,
    leaving every individual test's exterior zero sum unchanged.
  - `hasSum_charExteriorZeros_iff_exteriorZeros_of_characterNormTest`,
    `isEmpty_charExteriorZeros_of_hasSum`, and `hasSum_exteriorZeros_iff_forall_charExteriorZeros`
    show that for a fixed character `χ` (matching the free `χ` on p. 520) the cancellation of
    `χ`'s exterior zeros over `χ⁻¹`-isotypic radial tests vanishing on `C₁` is equivalent to the
    absence of exterior zeros of `continuedCompletedHeckeL χ`, and across all `χ` trivial on `τ`
    is equivalent to the full all-character cancellation `traceFormula_exteriorZeros`.
  - `characterNormTest_localUnit_invariant` shows that every `χ⁻¹`-isotypic radial test is
    invariant under the local unit group at every finite place where `χ` is unramified.

* **Row 4 (Sobolev degree `s`, ERRATA I353):**
  - `spectralStripTrace_eq_of_one_lt` shows that at any half-width `β > 0` with zero-free edges,
    the trace of any nuclear representative of convolution on the strip spectral quotient is
    independent of the Sobolev order `s > 1`.
  - `traceFormula_exteriorZeros_of_stripTrace_any_order` generalizes
    `traceFormula_exteriorZeros_of_stripTrace` from `s = 3` to every Sobolev order `s > 1` under
    bare nuclearity of the strip quotient action.
  - `spectralStripMultiplicity_eq_of_interior` and
    `spectralStripMultiplicity_boundary_eq_zero_of_le_one` record the formal multiplicity weights
    at `s ≤ 1` (including `s = 0` on p. 27): interior weights agree for all `s : ℝ`, while the
    boundary multiplicity vanishes for `s ≤ 1` and is positive for `1 < s`.

Nothing imports this file.
-/

@[expose] public noncomputable section

open Filter Function IsDedekindDomain MeasureTheory NumberField Set
open scoped ContDiff NNReal NumberField.AdeleRing Topology

namespace RiemannMasullo.ReadingAudit

set_option quotPrecheck false

attribute [local instance] instIdeleClassMeasurableSpaceSec1 instIdeleClassBorelSpaceSec1
  instIdeleClassT2Sec1 instIdeleClassLocallyCompactSec1 instIdeleClassSecondCountableSec1
  instIdeleClassHaarMeasureSec1 instFiniteCompletionUnitsLocallyCompactSec4b
  instSpectralQuotientPolynormableSec3

variable {F : Type*} [Field F] [NumberField F]

local notation "V" => HeightOneSpectrum (𝓞 F)
local notation "C𝔽" => IdeleClassGroup (𝓞 F) F
local notation "C₁" => (ideleClassNorm F).ker
local notation "μ𝔽" => ideleClassTamagawaMeasure F
local notation "m𝔽" => (continuousIdeleClassNorm F : C𝔽 →ₜ* ℝ≥0ˣ)
local notation "hm𝔽" => (⟨isProperMap_ideleClassNorm F, ideleClassNorm_ne_one (F := F)⟩ :
  IsModulation m𝔽)
local notation "N(" g ")" => (((ideleClassNorm F (g : C𝔽) : ℝ≥0) : ℝ))
local notation "M(" φ ", " c ")" =>
  modulatedFourierMellin m𝔽 univ hm𝔽 μ𝔽 (φ : BruhatCompactSupport C𝔽).val c
local notation "twist(" χ ", " s ")" => ideleClassNormTwist (F := F) χ s
local notation "ord(" χ ", " s ")" =>
  MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ s
local notation "order(" χ ", " s ")" => meromorphicOrderAt (continuedCompletedHeckeL (F := F) χ) s
local notation "exteriorZeros(" τ ", " α ")" =>
  {z : {χ : PontryaginDual C𝔽 // ∀ t : ℝ≥0ˣ, χ (τ t) = 1} × ℂ //
    0 < ord(z.1.val, z.2) ∧ α ≤ |z.2.re - 1 / 2|}
local notation "charExteriorZeros(" χ ", " α ")" =>
  {s : ℂ // 0 < ord(χ, s) ∧ α ≤ |s.re - 1 / 2|}
local notation "zeroTerm(" φ ", " z ")" =>
  ((ord((z).val.1.val, (z).val.2) : ℤ) : ℂ) * M(φ, twist((z).val.1.val, (z).val.2 - 1 / 2))
local notation "charZeroTerm(" χ ", " φ ", " s ")" =>
  ((ord(χ, (s).val) : ℤ) : ℂ) * M(φ, twist(χ, (s).val - 1 / 2))
local notation "classVolume" => (((normOneIdeleClassTamagawaMeasure F) univ).toReal : ℂ)
local notation "archTest" => ((w : InfinitePlace F) → BruhatCompactSupport w.Completionˣ)
local notation "finiteTest" => ((v : V) → BruhatCompactSupport (v.adicCompletion F)ˣ)
local notation "archClass(" w ")" => IdeleClassGroup.ofCompletion (𝓞 F) F w
local notation "finiteClass(" v ")" => IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
local notation "finiteVolume(" v ")" =>
  (finiteLocalMultiplicativeTamagawaMeasure F v
    ((HeightOneSpectrum.adicCompletionIntegers F v).units : Set _)).toReal
local notation "finiteTerm(" v ", " b ")" =>
  ((Real.log ((v : V).asIdeal.absNorm : ℝ) / finiteVolume(v) : ℝ) : ℂ) *
    finiteConnesWeilPrincipalValue v 1 b
local notation "localTerms(" φ ", " a ", " b ")" =>
  (M(φ, twist(1, 1 / 2)) + M(φ, twist(1, -1 / 2)) -
    classVolume * ((∑ w : InfinitePlace F, infiniteConnesWeilPrincipalValue w (a w)) +
      ∑' v : V, finiteTerm(v, b v)))
local notation "archRestricts(" φ ", " a ")" =>
  (∀ (w : InfinitePlace F) (u : w.Completionˣ), (a w).val u = (φ).val (archClass(w) u))
local notation "finiteRestricts(" φ ", " b ")" =>
  (∀ (v : V) (u : (v.adicCompletion F)ˣ), (b v).val u = (φ).val (finiteClass(v) u))
local notation "restriction" =>
  (⟨(ideleClassNorm F).ker.subtype, continuous_subtype_val⟩ : C₁ →ₜ* C𝔽)
local notation "hStrip(" hα ")" => (neg_nonpos.mpr hα |>.trans hα)
local notation "stripQuot(" hα ", " hs ")" =>
  spectralSobolevQuotient F (1 / 2) (hStrip(hα)) (le_of_lt (zero_lt_one.trans hs))
local notation "stripConv(" hα ", " hs ", " φ ")" =>
  spectralConvolution (F := F) (1 / 2) (hStrip(hα)) (le_of_lt (zero_lt_one.trans hs)) φ
local notation "σ𝔽" => fun t : ℝ≥0ˣ ↦
  (QuotientGroup.mk (canonicalIdeleNormSection F t) : C𝔽)

/-! ### Part 1: Norm-section invariance and fixed-character vs all-character quantifiers -/

section SectionInvariance

private theorem normTwist_shift (χ χ' : PontryaginDual C𝔽) (y : ℝ)
    (hχ' : ∀ g, (χ' g : ℂ) = (χ g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I))
    (w : ℂ) (g : C𝔽) :
    twist(χ', w) g = twist(χ, w + y * Complex.I) g := by
  have hN : (N(g) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
  change (χ' g : ℂ) * (N(g) : ℂ) ^ w = (χ g : ℂ) * (N(g) : ℂ) ^ (w + y * Complex.I)
  rw [hχ', Complex.cpow_add _ _ hN]
  ring

private theorem heckeGammaFactor_of_normTwist (χ χ' : PontryaginDual C𝔽) (y : ℝ)
    (hχ' : ∀ g, (χ' g : ℂ) = (χ g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I)) (w : ℂ) :
    heckeGammaFactor χ' w = heckeGammaFactor χ (w + y * Complex.I) := by
  classical
  have htw := normTwist_shift χ χ' y hχ'
  have hsplit (g : C𝔽) : twist(χ', 0) g = twist(χ, 0) g * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) := by
    rw [htw, zero_add]
    change (χ g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) =
      ((χ g : ℂ) * (N(g) : ℂ) ^ (0 : ℂ)) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I)
    rw [Complex.cpow_zero, mul_one]
  unfold heckeGammaFactor
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  by_cases hv : v.IsReal
  · simp only [dite_eq_left hv]
    let a := (realHeckeCharacter_parameters χ v hv).exists.choose
    have ha := (realHeckeCharacter_parameters χ v hv).exists.choose_spec
    have hr : (realHeckeCharacter_parameters χ' v hv).exists.choose = (a.1 + y * Complex.I, a.2) := by
      refine (realHeckeCharacter_parameters χ' v hv).unique
        (realHeckeCharacter_parameters χ' v hv).exists.choose_spec
        ⟨by have ha1 : a.1.re = 0 := ha.1; simp [ha1], fun x ↦ ?_⟩
      let e := (InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm
      let g := archClass(v) (Units.map e.toMonoidHom x)
      have hx := ha.2 x
      change twist(χ', 0) g = _
      change twist(χ, 0) g = _ at hx
      have hn : N(g) = ‖(x : ℝ)‖ := by
        change ((ideleClassNorm F (archClass(v) _)).val : ℝ) = _
        rw [ideleClassNorm_ofCompletion, hv.mult_eq_one, pow_one]
        exact (InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.isometry.norm_map_of_map_zero
          (map_zero e) (x : ℝ)
      have hx0 : ((‖(x : ℝ)‖ : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr x.ne_zero)
      rw [hsplit, hx, hn, Complex.cpow_add _ _ hx0]
      ring
    rw [hr]
    congr 1
    ring
  · simp only [dite_eq_right hv]
    have hc := InfinitePlace.not_isReal_iff_isComplex.mp hv
    let a := (complexHeckeCharacter_parameters χ v hc).exists.choose
    have ha := (complexHeckeCharacter_parameters χ v hc).exists.choose_spec
    have hr : (complexHeckeCharacter_parameters χ' v hc).exists.choose =
        (a.1 + y * Complex.I, a.2) := by
      refine (complexHeckeCharacter_parameters χ' v hc).unique
        (complexHeckeCharacter_parameters χ' v hc).exists.choose_spec
        ⟨by have ha1 : a.1.re = 0 := ha.1; simp [ha1], fun x ↦ ?_⟩
      let e := (InfinitePlace.Completion.ringEquivComplexOfIsComplex hc).symm
      let g := archClass(v) (Units.map e.toMonoidHom x)
      have hx := ha.2 x
      change twist(χ', 0) g = _
      change twist(χ, 0) g = _ at hx
      have hn : N(g) = ‖(x : ℂ)‖ ^ 2 := by
        change ((ideleClassNorm F (archClass(v) _)).val : ℝ) = _
        rw [ideleClassNorm_ofCompletion, hc.mult_eq_two]
        have h2 : ‖e (x : ℂ)‖ = ‖(x : ℂ)‖ :=
          (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hc).symm.isometry.norm_map_of_map_zero
            (map_zero e) (x : ℂ)
        simpa using h2
      have hx0 : ((‖(x : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr x.ne_zero))
      rw [hsplit, hx, hn, Complex.cpow_add _ _ hx0]
      ring
    rw [hr]
    congr 2
    ring

/-- Twisting a unitary character by an imaginary norm power `|·|^{iy}` shifts the divisor of its
continued completed Hecke L-function by `iy`. -/
theorem continuedCompletedHeckeL_divisor_of_normTwist (χ χ' : PontryaginDual C𝔽) (y : ℝ)
    (hχ' : ∀ g, (χ' g : ℂ) = (χ g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I)) (s : ℂ) :
    ord(χ', s) = ord(χ, s + y * Complex.I) := by
  classical
  have htw := normTwist_shift χ χ' y hχ'
  have hre (w : ℂ) : (w + y * Complex.I).re = w.re := by simp
  have hsplit (g : C𝔽) : twist(χ', 0) g = twist(χ, 0) g * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) := by
    rw [htw, zero_add]
    change (χ g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) =
      ((χ g : ℂ) * (N(g) : ℂ) ^ (0 : ℂ)) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I)
    rw [Complex.cpow_zero, mul_one]
  have hunit (v : V) (x : (v.adicCompletionIntegers F)ˣ) :
      (twist(χ', 0)).restrict v x = (twist(χ, 0)).restrict v x := by
    let u := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom x
    have hn : ‖(u : v.adicCompletion F)‖ = 1 :=
      Valued.toNormedField.norm_eq_one_iff.mpr
        ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (a := u)).mp
          ⟨x.val.property, x.inv.property⟩)
    have hN : N(finiteClass(v) u) = 1 := by
      rw [ideleClassNorm_ofAdicCompletion]
      exact hn
    change (twist(χ', 0)).restrict v (u : v.adicCompletion F) =
      (twist(χ, 0)).restrict v (u : v.adicCompletion F)
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe, HeckeCharacter.restrict,
      MulChar.ofUnitHom_coe]
    change twist(χ', 0) (finiteClass(v) u) = twist(χ, 0) (finiteClass(v) u)
    rw [hsplit, hN]
    simp
  have hram (v : V) : (twist(χ', 0)).IsUnramifiedAt v ↔ (twist(χ, 0)).IsUnramifiedAt v := by
    simp only [HeckeCharacter.isUnramifiedAt_iff, hunit]
  have hfac (w : ℂ) (hw : 1 < w.re) (v : V) :
      finiteHeckeEulerFactor χ' v w = finiteHeckeEulerFactor χ v (w + y * Complex.I) := by
    by_cases hu : (twist(χ, 0)).IsUnramifiedAt v
    · let val : Valuation (v.adicCompletion F) (WithZero (Multiplicative ℤ)) := Valued.v
      have hπ := val.exists_isUniformizer_of_isCyclic_of_nontrivial.choose_spec
      let π : (v.adicCompletion F)ˣ := Units.mk0 _ hπ.ne_zero
      have h1 := finiteHeckeEulerFactor_inv_uniformizer χ' v π hπ ((hram v).mpr hu)
        (show w ∈ Complex.re ⁻¹' Ioi (1 : ℝ) from hw)
      have h2 := finiteHeckeEulerFactor_inv_uniformizer χ v π hπ hu
        (show w + y * Complex.I ∈ Complex.re ⁻¹' Ioi (1 : ℝ) from by
          change 1 < (w + y * Complex.I).re; rw [hre]; exact hw)
      have h3 : finitePlaceRestriction F v (twist(χ', w)) π =
          finitePlaceRestriction F v (twist(χ, w + y * Complex.I)) π := htw w _
      rw [← inv_inj, h1, h2, h3]
    · unfold finiteHeckeEulerFactor
      rw [ite_eq_right (mt (hram v).mp hu), ite_eq_right hu]
  have hcomp (w : ℂ) (hw : 1 < w.re) :
      completedHeckeL χ' ⟨w, hw⟩ = completedHeckeL χ ⟨w + y * Complex.I, by
        change 1 < (w + y * Complex.I).re; rw [hre]; exact hw⟩ := by
    have hw' : 1 < (w + y * Complex.I).re := by rw [hre]; exact hw
    have h1 := finiteHeckeL_hasProd χ' ⟨w, hw⟩
    have h2 := finiteHeckeL_hasProd χ ⟨w + y * Complex.I, hw'⟩
    change HasProd (fun v ↦ finiteHeckeEulerFactor χ' v w) _ at h1
    change HasProd (fun v ↦ finiteHeckeEulerFactor χ v (w + y * Complex.I)) _ at h2
    rw [show (fun v ↦ finiteHeckeEulerFactor χ' v w) =
      fun v ↦ finiteHeckeEulerFactor χ v (w + y * Complex.I) from funext (hfac w hw)] at h1
    unfold completedHeckeL
    change heckeGammaFactor χ' w * finiteHeckeL χ' ⟨w, hw⟩ =
      heckeGammaFactor χ (w + y * Complex.I) * finiteHeckeL χ ⟨w + y * Complex.I, hw'⟩
    rw [heckeGammaFactor_of_normTwist χ χ' y hχ', h1.unique h2]
  have hL' := continuedCompletedHeckeL_spec χ'
  have hL := continuedCompletedHeckeL_spec χ
  let g : ℂ → ℂ := fun w ↦ continuedCompletedHeckeL χ (w + y * Complex.I)
  have hg : MeromorphicOn g univ := fun w _ ↦
    (hL.1 (mem_univ _)).meromorphicAt.comp_analyticAt (analyticAt_id.add analyticAt_const)
  have hTwo : meromorphicOrderAt (continuedCompletedHeckeL χ' - g) (2 : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    have hn : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with w hw
    have hw' : 1 < (w + y * Complex.I).re := by rw [hre]; exact hw
    refine sub_eq_zero.mpr ?_
    change continuedCompletedHeckeL χ' w = continuedCompletedHeckeL χ (w + y * Complex.I)
    rw [show w = ((⟨w, hw⟩ : Complex.re ⁻¹' Ioi (1 : ℝ)) : ℂ) from rfl, hL'.2 ⟨w, hw⟩, hcomp w hw]
    exact (hL.2 ⟨w + y * Complex.I, hw'⟩).symm
  have hev : continuedCompletedHeckeL χ' =ᶠ[𝓝[≠] s] g :=
    (meromorphicOrderAt_eq_top_iff.mp
      ((hL'.1.meromorphicOn.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
        (mem_univ (2 : ℂ)) (mem_univ s) hTwo)).mono fun _ hz ↦ sub_eq_zero.mp hz
  rw [MeromorphicOn.divisor_apply hL'.1.meromorphicOn (mem_univ s),
    MeromorphicOn.divisor_apply hL.1.meromorphicOn (mem_univ _), meromorphicOrderAt_congr hev,
    ← meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt]
  rfl

/-- The unitary norm-power character `g ↦ |g|_F^{iy}` on the idele class group. -/
private def unitaryNormPower (y : ℝ) : PontryaginDual C𝔽 where
  toFun g := Circle.exp (y * Real.log N(g))
  map_one' := by
    have hN : N((1 : C𝔽)) = 1 := by simp
    rw [hN, Real.log_one, mul_zero, Circle.exp_zero]
  map_mul' g₁ g₂ := by
    have hpos₁ : 0 < N(g₁) := NNReal.coe_pos.mpr (Units.zero_lt _)
    have hpos₂ : 0 < N(g₂) := NNReal.coe_pos.mpr (Units.zero_lt _)
    have hmul : N(g₁ * g₂) = N(g₁) * N(g₂) := by
      rw [map_mul, Units.val_mul, NNReal.coe_mul]
    rw [hmul, Real.log_mul hpos₁.ne' hpos₂.ne', mul_add, Circle.exp_add]
  continuous_toFun := by
    have hN : Continuous (fun g : C𝔽 ↦ N(g)) :=
      (NNReal.continuous_coe.comp Units.continuous_val).comp
        (isProperMap_ideleClassNorm F).continuous
    exact Circle.exp.continuous.comp
      (continuous_const.mul (hN.log fun g ↦ (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'))

private theorem unitaryNormPower_coe (y : ℝ) (g : C𝔽) :
    (unitaryNormPower (F := F) y g : ℂ) = (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) := by
  have hpos : 0 < N(g) := NNReal.coe_pos.mpr (Units.zero_lt _)
  change Complex.exp (((y * Real.log N(g) : ℝ) : ℂ) * Complex.I) = _
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le]
  congr 1
  push_cast
  ring

/-- Given a norm section `τ` and any unitary character `χ`, there is a unique real exponent `y`
such that `χ * |·|^{iy}` is trivial on `τ`. -/
private theorem existsUnique_section_shift (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) (χ : PontryaginDual C𝔽) :
    ∃! y : ℝ, ∀ t : ℝ≥0ˣ, (χ * unitaryNormPower (F := F) y) (τ t) = 1 := by
  let c : ℝ≥0ˣ →ₜ* ℂ := (⟨Circle.coeHom, continuous_subtype_val⟩ : Circle →ₜ* ℂ).comp (χ.comp τ)
  obtain ⟨z, ⟨hzre, hz⟩, huniq⟩ := existsUnique_unitaryComplexPower c (fun t ↦ Circle.norm_coe _)
  have hneg : ((-z.im : ℝ) : ℂ) * Complex.I = -z := by
    apply Complex.ext <;> simp [hzre]
  refine ⟨-z.im, fun t ↦ ?_, fun y hy ↦ ?_⟩
  · apply Subtype.ext
    change (χ (τ t) : ℂ) * (unitaryNormPower (F := F) (-z.im) (τ t) : ℂ) = 1
    rw [unitaryNormPower_coe, hneg]
    have hnt : N(τ t) = ((t : ℝ≥0) : ℝ) := congrArg (fun u : ℝ≥0ˣ ↦ (u.val : ℝ)) (hτ t)
    have hpos : ((((t : ℝ≥0) : ℝ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)).ne'
    have hct : (χ (τ t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ z := hz t
    rw [hnt, hct, ← Complex.cpow_add _ _ hpos, add_neg_cancel, Complex.cpow_zero]
  · have hzeq : (-(y : ℂ) * Complex.I) = z := by
      refine huniq (-(y : ℂ) * Complex.I) ⟨by simp, fun t ↦ ?_⟩
      have h1 : (χ (τ t) : ℂ) * (unitaryNormPower (F := F) y (τ t) : ℂ) = 1 :=
        congrArg Subtype.val (hy t)
      rw [unitaryNormPower_coe] at h1
      have hnt : N(τ t) = ((t : ℝ≥0) : ℝ) := congrArg (fun u : ℝ≥0ˣ ↦ (u.val : ℝ)) (hτ t)
      have hpos : ((((t : ℝ≥0) : ℝ)) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt t)).ne'
      rw [hnt] at h1
      change (χ (τ t) : ℂ) = (((t : ℝ≥0) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I)
      have hmul := congrArg (· * (((t : ℝ≥0) : ℝ) : ℂ) ^ (-(y : ℂ) * Complex.I)) h1
      simp only [one_mul] at hmul
      rw [mul_assoc, ← Complex.cpow_add _ _ hpos,
        show (y : ℂ) * Complex.I + -(y : ℂ) * Complex.I = 0 by ring,
        Complex.cpow_zero, mul_one] at hmul
      exact hmul
    have him := congrArg Complex.im hzeq
    simp at him
    linarith

private def sectionShiftExp (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C𝔽) : ℝ :=
  (existsUnique_section_shift τ hτ χ).exists.choose

private theorem sectionShiftExp_spec (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C𝔽) (t : ℝ≥0ˣ) :
    (χ * unitaryNormPower (F := F) (sectionShiftExp τ hτ χ)) (τ t) = 1 :=
  (existsUnique_section_shift τ hτ χ).exists.choose_spec t

private theorem sectionShiftExp_unique (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C𝔽) {y : ℝ}
    (hy : ∀ t : ℝ≥0ˣ, (χ * unitaryNormPower (F := F) y) (τ t) = 1) :
    y = sectionShiftExp τ hτ χ :=
  (existsUnique_section_shift τ hτ χ).unique hy (sectionShiftExp_spec τ hτ χ)

/-- Re-indexing exterior zeros from norm section `τ₁` to norm section `τ₂`. -/
private def exteriorZerosSectionEquiv (τ₁ τ₂ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ₁ : RightInverse τ₁ (ideleClassNorm F)) (hτ₂ : RightInverse τ₂ (ideleClassNorm F))
    (α : ℝ) :
    exteriorZeros(τ₁, α) ≃ exteriorZeros(τ₂, α) where
  toFun z :=
    let y := sectionShiftExp τ₂ hτ₂ z.val.1.val
    let χ' := z.val.1.val * unitaryNormPower (F := F) y
    have hχ' : ∀ g, (χ' g : ℂ) = (z.val.1.val g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) :=
      fun g ↦ by
        change (z.val.1.val g : ℂ) * (unitaryNormPower (F := F) y g : ℂ) = _
        rw [unitaryNormPower_coe]
    have hord : ord(χ', z.val.2 - y * Complex.I) = ord(z.val.1.val, z.val.2) := by
      rw [continuedCompletedHeckeL_divisor_of_normTwist z.val.1.val χ' y hχ', sub_add_cancel]
    have hre : (z.val.2 - y * Complex.I).re = z.val.2.re := by simp
    ⟨(⟨χ', sectionShiftExp_spec τ₂ hτ₂ z.val.1.val⟩, z.val.2 - y * Complex.I),
      hord.symm ▸ z.property.1, hre.symm ▸ z.property.2⟩
  invFun z :=
    let y := sectionShiftExp τ₁ hτ₁ z.val.1.val
    let χ' := z.val.1.val * unitaryNormPower (F := F) y
    have hχ' : ∀ g, (χ' g : ℂ) = (z.val.1.val g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) :=
      fun g ↦ by
        change (z.val.1.val g : ℂ) * (unitaryNormPower (F := F) y g : ℂ) = _
        rw [unitaryNormPower_coe]
    have hord : ord(χ', z.val.2 - y * Complex.I) = ord(z.val.1.val, z.val.2) := by
      rw [continuedCompletedHeckeL_divisor_of_normTwist z.val.1.val χ' y hχ', sub_add_cancel]
    have hre : (z.val.2 - y * Complex.I).re = z.val.2.re := by simp
    ⟨(⟨χ', sectionShiftExp_spec τ₁ hτ₁ z.val.1.val⟩, z.val.2 - y * Complex.I),
      hord.symm ▸ z.property.1, hre.symm ▸ z.property.2⟩
  left_inv z := by
    let y := sectionShiftExp τ₂ hτ₂ z.val.1.val
    let χ' := z.val.1.val * unitaryNormPower (F := F) y
    have hmul : χ' * unitaryNormPower (F := F) (-y) = z.val.1.val := by
      ext1 g
      apply Subtype.ext
      change ((z.val.1.val g : ℂ) * (unitaryNormPower (F := F) y g : ℂ)) *
        (unitaryNormPower (F := F) (-y) g : ℂ) = (z.val.1.val g : ℂ)
      rw [unitaryNormPower_coe, unitaryNormPower_coe, mul_assoc]
      have hpos : (N(g) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
      rw [← Complex.cpow_add _ _ hpos,
        show (y : ℂ) * Complex.I + ((-y : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.cpow_zero, mul_one]
    have hy' : -y = sectionShiftExp τ₁ hτ₁ χ' :=
      sectionShiftExp_unique τ₁ hτ₁ χ' (fun t ↦ by rw [hmul]; exact z.val.1.property t)
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [← hy']
      exact hmul
    · dsimp only
      rw [← hy']
      push_cast
      ring
  right_inv z := by
    let y := sectionShiftExp τ₁ hτ₁ z.val.1.val
    let χ' := z.val.1.val * unitaryNormPower (F := F) y
    have hmul : χ' * unitaryNormPower (F := F) (-y) = z.val.1.val := by
      ext1 g
      apply Subtype.ext
      change ((z.val.1.val g : ℂ) * (unitaryNormPower (F := F) y g : ℂ)) *
        (unitaryNormPower (F := F) (-y) g : ℂ) = (z.val.1.val g : ℂ)
      rw [unitaryNormPower_coe, unitaryNormPower_coe, mul_assoc]
      have hpos : (N(g) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (NNReal.coe_pos.mpr (Units.zero_lt _)).ne'
      rw [← Complex.cpow_add _ _ hpos,
        show (y : ℂ) * Complex.I + ((-y : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
        Complex.cpow_zero, mul_one]
    have hy' : -y = sectionShiftExp τ₂ hτ₂ χ' :=
      sectionShiftExp_unique τ₂ hτ₂ χ' (fun t ↦ by rw [hmul]; exact z.val.1.property t)
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      dsimp only
      rw [← hy']
      exact hmul
    · dsimp only
      rw [← hy']
      push_cast
      ring

private theorem zeroTerm_exteriorZerosSectionEquiv (τ₁ τ₂ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ₁ : RightInverse τ₁ (ideleClassNorm F)) (hτ₂ : RightInverse τ₂ (ideleClassNorm F))
    (α : ℝ) (φ : BruhatCompactSupport C𝔽) (z : exteriorZeros(τ₁, α)) :
    zeroTerm(φ, exteriorZerosSectionEquiv τ₁ τ₂ hτ₁ hτ₂ α z) = zeroTerm(φ, z) := by
  let y := sectionShiftExp τ₂ hτ₂ z.val.1.val
  let χ' := z.val.1.val * unitaryNormPower (F := F) y
  have hχ' : ∀ g, (χ' g : ℂ) = (z.val.1.val g : ℂ) * (N(g) : ℂ) ^ ((y : ℂ) * Complex.I) :=
    fun g ↦ by
      change (z.val.1.val g : ℂ) * (unitaryNormPower (F := F) y g : ℂ) = _
      rw [unitaryNormPower_coe]
  have hord : ord(χ', z.val.2 - y * Complex.I) = ord(z.val.1.val, z.val.2) := by
    rw [continuedCompletedHeckeL_divisor_of_normTwist z.val.1.val χ' y hχ', sub_add_cancel]
  have harg : z.val.2 - (y : ℂ) * Complex.I - 1 / 2 + (y : ℂ) * Complex.I = z.val.2 - 1 / 2 := by
    ring
  have htw : twist(χ', z.val.2 - y * Complex.I - 1 / 2) = twist(z.val.1.val, z.val.2 - 1 / 2) := by
    ext1 g
    rw [normTwist_shift z.val.1.val χ' y hχ', harg]
  change ((ord(χ', z.val.2 - y * Complex.I) : ℤ) : ℂ) *
      M(φ, twist(χ', z.val.2 - y * Complex.I - 1 / 2)) = _
  rw [hord, htw]

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 2). For every individual test
`φ`, changing the continuous norm section `τ` re-indexes `exteriorZeros(τ, α)` without changing any
term, so the exterior-zero sum holds for `τ₁` if and only if it holds for `τ₂`. -/
theorem hasSum_exteriorZeros_iff_of_section (τ₁ τ₂ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ₁ : RightInverse τ₁ (ideleClassNorm F)) (hτ₂ : RightInverse τ₂ (ideleClassNorm F))
    (φ : BruhatCompactSupport C𝔽) (α : ℝ) (T : ℂ) :
    HasSum (fun z : exteriorZeros(τ₁, α) ↦ zeroTerm(φ, z)) T ↔
      HasSum (fun z : exteriorZeros(τ₂, α) ↦ zeroTerm(φ, z)) T := by
  let e := exteriorZerosSectionEquiv τ₁ τ₂ hτ₁ hτ₂ α
  have hterm : (fun z : exteriorZeros(τ₂, α) ↦ zeroTerm(φ, z)) ∘ e =
      fun z : exteriorZeros(τ₁, α) ↦ zeroTerm(φ, z) :=
    funext fun z ↦ zeroTerm_exteriorZerosSectionEquiv τ₁ τ₂ hτ₁ hτ₂ α φ z
  rw [← e.hasSum_iff, hterm]

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 2). The absence of exterior
zeros at half-width `α` is independent of the choice of continuous norm section `τ`. -/
theorem isEmpty_exteriorZeros_iff_of_section (τ₁ τ₂ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ₁ : RightInverse τ₁ (ideleClassNorm F)) (hτ₂ : RightInverse τ₂ (ideleClassNorm F))
    (α : ℝ) :
    IsEmpty exteriorZeros(τ₁, α) ↔ IsEmpty exteriorZeros(τ₂, α) :=
  (exteriorZerosSectionEquiv τ₁ τ₂ hτ₁ hτ₂ α).isEmpty_congr

end SectionInvariance

section SingleCharacterEquivalence

private theorem character_eq_of_section_and_normOne (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {χ χ₀ : PontryaginDual C𝔽}
    (h1 : ∀ t, χ (τ t) = 1) (h0 : ∀ t, χ₀ (τ t) = 1)
    (hC : ∀ u : C₁, (χ * χ₀⁻¹) u.val = 1) : χ = χ₀ := by
  refine ContinuousMonoidHom.ext fun x ↦ ?_
  let t := ideleClassNorm F x
  have hu : (τ t)⁻¹ * x ∈ C₁ := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hτ t, inv_mul_cancel]
  have key : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → ψ x = ψ ((τ t)⁻¹ * x) :=
    fun ψ hψ ↦ by rw [map_mul, map_inv, hψ, inv_one, one_mul]
  have h := hC ⟨_, hu⟩
  change χ ((τ t)⁻¹ * x) * (χ₀ ((τ t)⁻¹ * x))⁻¹ = 1 at h
  exact (key χ h1).trans ((mul_inv_eq_one.mp h).trans (key χ₀ h0).symm)

open Classical in
private theorem characterNormTest_mellin_eq (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g)
    (hgc : HasCompactSupport g) (ψ : PontryaginDual C𝔽) (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = (ψ x : ℂ) * g (Real.log N(x)))
    (χ : PontryaginDual C𝔽) (s : ℂ) :
    M(φ, twist(χ, s)) =
      (if ∀ u : C₁, (χ * ψ) u.val = 1 then classVolume else 0) *
        ∫ t, g (Real.log ((t : ℝ≥0) : ℝ)) * ((χ * ψ) (σ𝔽 t) : ℂ) * (((t : ℝ≥0) : ℝ) : ℂ) ^ s
          ∂positiveRealHaar := by
  obtain ⟨φr, hφr⟩ := exists_normTest (F := F) g hg hgc
  rw [← normTest_mellin g hg.continuous φr hφr (χ * ψ) s]
  simp only [modulatedFourierMellin, relativeVerticalStrip, preimage_univ, indicator_univ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change φ.val x * ((χ x : ℂ) * (N(x) : ℂ) ^ s) =
    φr.val x * (((χ * ψ) x : ℂ) * (N(x) : ℂ) ^ s)
  rw [show (((χ * ψ) x : Circle) : ℂ) = (χ x : ℂ) * (ψ x : ℂ) from Circle.coe_mul _ _,
    hφ x, hφr x]
  ring

private theorem classVolume_ne_zero : (classVolume : ℂ) ≠ 0 := by
  have hvol := normOneIdeleClassTamagawaMeasure_volume (F := F)
  have hc0 : normOneIdeleClassTamagawaMeasure F univ ≠ 0 := by
    rw [hvol, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have := NumberField.Units.regulator_pos F
    have := NumberField.classNumber_pos F
    have := NumberField.Units.torsionOrder_pos F
    have : (0 : ℝ) < Real.sqrt (Int.natAbs (NumberField.discr F) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast Int.natAbs_pos.mpr (NumberField.discr_ne_zero F))
    positivity
  have hct : normOneIdeleClassTamagawaMeasure F univ ≠ ⊤ := by
    rw [hvol]; exact ENNReal.ofReal_ne_top
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hc0, hct⟩)

private theorem char_zeros_discrete (χ : PontryaginDual C𝔽) (z : ℂ) :
    ∀ᶠ u in 𝓝[≠] z, ¬ 0 < ord(χ, u + 1 / 2) := by
  have hD := (MeromorphicOn.divisor (continuedCompletedHeckeL (F := F) χ) univ).eq_zero_codiscreteWithin
  have h := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hD) (z + 1 / 2) (mem_univ _)
  rw [compl_univ, union_empty] at h
  have ht : Tendsto (fun u : ℂ ↦ u + 1 / 2) (𝓝[≠] z) (𝓝[≠] (z + 1 / 2)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.add continuous_const).tendsto z).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact fun h' ↦ hu (add_right_cancel h')
  filter_upwards [ht.eventually h] with u hu
  change _ = (0 : ℤ) at hu
  rw [hu]; exact lt_irrefl 0

private theorem char_zero_re_le_one (χ : PontryaginDual C𝔽) {s : ℂ} (hs : 0 < ord(χ, s)) :
    s.re ≤ 1 := by
  rcases le_or_gt s.re 0 with h | h
  · linarith
  · have hspec := continuedCompletedHeckeL_spec χ
    rw [MeromorphicOn.divisor_apply hspec.1.meromorphicOn (mem_univ s)] at hs
    have ho : 0 < order(χ, s) := by
      by_contra hle
      rw [not_lt] at hle
      obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp
        (ne_top_of_le_ne_top (WithTop.coe_ne_top (a := (0 : ℤ))) hle)
      rw [← hn, WithTop.untop₀_coe] at hs
      rw [← hn] at hle
      exact absurd (WithTop.coe_le_coe.mp hle) (not_le.mpr hs)
    exact (completedHeckeL_continuation_zeros χ _ hspec.1 hspec.2 h ho).le

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 2; ERRATA I401). For a fixed
character `χ` trivial on `τ` and any `χ⁻¹`-isotypic radial test `φ`, all other character rows
vanish in the Mellin transform, so the all-character exterior sum agrees identically with the
single-character exterior sum for `χ`. -/
theorem hasSum_charExteriorZeros_iff_exteriorZeros_of_characterNormTest
    (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F))
    (χ : PontryaginDual C𝔽) (hχ : ∀ t, χ (τ t) = 1)
    (g : ℝ → ℂ) (hg : ContDiff ℝ (∞) g) (hgc : HasCompactSupport g)
    (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = (χ⁻¹ x : ℂ) * g (Real.log N(x)))
    (α : ℝ) (T : ℂ) :
    HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) T ↔
      HasSum (fun s : charExteriorZeros(χ, α) ↦ charZeroTerm(χ, φ, s)) T := by
  classical
  let ι := {z : exteriorZeros(τ, α) // z.val.1.val = χ}
  have hsupp : Function.support (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) ⊆
      {z | z.val.1.val = χ} := by
    intro z hz
    by_contra hne
    apply hz
    dsimp only
    rw [characterNormTest_mellin_eq g hg hgc χ⁻¹ φ hφ z.val.1.val (z.val.2 - 1 / 2)]
    have hnot : ¬ ∀ u : C₁, (z.val.1.val * χ⁻¹) u.val = 1 := fun h1 ↦
      hne (character_eq_of_section_and_normOne τ hτ z.val.1.property hχ h1)
    rw [ite_eq_right hnot, zero_mul, mul_zero]
  let e : charExteriorZeros(χ, α) ≃ ι :=
    { toFun := fun s ↦ ⟨⟨(⟨χ, hχ⟩, s.val), s.property⟩, rfl⟩
      invFun := fun i ↦ ⟨i.val.val.2, by have h := i.val.property; rw [i.property] at h; exact h⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun i ↦ by
        apply Subtype.ext; apply Subtype.ext
        exact Prod.ext (Subtype.ext i.property.symm) rfl }
  have hcomp : (fun s : charExteriorZeros(χ, α) ↦ charZeroTerm(χ, φ, s)) =
      (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) ∘ (Subtype.val : ι → _) ∘ e := by
    funext s
    rfl
  rw [← hasSum_subtype_iff_of_support_subset hsupp, hcomp]
  exact e.hasSum_iff.symm

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 2; ERRATA I401). Even for a
single fixed unitary character `χ` (without quantifying over other characters or choosing a norm
section), if the exterior zero terms of `χ` sum to zero for every `χ⁻¹`-isotypic radial test
vanishing on `C₁`, then `continuedCompletedHeckeL χ` has no zero with `|Re s − 1/2| ≥ α`. -/
theorem isEmpty_charExteriorZeros_of_hasSum (χ : PontryaginDual C𝔽) (α : ℝ)
    (hT : ∀ (g : ℝ → ℂ), ContDiff ℝ (∞) g → HasCompactSupport g → g 0 = 0 →
      ∀ φ : BruhatCompactSupport C𝔽,
        (∀ x, φ.val x = (χ⁻¹ x : ℂ) * g (Real.log N(x))) →
        HasSum (fun s : charExteriorZeros(χ, α) ↦ charZeroTerm(χ, φ, s)) 0) :
    IsEmpty charExteriorZeros(χ, α) := by
  classical
  by_contra hne
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hne
  let w₀ : ℂ := s₀.val - 1 / 2
  let β : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let H₀ : ℝ → ℂ := fun x ↦ (β x : ℂ) * Complex.exp (-(w₀ * x))
  have hH₀ : ContDiff ℝ (∞) H₀ :=
    (Complex.ofRealCLM.contDiff.comp β.contDiff).mul
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff).neg)
  have hH₀c : HasCompactSupport H₀ :=
    (β.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  have hH₀neg : ∀ x : ℝ, x ≤ 0 → H₀ x = 0 := fun x hx ↦ by
    have : β x = 0 := β.zero_of_le_dist (by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; change (1 / 4 : ℝ) ≤ _; linarith)
    simp only [H₀, this, Complex.ofReal_zero, zero_mul]
  have hg (y : ℝ) : ContDiff ℝ (∞) (fun x ↦ H₀ (x - y)) := hH₀.comp (contDiff_id.sub contDiff_const)
  have hgc (y : ℝ) : HasCompactSupport (fun x ↦ H₀ (x - y)) :=
    hH₀c.comp_homeomorph (Homeomorph.subRight y)
  choose φ hφ using fun y : ℝ ↦ exists_characterNormTest (F := F) χ⁻¹ _ (hg y) (hgc y)
  let K : ℂ → ℂ := fun w ↦ ∫ x : ℝ, H₀ x * Complex.exp (w * x)
  let w : charExteriorZeros(χ, α) → ℂ := fun s ↦ s.val - 1 / 2
  let b : charExteriorZeros(χ, α) → ℂ := fun s ↦
    ((ord(χ, s.val) : ℤ) : ℂ) * (classVolume * K (w s))
  have hsum (y : ℝ) (hy : 0 ≤ y) : HasSum (fun s : charExteriorZeros(χ, α) ↦
      b s * Complex.exp (w s * y)) 0 := by
    have h0 : H₀ (0 - y) = 0 := hH₀neg _ (by linarith)
    have h := hT (fun x ↦ H₀ (x - y)) (hg y) (hgc y) h0 (φ y) (hφ y)
    have hfun : (fun s : charExteriorZeros(χ, α) ↦ charZeroTerm(χ, φ y, s)) =
        fun s : charExteriorZeros(χ, α) ↦ b s * Complex.exp (w s * y) := by
      funext s
      rw [characterNormTest_mellin_eq _ (hg y) (hgc y) χ⁻¹ (φ y) (hφ y)]
      have hone : χ * χ⁻¹ = 1 := mul_inv_cancel χ
      rw [ite_eq_left (fun u ↦ by rw [hone]; rfl)]
      beta_reduce
      rw [grh_shift_integral H₀ hH₀.continuous _ (fun t ↦ by rw [hone]; rfl) y]
      dsimp only [b, w, K]
      ring
    rwa [hfun] at h
  have hw : Function.Injective w := fun s₁ s₂ h ↦ Subtype.ext (sub_left_inj.mp h)
  have hdisc : ∀ z : ℂ, ∀ᶠ u in 𝓝[≠] z, u ∉ Set.range w := fun z ↦ by
    filter_upwards [char_zeros_discrete χ z] with u hu
    rintro ⟨s, rfl⟩
    apply hu
    have h := s.property.1
    rwa [sub_add_cancel]
  have hre : ∀ s, (w s).re ≤ 1 / 2 := fun s ↦ by
    have h := char_zero_re_le_one χ s.property.1
    change (s.val - 1 / 2).re ≤ 1 / 2
    rw [Complex.sub_re]
    norm_num
    linarith
  have hb : Summable b := by
    simpa using (hsum 0 le_rfl).summable
  have h0 := eq_zero_of_hasSum_exp_eq_zero w b hw hdisc hre hb hsum s₀
  have hK : K w₀ = ((∫ x, β x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [H₀]
    rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have hord : ((ord(χ, s₀.val) : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr s₀.property.1.ne'
  have hKne : K w₀ ≠ 0 := by
    rw [hK]; exact Complex.ofReal_ne_zero.mpr β.integral_pos.ne'
  exact mul_ne_zero hord (mul_ne_zero classVolume_ne_zero hKne) h0

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 2; ERRATA I401). The
all-character exterior cancellation for all tests vanishing on `C₁` is equivalent to the
fixed-character cancellation for every `χ` trivial on `τ` and every `χ⁻¹`-isotypic radial test
vanishing on `C₁` (where `S` on p. 520 may depend on `χ`), and both are equivalent to
`IsEmpty exteriorZeros(τ, α)`. -/
theorem hasSum_exteriorZeros_iff_forall_charExteriorZeros (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) (α : ℝ) :
    (∀ φ : BruhatCompactSupport C𝔽, (∀ g : C₁, φ.val g = 0) →
      HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0) ↔
      (∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
        ∀ (g : ℝ → ℂ), ContDiff ℝ (∞) g → HasCompactSupport g → g 0 = 0 →
          ∀ φ : BruhatCompactSupport C𝔽,
            (∀ x, φ.val x = (χ⁻¹ x : ℂ) * g (Real.log N(x))) →
            HasSum (fun s : charExteriorZeros(χ, α) ↦ charZeroTerm(χ, φ, s)) 0) := by
  constructor
  · intro hall χ hχ g hg hgc hg0 φ hφ
    have hvan : ∀ u : C₁, φ.val u.val = 0 := fun u ↦ by
      rw [hφ, MonoidHom.mem_ker.mp u.property, Units.val_one, NNReal.coe_one, Real.log_one,
        hg0, mul_zero]
    exact (hasSum_charExteriorZeros_iff_exteriorZeros_of_characterNormTest
      τ hτ χ hχ g hg hgc φ hφ α 0).mp (hall φ hvan)
  · intro hchar
    rw [hasSum_exteriorZeros_iff_isEmpty τ hτ α]
    constructor
    intro z
    exact (isEmpty_charExteriorZeros_of_hasSum z.val.1.val α
      (hchar z.val.1.val z.val.1.property)).false ⟨z.val.2, z.property⟩

/-- Paper: Theorem 12.5.1.1, p. 520 (Reading audit #7363, row 2; ERRATA I401). At any finite place
`v` where `χ` is unramified, every `χ⁻¹`-isotypic radial test is invariant under multiplication by
local units at `v`, justifying the choice of `S` from the ramification places of `χ`. -/
theorem characterNormTest_localUnit_invariant (χ : PontryaginDual C𝔽) (g : ℝ → ℂ)
    (φ : BruhatCompactSupport C𝔽)
    (hφ : ∀ x, φ.val x = (χ⁻¹ x : ℂ) * g (Real.log N(x)))
    (v : V) (hunr : (twist(χ, 0)).IsUnramifiedAt v) (u : (v.adicCompletionIntegers F)ˣ) (x : C𝔽) :
    let u' : (v.adicCompletion F)ˣ := Units.map (v.adicCompletionIntegers F).subtype.toMonoidHom u
    φ.val (x * finiteClass(v) u') = φ.val x := by
  intro u'
  have hnorm1 : ‖(u' : v.adicCompletion F)‖ = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mpr
      ((HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one (a := u')).mp
        ⟨u.val.property, u.inv.property⟩)
  have hNu : ideleClassNorm F (finiteClass(v) u') = 1 := by
    apply Units.ext
    apply NNReal.coe_injective
    change ((ideleClassNorm F (finiteClass(v) u') : ℝ≥0) : ℝ) = 1
    rw [ideleClassNorm_ofAdicCompletion]
    exact hnorm1
  have hχu : χ (finiteClass(v) u') = 1 := by
    have h1 := HeckeCharacter.isUnramifiedAt_iff.mp hunr u
    change (twist(χ, 0)).restrict v (u' : v.adicCompletion F) = 1 at h1
    rw [HeckeCharacter.restrict, MulChar.ofUnitHom_coe] at h1
    change (χ (finiteClass(v) u') : ℂ) * (N(finiteClass(v) u') : ℂ) ^ (0 : ℂ) = 1 at h1
    rw [Complex.cpow_zero, mul_one] at h1
    exact Subtype.ext h1
  have hNx : N(x * finiteClass(v) u') = N(x) := by
    rw [map_mul, hNu, mul_one]
  rw [hφ, hφ, hNx, map_mul, show χ⁻¹ (finiteClass(v) u') = 1 by
    change (χ (finiteClass(v) u'))⁻¹ = 1; rw [hχu, inv_one], mul_one]

end SingleCharacterEquivalence

/-! ### Part 2: Sobolev degree invariance for `s > 1` and boundary contrast at `s ≤ 1` -/

section SobolevDegree

private theorem section_basepoint (τ : ℝ≥0ˣ →ₜ* C𝔽) (hτ : RightInverse τ (ideleClassNorm F)) :
    ∃ χ : PontryaginDual C₁ → PontryaginDual C𝔽, IsSpectralBasepointChoice χ ∧
      (∀ η t, χ η (τ t) = 1) ∧
      ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) → χ (ψ.comp restriction) = ψ := by
  let n : C𝔽 →ₜ* ℝ≥0ˣ := ⟨ideleClassNorm F, (isProperMap_ideleClassNorm F).continuous⟩
  let P : C𝔽 →ₜ* C𝔽 := ContinuousMonoidHom.id C𝔽 / τ.comp n
  have hP (x : C𝔽) : P x ∈ (ideleClassNorm F).ker := by
    change ideleClassNorm F (x / τ (ideleClassNorm F x)) = 1
    rw [map_div, hτ, div_self']
  let r : C𝔽 →ₜ* C₁ := ⟨P.toMonoidHom.codRestrict _ hP, P.continuous.subtype_mk _⟩
  have hr (x : C𝔽) : (r x : C𝔽) = x / τ (ideleClassNorm F x) := rfl
  refine ⟨fun η ↦ η.comp r, fun η ↦ ?_, fun η t ↦ ?_, fun ψ hψ ↦ ?_⟩
  · ext x : 1
    change η (r (x : C𝔽)) = η x
    apply congrArg η
    apply Subtype.ext
    rw [hr, show ideleClassNorm F (x : C𝔽) = 1 from x.property, map_one, div_one]
  · change η (r (τ t)) = 1
    have : r (τ t) = 1 := Subtype.ext (by rw [hr, hτ, div_self']; rfl)
    rw [this, map_one]
  · ext x : 1
    change ψ (r x : C𝔽) = ψ x
    rw [hr, map_div, hψ, div_one]

private theorem order_ne_top (χ : PontryaginDual C𝔽) (z : ℂ) : order(χ, z) ≠ ⊤ := by
  obtain ⟨hL, heq⟩ := continuedCompletedHeckeL_spec χ
  have hfinite : order(χ, (2 : ℂ)) ≠ ⊤ := by
    intro h
    have hp : 0 < order(χ, (2 : ℂ)) := by rw [h]; exact WithTop.coe_lt_top (0 : ℤ)
    have := completedHeckeL_continuation_zeros χ _ hL heq (by norm_num : 0 < (2 : ℂ).re) hp
    norm_num at this
  exact hL.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (mem_univ _) (mem_univ z) hfinite

private theorem ord_pos_iff (χ : PontryaginDual C𝔽) (z : ℂ) :
    0 < ord(χ, z) ↔ 0 < order(χ, z) := by
  rw [MeromorphicOn.divisor_apply (continuedCompletedHeckeL_spec χ).1.meromorphicOn (mem_univ z)]
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (order_ne_top χ z)
  rw [← hk, WithTop.untop₀_coe]
  exact_mod_cast Iff.rfl

private theorem exists_zeroFree_width (χ : PontryaginDual C₁ → PontryaginDual C𝔽) {α : ℝ}
    (hα : 0 < α) :
    ∃ β, 0 < β ∧ β ≤ α ∧ ∀ η (z : ℂ), 0 < order(χ η, z) → |z.re - 1 / 2| ≠ β := by
  have hK := IsModulation.isCompact_ker (m := m𝔽) hm𝔽
  let : CompactSpace C₁ := isCompact_iff_compactSpace.mp hK
  let : LocallyCompactSpace C₁ := hK.isClosed.locallyCompactSpace
  let : SecondCountableTopology C₁ := Topology.IsInducing.subtypeVal.secondCountableTopology
  let : SecondCountableTopology Circle :=
    inferInstanceAs (SecondCountableTopology (Metric.sphere (0 : ℂ) 1))
  let : SecondCountableTopology (PontryaginDual C₁) :=
    (ContinuousMonoidHom.isEmbedding_toContinuousMap C₁ Circle).secondCountableTopology
  let : Countable (PontryaginDual C₁) := countable_of_Lindelof_of_discrete
  let zeros (η : PontryaginDual C₁) := {z : ℂ | 0 < order(χ η, z)}
  have hc (η) : (zeros η).Countable := by
    obtain ⟨hL, _⟩ := continuedCompletedHeckeL_spec (χ η)
    have hd : (zeros η)ᶜ ∈ codiscrete ℂ := by
      filter_upwards
        [hL.meromorphicOn.codiscreteWithin_setOfPred_meromorphicOrderAt_eq_zero_or_top] with z hz'
      rcases hz'.2 with h | h
      · simp [zeros, h]
      · exact (order_ne_top (χ η) z h).elim
    let : DiscreteTopology (zeros η) := isDiscrete_iff_discreteTopology.mp
      (compl_mem_codiscrete_iff.mp hd).2
    exact Set.countable_coe_iff.mp countable_of_Lindelof_of_discrete
  let S := ⋃ η, (fun z : ℂ ↦ |z.re - 1 / 2|) '' zeros η
  have hS : S.Countable := countable_iUnion fun η ↦ (hc η).image _
  obtain ⟨β, hβI, hβS⟩ : (Ioo 0 α \ S).Nonempty := by
    apply MeasureTheory.nonempty_of_measure_ne_zero (μ := MeasureTheory.volume)
    rw [MeasureTheory.measure_sdiff_null (hS.measure_zero _)]
    simp [Real.volume_Ioo, hα]
  exact ⟨β, hβI.1, hβI.2.le, fun η z hz h ↦ hβS (mem_iUnion.mpr ⟨η, z, hz, h⟩)⟩

/-- Paper: Theorem 10.3.2.1(2) and Theorem 12.5.1.1, p. 520 (Reading audit #7363, row 4; ERRATA
I353). At any positive half-width `β` whose edges carry no zeros, the trace of any nuclear
representative of convolution on the strip quotient is independent of the Sobolev order `s > 1`. -/
theorem spectralStripTrace_eq_of_one_lt (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {β s₁ s₂ : ℝ} (hβ : 0 < β)
    (hs₁ : 1 < s₁) (hs₂ : 1 < s₂)
    (hedge : ∀ χ : PontryaginDual C𝔽, (∀ t, χ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(χ, z) → |z.re - 1 / 2| ≠ β)
    (φ : BruhatCompactSupport C𝔽)
    (T₁ : nuclearEndomorphisms stripQuot(hβ.le, hs₁)) (hT₁ : T₁.val = stripConv(hβ.le, hs₁, φ))
    (T₂ : nuclearEndomorphisms stripQuot(hβ.le, hs₂)) (hT₂ : T₂.val = stripConv(hβ.le, hs₂, φ)) :
    hilbertTrace T₁ = hilbertTrace T₂ := by
  obtain ⟨χ, hχ, hχτ, -⟩ := section_basepoint τ hτ
  have ht₁ := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hβ.le hs₁ φ T₁ hT₁).2
  have ht₂ := (spectralStripConvolution_trace (F := F) (1 / 2) χ hχ hβ.le hs₂ φ T₂ hT₂).2
  let Z := {z : PontryaginDual C₁ × ℝ × ℝ // z.2.1 ∈ Icc (-β) β ∧
      0 < order(χ z.1, ((1 / 2 + z.2.1 : ℝ) : ℂ) + (z.2.2 : ℂ) * Complex.I)}
  have hfun : (fun z : Z ↦
      ((spectralStripMultiplicity β s₁ z.val.2.1
        (order(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        M(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))) =
      (fun z : Z ↦
      ((spectralStripMultiplicity β s₂ z.val.2.1
        (order(χ z.val.1, ((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I)).untop₀.toNat
          : ℕ) : ℂ) *
        M(φ, twist(χ z.val.1, (z.val.2.1 : ℂ) + (z.val.2.2 : ℂ) * Complex.I))) := by
    funext z
    have hre : ((((1 / 2 + z.val.2.1 : ℝ) : ℂ) + (z.val.2.2 : ℂ) * Complex.I).re - 1 / 2) =
        z.val.2.1 := by simp
    have hne : |z.val.2.1| ≠ β := by
      have h := hedge (χ z.val.1) (hχτ z.val.1) _ ((ord_pos_iff _ _).mpr z.property.2)
      rwa [hre] at h
    have hin : z.val.2.1 ∈ Ioo (-β) β := abs_lt.mp (lt_of_le_of_ne (abs_le.mpr z.property.1) hne)
    rw [spectralStripMultiplicity_interior hin s₁, spectralStripMultiplicity_interior hin s₂]
  rw [hfun] at ht₁
  exact ht₁.unique ht₂

/-- Paper: Theorem 12.5.1.1, pp. 519–520 (Reading audit #7363, row 4; ERRATA I353). Generalizes
`traceFormula_exteriorZeros_of_stripTrace` from Sobolev order `s = 3` (with projective kernel `hK`)
to any Sobolev order `s > 1` with bare nuclearity of the strip quotient action: the resulting
comparison is equally equivalent to exterior zero cancellation (and hence GRH). -/
theorem traceFormula_exteriorZeros_of_stripTrace_any_order (τ : ℝ≥0ˣ →ₜ* C𝔽)
    (hτ : RightInverse τ (ideleClassNorm F)) {s : ℝ} (hs : 1 < s)
    (hN : ∀ {β : ℝ} (hβ : 0 < β) (φ : BruhatCompactSupport C𝔽), (∀ g : C₁, φ.val g = 0) →
      IsNuclearOperator stripConv(hβ.le, hs, φ))
    (htrace : ∀ (φ : BruhatCompactSupport C𝔽), (∀ g : C₁, φ.val g = 0) →
      ∀ {β : ℝ} (hβ : 0 < β) (a : archTest) (b : finiteTest),
        archRestricts(φ, a) → finiteRestricts(φ, b) →
        ∀ T : nuclearEndomorphisms stripQuot(hβ.le, hs),
          T.val = stripConv(hβ.le, hs, φ) → hilbertTrace T = localTerms(φ, a, b))
    (φ : BruhatCompactSupport C𝔽) {α : ℝ} (hα : 0 < α) :
    HasSum (fun z : exteriorZeros(τ, α) ↦ zeroTerm(φ, z)) 0 := by
  obtain ⟨χ, -, -, hlift⟩ := section_basepoint τ hτ
  obtain ⟨β, hβ, hβα, hedge⟩ := exists_zeroFree_width χ hα
  have hedge' : ∀ ψ : PontryaginDual C𝔽, (∀ t, ψ (τ t) = 1) →
      ∀ z : ℂ, 0 < ord(ψ, z) → |z.re - 1 / 2| ≠ β := fun ψ hψ z hz ↦
    hedge (ψ.comp restriction) z (by rw [hlift ψ hψ]; exact (ord_pos_iff _ _).mp hz)
  have hE : IsEmpty exteriorZeros(τ, β) :=
    (spectralStripTrace_eq_localTerms_iff τ hτ hβ hs hedge' (hN hβ)).mp
      (fun φ' hφ' a b ha hb T hT ↦ htrace φ' hφ' hβ a b ha hb T hT)
  have : IsEmpty exteriorZeros(τ, α) :=
    ⟨fun z ↦ hE.false ⟨z.val, z.property.1, hβα.trans z.property.2⟩⟩
  exact hasSum_empty

/-- Paper: §1.4, p. 27, and (10.2.2.6), p. 446 (Reading audit #7363, row 4; ERRATA I353). At every
strictly interior offset `|b| < α`, the formal strip multiplicity equals the full zero order `N`
for every real Sobolev degree `s` (including `s = 0`). -/
theorem spectralStripMultiplicity_eq_of_interior {α b : ℝ} (hb : b ∈ Ioo (-α) α)
    (s₁ s₂ : ℝ) (N : ℕ) :
    spectralStripMultiplicity α s₁ b N = spectralStripMultiplicity α s₂ b N := by
  rw [spectralStripMultiplicity_interior hb s₁, spectralStripMultiplicity_interior hb s₂]

/-- Paper: §1.4, p. 27, and (10.2.2.5), p. 446 (Reading audit #7363, row 4; ERRATA I353). On the
strip boundary `|b| = α`, the formal boundary multiplicity vanishes whenever `s ≤ 1` (in particular
at `s = 0`), whereas for `1 < s` every positive-order zero retains positive boundary multiplicity. -/
theorem spectralStripMultiplicity_boundary_eq_zero_of_le_one {α s b : ℝ} (hα : 0 ≤ α)
    (hs : s ≤ 1) (hb : b = -α ∨ b = α) (N : ℕ) :
    spectralStripMultiplicity α s b N = 0 := by
  rw [spectralStripMultiplicity_boundary hα hb, spectralBoundaryMultiplicity,
    Nat.ceil_eq_zero.mpr (by linarith), min_zero]

/-- Paper: (10.2.2.5), p. 446 (Reading audit #7363, row 4; ERRATA I353). For `1 < s`, every
boundary zero of positive order has positive surviving multiplicity on the strip boundary. -/
theorem spectralStripMultiplicity_boundary_pos_of_one_lt {α s b : ℝ} (hα : 0 ≤ α)
    (hs : 1 < s) (hb : b = -α ∨ b = α) {N : ℕ} (hN : 0 < N) :
    0 < spectralStripMultiplicity α s b N := by
  rw [spectralStripMultiplicity_boundary hα hb, lt_spectralBoundaryMultiplicity]
  exact ⟨hN, by linarith⟩

end SobolevDegree

end RiemannMasullo.ReadingAudit
