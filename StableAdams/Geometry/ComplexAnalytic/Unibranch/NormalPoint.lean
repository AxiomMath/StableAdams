module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalUnibranch
public import StableAdams.Geometry.ComplexAnalytic.Unibranch.GermTensorIdempotent
public import StableAdams.Geometry.ComplexAnalytic.FiniteMap.SheetPolynomial
public import StableAdams.Analysis.Complex.Polydisc.Osgood
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.GenericCoordinates
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.Openness
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.NoetherNormalizationSheets
import StableAdams.Geometry.ComplexAnalytic.Unibranch.SheetPolynomial
import StableAdams.Geometry.ComplexAnalytic.Unibranch.SheetAccumulation
import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.NormalModel
import StableAdams.AlgebraicGeometry.Analytification.EuclideanChart
import StableAdams.AlgebraicGeometry.Analytification.ZariskiDense
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal points are analytically unibranch, given analytic normality

**`normalUnibranch_of_analyticIdem`**: `SeriesAnalytic` (the convergent-series interface, supplied
by the Hironaka analytic port) and `AnalyticIdem` (idempotents of `(B ⊗_P 𝒪_{y₀})[1/r]` are
integral) imply the unchanged predicate `Artin.NormalUnibranch`.

The sheet argument. Take a Noether normalization `g : P = ℂ[x₀, …, xₙ] → B`, `π = coordPt g`, the
sheet data `c, μ, D` of `exists_sheet_data`, and generic coordinates `Φ` for `Z = {D = 0}`.
Separate `x` from the rest of its fibre by disjoint opens `Oₓ ⊆ U` and `O'`. Take a polydisc `W`
around `y₀ = π x`, small enough that `π⁻¹ W ⊆ Oₓ ∪ O'`. Put `V = π⁻¹ W ∩ Oₓ`.

Suppose `V ∩ {h ≠ 0}` splits along opens `u`, `v`. Then `A = Oₓ ∩ π⁻¹(W ∖ Z) ∩ u` and
`A' = Oₓ ∩ π⁻¹(W ∖ Z) ∩ v` are nonempty (Zariski density), disjoint and open, and they cover
`Oₓ ∩ π⁻¹(W ∖ Z)`. The sheet polynomials `Q₁`, `Q₂`, `Q₃` of `A`, `A'`, `O'` are monic over the
analytic functions at `y₀`, and `Q₁ Q₂ Q₃ = μ` as germs. With `ρ = Res(Q₁, Q₂Q₃)`, the Bezout
identity `Q₁ α + Q₂Q₃ β = ρ` gives `s = (Q₂Q₃β)(c ⊗ 1) ∈ B ⊗_P 𝒪_{y₀}` with `s² = ρ s`.
`AnalyticIdem` gives `e` with `ρ e = s`. The evaluation of `e` near `x` is continuous at `x`, but
it is `1` on `A` and `0` on `A'`, and both accumulate at `x` (`exists_mem_near`).
-/

noncomputable section

open Filter Topology Polynomial Set Function TensorProduct StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

open SCV

section evalPoly

variable {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B]

/-- **Evaluating polynomials over analytic functions at `c ⊗ 1` near `x`.** -/
theorem evalGerm_eval₂ (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) {y₀ : Fin n → ℂ} {x : AffPt B}
    (hx : coordPt g x = y₀) (b : B) (q : (anFun y₀)[X]) :
    letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    evalGerm g hx (eval₂RingHom
      ((Algebra.TensorProduct.includeRight : anGermAt y₀ →ₐ[MvPolynomial (Fin n) ℂ]
        B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀).toRingHom.comp (germHom y₀))
      (b ⊗ₜ[MvPolynomial (Fin n) ℂ] (1 : anGermAt y₀)) q) =
      ((fun z : AffPt B => (q.map (evalFun y₀ (coordPt g z))).eval (z b) : AffPt B → ℂ) :
        Germ (𝓝 x) ℂ) := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  let φ₁ : (anFun y₀)[X] →+* Germ (𝓝 x) ℂ := (evalGerm g hx).comp (eval₂RingHom
      ((Algebra.TensorProduct.includeRight : anGermAt y₀ →ₐ[MvPolynomial (Fin n) ℂ]
        B ⊗[MvPolynomial (Fin n) ℂ] anGermAt y₀).toRingHom.comp (germHom y₀))
      (b ⊗ₜ[MvPolynomial (Fin n) ℂ] (1 : anGermAt y₀)))
  let φ₂ : (anFun y₀)[X] →+* Germ (𝓝 x) ℂ := (Germ.coeRingHom (𝓝 x)).comp
    (RingHom.pi fun z : AffPt B => (evalRingHom (z b)).comp (mapRingHom (evalFun y₀ (coordPt g z))))
  have hφ : φ₁ = φ₂ := by
    refine Polynomial.ringHom_ext (fun f => ?_) ?_
    · have e1 : φ₁ (C f) = evalGerm g hx ((1 : B) ⊗ₜ[MvPolynomial (Fin n) ℂ] germHom y₀ f) := by
        simp only [φ₁, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
      rw [e1, evalGerm_tmul, map_one, one_mul]
      refine Germ.coe_eq.2 ?_
      have h1 : anGermAt.rep (germHom y₀ f) =ᶠ[𝓝 y₀] (f : (Fin n → ℂ) → ℂ) :=
        Germ.coe_eq.1 ((anGermAt.rep_germ (germHom y₀ f)).trans rfl)
      filter_upwards [(tendsto_coordPt g hx).eventually h1] with z hz
      show _ = ((C f).map (evalFun y₀ (coordPt g z))).eval (z b)
      rw [Polynomial.map_C, eval_C]
      exact hz
    · have e1 : φ₁ X = evalGerm g hx (b ⊗ₜ[MvPolynomial (Fin n) ℂ] (1 : anGermAt y₀)) := by
        simp only [φ₁, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rw [e1, evalGerm_tmul, map_one, mul_one]
      refine Germ.coe_eq.2 (Eventually.of_forall fun z => ?_)
      show z b = ((X : (anFun y₀)[X]).map (evalFun y₀ (coordPt g z))).eval (z b)
      rw [Polynomial.map_X, eval_X]
  exact congrArg (fun φ : (anFun y₀)[X] →+* Germ (𝓝 x) ℂ => φ q) hφ

end evalPoly

variable {m : ℕ} {E : Type*} {π : E → Fin m → ℂ}

open Classical in
/-- Sheet polynomials vanish at their own points. -/
lemma sheetPoly_eval_self (hfin : ∀ y, (π ⁻¹' {y}).Finite) (c : E → ℂ) {A : Set E} {z : E}
    (hz : z ∈ A) : (sheetPoly hfin c A (π z)).eval (c z) = 0 := by
  unfold sheetPoly
  rw [eval_prod]
  refine Finset.prod_eq_zero (i := z) ?_ (by simp)
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]
  exact ⟨Set.mem_singleton _, hz⟩

/-- `(1 : B) ⊗ polyAt q = g q ⊗ 1`. -/
lemma one_tmul_polyAt {n : ℕ} {B : Type} [CommRing B] [Algebra ℂ B]
    (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] B) (y₀ : Fin n → ℂ) (q : MvPolynomial (Fin n) ℂ) :
    letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
    letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
    (1 : B) ⊗ₜ[MvPolynomial (Fin n) ℂ] polyAt y₀ q = g q ⊗ₜ[MvPolynomial (Fin n) ℂ] (1 : anGermAt y₀) := by
  letI : Algebra (MvPolynomial (Fin n) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin n) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  have h1 : polyAt y₀ q = q • (1 : anGermAt y₀) := by rw [Algebra.smul_def, mul_one]; rfl
  have h2 : g q = q • (1 : B) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [h1, h2, TensorProduct.smul_tmul]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
open Classical in
/-- **Normal points are analytically unibranch, given analytic normality and the convergent-series
interface.** -/
theorem normalUnibranch_of_analyticIdem (hSA : SeriesAnalytic) (hAI : AnalyticIdem) :
    Artin.NormalUnibranch := by
  intro B _ _ _ _ _ h hh x hxh U hU
  obtain ⟨s, g, hg, hgf⟩ := exists_finite_inj_algHom_of_fg ℂ B
  obtain _ | n := s
  · obtain ⟨cB, μ, D, hμ, hD, hμc, -, hsep, hroot, hinj, hhD⟩ := exists_sheet_data g hg hgf hh
    exact absurd (MvPolynomial.funext fun y => by
      rw [Subsingleton.elim y (coordPt g x), hhD x hxh, map_zero]) hD
  obtain ⟨cB, μ, D, hμ, hD, hμc, -, hsep, hroot, hinj, hhD⟩ := exists_sheet_data g hg hgf hh
  set π : AffPt B → Fin (n + 1) → ℂ := coordPt g with hπdef
  set cf : AffPt B → ℂ := fun z => z cB with hcfdef
  set Z : Set (Fin (n + 1) → ℂ) := {y | MvPolynomial.eval y D = 0} with hZdef
  haveI : T2Space (AffPt B) := (Artin.locallyCompact_t2_affPt B).1
  haveI : T2Space (AffPt (MvPolynomial (Fin (n + 1)) ℂ)) := (Artin.locallyCompact_t2_affPt (MvPolynomial (Fin (n + 1)) ℂ)).1
  haveI : LocallyCompactSpace (AffPt (MvPolynomial (Fin (n + 1)) ℂ)) := (Artin.locallyCompact_t2_affPt (MvPolynomial (Fin (n + 1)) ℂ)).2
  have hπp : IsProperMap π :=
    (Artin.polyPtHomeo (n + 1)).isProperMap.comp (Artin.isProperMap_comap (φ := g) hgf)
  have hπc : IsClosedMap π := hπp.isClosedMap
  have hπcont : Continuous π := continuous_coordPt g
  have hcc : Continuous cf := AffPt.continuous_apply cB
  have hπe : ∀ z, π z = Artin.polyPtHomeo (n + 1) (AffPt.comap g z) := fun z => rfl
  have hfin : ∀ y, (π ⁻¹' {y}).Finite := fun y =>
    (Artin.finite_fibre (φ := g) hgf ((Artin.polyPtHomeo (n + 1)).symm y)).subset fun z hz => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz ⊢
      rw [← hz, hπe, Homeomorph.symm_apply_apply]
  have hmon : ∀ y, (fibPoly μ y).Monic := fun y => hμ.map _
  have hdeg : ∀ y, (fibPoly μ y).natDegree = μ.natDegree := fun y => hμ.natDegree_map _
  have hF := fibPoly_eval_analytic μ
  have hZ : IsClosed Z := isClosed_eq (MvPolynomial.continuous_eval D) continuous_const
  obtain ⟨Φ, hΦ⟩ := exists_linear_coords hD
  have hsl : LinSlices Φ Z := hΦ
  set y₀ := π x with hy₀def
  -- separate `x` from the rest of its fibre
  obtain ⟨u₁, O', hu₁, hO', hxu₁, hFO', hu₁O'⟩ := SeparatedNhds.of_finite (Set.finite_singleton x)
    ((hfin y₀).sdiff (s := π ⁻¹' {y₀}) (t := {x}))
    (Set.disjoint_singleton_left.2 fun h => h.2 rfl)
  obtain ⟨U₀, hU₀U, hU₀o, hxU₀⟩ := mem_nhds_iff.1 hU
  set Ox := u₁ ∩ U₀ with hOxdef
  have hOx : IsOpen Ox := hu₁.inter hU₀o
  have hxOx : x ∈ Ox := ⟨hxu₁ rfl, hxU₀⟩
  have hdisj : Disjoint Ox O' := hu₁O'.mono_left inter_subset_left
  have hfib : Ox ∩ π ⁻¹' {y₀} ⊆ {x} := by
    rintro z ⟨hzO, hzF⟩
    by_contra hzx
    exact Set.disjoint_left.1 hdisj hzO (hFO' ⟨hzF, hzx⟩)
  -- the polydisc
  have hK : IsClosed (π '' (Ox ∪ O')ᶜ) := hπc _ (hOx.union hO').isClosed_compl
  have hy₀K : y₀ ∉ π '' (Ox ∪ O')ᶜ := by
    rintro ⟨z, hzK, hz⟩
    apply hzK
    by_cases hzx : z = x
    · exact Or.inl (hzx ▸ hxOx)
    · exact Or.inr (hFO' ⟨hz, hzx⟩)
  set L := toCLE Φ with hLdef
  set a := L.symm y₀ with hadef
  have hM : L ⁻¹' (π '' (Ox ∪ O')ᶜ)ᶜ ∈ 𝓝 a := by
    refine L.continuous.continuousAt.preimage_mem_nhds ?_
    rw [hadef, L.apply_symm_apply]
    exact hK.isOpen_compl.mem_nhds hy₀K
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  set r : Fin (n + 1) → ℝ := fun _ => ε with hrdef
  have hr : ∀ i, 0 < r i := fun _ => hε
  have hpo : IsOpen (opoly a r) := by
    have : opoly a r = ⋂ i, {z : Fin (n + 1) → ℂ | ‖z i - a i‖ < r i} := by
      ext z; simp [opoly]
    rw [this]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hopoly : opoly a r ⊆ Metric.ball a ε := by
    intro z hz
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i; rw [dist_eq_norm]; exact hz i
  set W := L '' opoly a r with hWdef
  have hW : IsOpen W := L.toHomeomorph.isOpenMap _ hpo
  have hy₀W : y₀ ∈ W := ⟨a, fun i => by simp [hrdef, hε], L.apply_symm_apply y₀⟩
  have hcov : π ⁻¹' W ⊆ Ox ∪ O' := by
    rintro z ⟨w, hw, hwz⟩
    by_contra hzc
    exact hεM (hopoly hw) ⟨z, hzc, by rw [← hwz]⟩
  set Y := W \ Z with hYdef
  have hY : IsPreconnected Y := isPreconnected_image_opoly_diff Φ hZ hsl a r hr
  have hYo : IsOpen Y := hW.sdiff hZ
  have hπY : IsOpen (π ⁻¹' Y) := hYo.preimage hπcont
  set V := π ⁻¹' W ∩ Ox with hVdef
  have hVo : IsOpen V := (hW.preimage hπcont).inter hOx
  refine ⟨V, hVo.mem_nhds ⟨hy₀W, hxOx⟩, fun z hz => hU₀U hz.2.2, ?_⟩
  -- suppose `V ∩ {h ≠ 0}` splits
  intro u v hu hv hSuv ⟨z₁, hz₁S, hz₁u⟩ ⟨z₂, hz₂S, hz₂v⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hho : IsOpen {y : AffPt B | y h ≠ 0} := isOpen_ne_fun (AffPt.continuous_apply h) continuous_const
  have hhY : ∀ z, π z ∈ Y → z h ≠ 0 := fun z hz h0 => hz.2 (hhD z h0)
  have hOYS : ∀ z ∈ Ox ∩ π ⁻¹' Y, z ∈ V ∩ {y | y h ≠ 0} := fun z hz =>
    ⟨⟨hz.2.1, hz.1⟩, hhY z hz.2⟩
  set A := Ox ∩ π ⁻¹' Y ∩ u with hAdef
  set A' := Ox ∩ π ⁻¹' Y ∩ v with hA'def
  have hAo : IsOpen A := (hOx.inter hπY).inter hu
  have hA'o : IsOpen A' := (hOx.inter hπY).inter hv
  have hAA' : Disjoint A A' := Set.disjoint_left.2 fun z hzA hzA' =>
    (Set.eq_empty_iff_forall_notMem.1 hne) z ⟨hOYS z hzA.1, hzA.2, hzA'.2⟩
  have hcovA : Ox ∩ π ⁻¹' Y ⊆ A ∪ A' := fun z hz =>
    (hSuv (hOYS z hz)).imp (fun h => ⟨hz, h⟩) (fun h => ⟨hz, h⟩)
  have hdense := Artin.dense_ne_zero (B := B) (h := g D) ((map_ne_zero_iff _ hg).2 hD)
  have hne_of : ∀ w : Set (AffPt B), IsOpen w → (V ∩ {y | y h ≠ 0} ∩ w).Nonempty →
      (Ox ∩ π ⁻¹' Y ∩ w).Nonempty := by
    intro w hw hne'
    obtain ⟨z, hz, hzD⟩ := hdense.inter_open_nonempty _ ((hVo.inter hho).inter hw) hne'
    refine ⟨z, ⟨hz.1.1.2, hz.1.1.1, fun hzZ => hzD ?_⟩, hz.2⟩
    have : MvPolynomial.eval (coordPt g z) D = 0 := hzZ
    rwa [eval_coordPt] at this
  have hAne : A.Nonempty := hne_of u hu ⟨z₁, hz₁S, hz₁u⟩
  have hA'ne : A'.Nonempty := hne_of v hv ⟨z₂, hz₂S, hz₂v⟩
  have h13 : Disjoint A O' := hdisj.mono_left fun z hz => hz.1.1
  have h23 : Disjoint A' O' := hdisj.mono_left fun z hz => hz.1.1
  have hcov3 : ∀ y ∈ Y, π ⁻¹' {y} ⊆ A ∪ A' ∪ O' := by
    intro y hy z hz
    have hzy : π z = y := hz
    have hzW : z ∈ π ⁻¹' W := by rw [Set.mem_preimage, hzy]; exact hy.1
    rcases hcov hzW with h' | h'
    · have : z ∈ Ox ∩ π ⁻¹' Y := ⟨h', by rw [Set.mem_preimage, hzy]; exact hy⟩
      exact Or.inl (hcovA this)
    · exact Or.inr h'
  -- the three sheet polynomials
  obtain ⟨Q₁, hQ₁m, -, hQ₁⟩ := exists_sheet_anFun_poly hSA hπc hπp hcc hfin hmon hdeg hF hZ hsep
    hroot hinj Φ hsl hW hy₀W hY hAo (hA'o.union hO') (Set.disjoint_union_right.2 ⟨hAA', h13⟩)
    (fun y hy z hz => by
      rcases hcov3 y hy hz with (h' | h') | h'
      exacts [Or.inl h', Or.inr (Or.inl h'), Or.inr (Or.inr h')])
  obtain ⟨Q₂, hQ₂m, -, hQ₂⟩ := exists_sheet_anFun_poly hSA hπc hπp hcc hfin hmon hdeg hF hZ hsep
    hroot hinj Φ hsl hW hy₀W hY hA'o (hAo.union hO') (Set.disjoint_union_right.2 ⟨hAA'.symm, h23⟩)
    (fun y hy z hz => by
      rcases hcov3 y hy hz with (h' | h') | h'
      exacts [Or.inr (Or.inl h'), Or.inl h', Or.inr (Or.inr h')])
  obtain ⟨Q₃, hQ₃m, -, hQ₃⟩ := exists_sheet_anFun_poly hSA hπc hπp hcc hfin hmon hdeg hF hZ hsep
    hroot hinj Φ hsl hW hy₀W hY hO' (hAo.union hA'o)
    (Set.disjoint_union_right.2 ⟨h13.symm, h23.symm⟩)
    (fun y hy z hz => by
      rcases hcov3 y hy hz with (h' | h') | h'
      exacts [Or.inr (Or.inl h'), Or.inr (Or.inr h'), Or.inl h'])
  have hprodY : ∀ y ∈ Y, sheetPoly hfin cf A y * (sheetPoly hfin cf A' y * sheetPoly hfin cf O' y) =
      fibPoly μ y := fun y hy => by
    rw [← mul_assoc]
    exact sheetPoly_mul_mul hfin hmon (hsep y hy.2) (hinj y hy.2) (hroot y hy.2) hAA' h13 h23
      (hcov3 y hy)
  -- the product identity, as germs
  have hprod : (Q₁ * (Q₂ * Q₃) - μ.map (polyFun y₀)).map (germHom y₀) = 0 := by
    refine Polynomial.ext fun k => ?_
    rw [coeff_map, coeff_zero]
    refine germHom_eq_zero_of_vanish Φ hsl hW hy₀W _ fun y hy => ?_
    have h1 : (Q₁ * (Q₂ * Q₃) - μ.map (polyFun y₀)).map (evalFun y₀ y) = 0 := by
      have hc : (evalFun y₀ y).comp (polyFun y₀) = MvPolynomial.eval y :=
        RingHom.ext fun q => evalFun_polyFun y₀ y q
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hQ₁ y hy, hQ₂ y hy, hQ₃ y hy,
        Polynomial.map_map, hc, hprodY y hy, sub_eq_zero]
      rfl
    have := congrArg (fun q => q.coeff k) h1
    simp only [coeff_map, coeff_zero] at this
    exact this
  -- the resultant
  have hdeg1 : Q₁.natDegree ≠ 0 := by
    obtain ⟨a₁, ha₁⟩ := hAne
    have hy : π a₁ ∈ Y := (ha₁.1).2
    intro h0
    have h2 := sheetPoly_eval_self hfin cf ha₁
    rw [← hQ₁ (π a₁) hy, eq_one_of_monic_natDegree_zero hQ₁m h0, Polynomial.map_one, eval_one] at h2
    exact one_ne_zero h2
  obtain ⟨α, β, -, -, hαβ⟩ := exists_mul_add_mul_eq_C_resultant Q₁ (Q₂ * Q₃) le_rfl le_rfl
    (Or.inl hdeg1)
  set ρ := Q₁.resultant (Q₂ * Q₃) with hρdef
  have hρy : ∀ y ∈ Y, evalFun y₀ y ρ ≠ 0 := by
    intro y hy
    have h1 : (Q₁.map (evalFun y₀ y)).resultant ((Q₂ * Q₃).map (evalFun y₀ y)) = evalFun y₀ y ρ := by
      rw [hQ₁m.natDegree_map, (hQ₂m.mul hQ₃m).natDegree_map, resultant_map_map]
    rw [← h1, Polynomial.map_mul, hQ₁ y hy, hQ₂ y hy, hQ₃ y hy]
    have hsp : (sheetPoly hfin cf A y * (sheetPoly hfin cf A' y * sheetPoly hfin cf O' y)).Separable := by
      rw [hprodY y hy]; exact hsep y hy.2
    exact ((isUnit_resultant_iff_isCoprime (sheetPoly_monic hfin A y)).2 hsp.isCoprime).ne_zero
  have hρ0 : germHom y₀ ρ ≠ 0 := by
    intro h0
    rw [germHom_eq_zero_iff] at h0
    obtain ⟨y, hyY, hy0⟩ := (nhdsWithin_diff_neBot_lin Φ hW hsl hy₀W).nonempty_of_mem
      (inter_mem_nhdsWithin Y h0)
    exact hρy y hyY hy0
  -- pointwise Bezout
  have hpt : ∀ z, π z ∈ Y →
      (sheetPoly hfin cf A (π z)).eval (z cB) * (α.map (evalFun y₀ (π z))).eval (z cB) +
        (sheetPoly hfin cf A' (π z)).eval (z cB) * (sheetPoly hfin cf O' (π z)).eval (z cB) *
          (β.map (evalFun y₀ (π z))).eval (z cB) = evalFun y₀ (π z) ρ := by
    intro z hz
    have := congrArg (fun q => (q.map (evalFun y₀ (π z))).eval (z cB)) hαβ
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, Polynomial.map_C, eval_C,
      hQ₁ _ hz, hQ₂ _ hz, hQ₃ _ hz] at this
    exact this
  -- the element `s = (Q₂ Q₃ β)(c ⊗ 1)` of `B ⊗_P 𝒪_{y₀}`
  letI : Algebra (MvPolynomial (Fin (n + 1)) ℂ) B := g.toRingHom.toAlgebra
  letI : Algebra (MvPolynomial (Fin (n + 1)) ℂ) (anGermAt y₀) := (polyAt y₀).toRingHom.toAlgebra
  have hx : coordPt g x = y₀ := rfl
  set ev : (anFun y₀)[X] →+* B ⊗[MvPolynomial (Fin (n + 1)) ℂ] anGermAt y₀ := eval₂RingHom
      ((Algebra.TensorProduct.includeRight : anGermAt y₀ →ₐ[MvPolynomial (Fin (n + 1)) ℂ]
        B ⊗[MvPolynomial (Fin (n + 1)) ℂ] anGermAt y₀).toRingHom.comp (germHom y₀))
      (cB ⊗ₜ[MvPolynomial (Fin (n + 1)) ℂ] (1 : anGermAt y₀)) with hevdef
  have hevC : ∀ f, ev (C f) = (1 : B) ⊗ₜ[MvPolynomial (Fin (n + 1)) ℂ] germHom y₀ f := fun f => by
    simp only [hevdef, coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
  have hμ0 : ev (μ.map (polyFun y₀)) = 0 := by
    have hcomp : (((Algebra.TensorProduct.includeRight :
        anGermAt y₀ →ₐ[MvPolynomial (Fin (n + 1)) ℂ]
          B ⊗[MvPolynomial (Fin (n + 1)) ℂ] anGermAt y₀).toRingHom.comp (germHom y₀)).comp
          (polyFun y₀)) =
        (Algebra.TensorProduct.includeLeftRingHom :
          B →+* B ⊗[MvPolynomial (Fin (n + 1)) ℂ] anGermAt y₀).comp g.toRingHom :=
      RingHom.ext fun q => by
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
        exact one_tmul_polyAt g y₀ q
    simp only [hevdef, coe_eval₂RingHom]
    rw [eval₂_map, hcomp]
    have hc1 : cB ⊗ₜ[MvPolynomial (Fin (n + 1)) ℂ] (1 : anGermAt y₀) =
        (Algebra.TensorProduct.includeLeftRingHom :
          B →+* B ⊗[MvPolynomial (Fin (n + 1)) ℂ] anGermAt y₀) cB := rfl
    have h0 : eval₂ g.toRingHom cB μ = 0 := by rw [← eval_map]; exact hμc
    rw [hc1, ← hom_eval₂, h0, map_zero]
  have hQQ : ev Q₁ * ev (Q₂ * Q₃) = 0 := by
    have hpq := hprod
    rw [Polynomial.map_sub, sub_eq_zero] at hpq
    have : ev (Q₁ * (Q₂ * Q₃)) = ev (μ.map (polyFun y₀)) := by
      simp only [hevdef, coe_eval₂RingHom]
      rw [← eval₂_map (p := Q₁ * (Q₂ * Q₃)), ← eval₂_map (p := μ.map (polyFun y₀)), hpq]
    rw [← map_mul, this, hμ0]
  have hbez : ev Q₁ * ev α + ev (Q₂ * Q₃) * ev β =
      (1 : B) ⊗ₜ[MvPolynomial (Fin (n + 1)) ℂ] germHom y₀ ρ := by
    rw [← hevC, ← map_mul, ← map_mul, ← map_add, hαβ]
  have hS : (ev (Q₂ * Q₃) * ev β) * (ev (Q₂ * Q₃) * ev β) =
      ((1 : B) ⊗ₜ[MvPolynomial (Fin (n + 1)) ℂ] germHom y₀ ρ) * (ev (Q₂ * Q₃) * ev β) := by
    rw [← hbez]
    linear_combination (-(ev α * ev β)) * hQQ
  obtain ⟨e, he⟩ := hAI (n + 1) B g hg hgf y₀ (germHom y₀ ρ) hρ0 (ev (Q₂ * Q₃) * ev β) hS
  -- evaluation near `x`
  obtain ⟨fe, hfec, hfe⟩ := evalGerm_mem_contGerm g hx e
  have hEq : evalGerm g hx (ev (C ρ)) * evalGerm g hx e = evalGerm g hx (ev (Q₂ * Q₃ * β)) := by
    rw [← map_mul, hevC, map_mul ev (Q₂ * Q₃) β, he]
  rw [hevdef, evalGerm_eval₂, evalGerm_eval₂, ← hfe, ← Germ.coe_mul, ← hπdef] at hEq
  have hev := Germ.coe_eq.1 hEq
  have hball := hfec (Metric.ball_mem_nhds (fe x) (by norm_num : (0 : ℝ) < 1 / 2))
  have hN := Filter.inter_mem hev hball
  -- both parts accumulate at `x`
  have hΩ : ∀ M ∈ 𝓝 y₀, (M ∩ Y ∩ Set.univ).Nonempty := fun M hM => by
    obtain ⟨y, hyY, hyM⟩ := (nhdsWithin_diff_neBot_lin Φ hW hsl hy₀W).nonempty_of_mem
      (inter_mem_nhdsWithin Y hM)
    exact ⟨y, ⟨hyM, hyY⟩, trivial⟩
  have hopen : ∀ A₀ : Set (AffPt B), A₀ ⊆ Ox ∩ π ⁻¹' Y →
      ∀ z ∈ A₀, ∀ N ∈ 𝓝 z, ∀ᶠ y in 𝓝 (π z), ∃ w ∈ N, π w = y := fun A₀ hA₀ z hz N hN =>
    eventually_exists_mem_preimage hπc hcc hfin hF hZ hsep hroot hinj (hA₀ hz).2.2 hN
  have himgA : Y ⊆ π '' A := (image_eq_of_clopen hπc hY sdiff_subset hO' hdisj hcov hA'o hAA'
    (fun z hz => hz.1) hcovA hAne (hopen A fun z hz => hz.1) hAo).symm.subset
  have himgA' : Y ⊆ π '' A' := (image_eq_of_clopen hπc hY sdiff_subset hO' hdisj hcov hAo
    hAA'.symm (fun z hz => hz.1) (fun z hz => (hcovA hz).symm) hA'ne
    (hopen A' fun z hz => hz.1) hA'o).symm.subset
  obtain ⟨a₁, ⟨ha₁A, h1, hd1⟩, -⟩ :=
    exists_mem_near (A := A) hπc hO' hdisj hcov hfib hy₀W (fun z hz => hz.1.1) himgA hΩ hN
  obtain ⟨a₂, ⟨ha₂A, h2, hd2⟩, -⟩ :=
    exists_mem_near (A := A') hπc hO' hdisj hcov hfib hy₀W (fun z hz => hz.1.1) himgA' hΩ hN
  have hy₁ : π a₁ ∈ Y := ha₁A.1.2
  have hy₂ : π a₂ ∈ Y := ha₂A.1.2
  simp only [Set.mem_ofPred_eq, Pi.mul_apply, Polynomial.map_C, eval_C, Polynomial.map_mul,
    eval_mul] at h1 h2
  rw [hQ₂ _ hy₁, hQ₃ _ hy₁] at h1
  rw [hQ₂ _ hy₂, hQ₃ _ hy₂] at h2
  have hb1 := hpt a₁ hy₁
  have hz1 : (sheetPoly hfin cf A (π a₁)).eval (a₁ cB) = 0 := sheetPoly_eval_self hfin cf ha₁A
  have hz2 : (sheetPoly hfin cf A' (π a₂)).eval (a₂ cB) = 0 := sheetPoly_eval_self hfin cf ha₂A
  rw [hz1, zero_mul, zero_add] at hb1
  rw [hb1] at h1
  rw [hz2, zero_mul, zero_mul] at h2
  have hfe1 : fe a₁ = 1 := mul_left_cancel₀ (hρy _ hy₁) (h1.trans (mul_one _).symm)
  have hfe2 : fe a₂ = 0 := (mul_eq_zero.1 h2).resolve_left (hρy _ hy₂)
  rw [Set.mem_preimage, Metric.mem_ball, hfe1] at hd1
  rw [Set.mem_preimage, Metric.mem_ball, hfe2] at hd2
  have htri := dist_triangle_right (1 : ℂ) 0 (fe x)
  rw [dist_eq_norm, sub_zero, norm_one] at htri
  linarith

end AnalyticLocal

end StableAdams.EtaleHomotopyType
