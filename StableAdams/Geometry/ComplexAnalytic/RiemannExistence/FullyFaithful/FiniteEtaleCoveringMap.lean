module

public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EtaleLocalHomeomorph
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.LocallyCompact
import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite étale maps over affine complex schemes give finite covering maps

Let `f : X ⟶ Y` be a finite morphism of complex schemes with `Y` affine, for the actual analytic
point spaces `Pt` (affine charts, evaluation topology).

* `topChartHomeo`: the chart of an affine open containing every complex point is a homeomorphism.
* `finAlg`: the section map `Γ(Y, ⊤) → Γ(X, f⁻¹⊤)` as a map of complex algebras. It is finite
  (`finite_finAlg`), and `Pt.map f` is conjugate to `AffPt.comap finAlg` (`Pt_map_eq`).
* **`finite_fibre_Pt_map_of_isFinite`**: every analytic fibre is finite (no finite type needed).
* **`isClosedMap_Pt_map_of_isFinite`**: if `Y` is locally of finite type over `ℂ`, `Pt.map f` is
  closed (proper, from `isProperMap_comap`).
* **`finite_etale_isCoveringMap`**: for `Z` affine and locally of finite type over `ℂ`, and `g`
  finite and étale, `ptFunctor.map g` is a covering map with finite fibres. The local
  homeomorphism property is the existing `isLocalHomeomorph_ptFunctor_map`. Mathlib's
  `IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn` gives the evenly covered neighbourhoods.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section chart

variable {T : Scheme.{0}} (r : T ⟶ SpecC)

/-- **An affine chart containing every complex point is a homeomorphism.** -/
def topChartHomeo {U : T.Opens} (hU : IsAffineOpen U) (hall : ∀ x : Pt r, x.1 default ∈ U) :
    ChartPt r U ≃ₜ Pt r :=
  (isOpenEmbedding_chart r hU).isEmbedding.toHomeomorphOfSurjective
    fun x => (mem_range_chart r hU x).2 (hall x)

lemma topChartHomeo_apply {U : T.Opens} (hU : IsAffineOpen U) (hall : ∀ x : Pt r, x.1 default ∈ U)
    (φ : ChartPt r U) : topChartHomeo r hU hall φ = chart r hU φ := rfl

end chart

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC) (f : X ⟶ Y) (hf : f ≫ t = s)

/-- **The section map of `f` as a map of complex algebras.** -/
def finAlg :
    @AlgHom ℂ Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤) _ _ _ (secAlg t ⊤) (secAlg s (f ⁻¹ᵁ ⊤)) :=
  @AlgHom.mk ℂ Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤) _ _ _ (secAlg t ⊤) (secAlg s (f ⁻¹ᵁ ⊤))
    (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl).hom fun c => by
      have := congrArg (fun h : CommRingCat.of ℂ ⟶ Γ(X, f ⁻¹ᵁ ⊤) => h.hom c)
        (coef_comp_appLE s t f hf (le_rfl : f ⁻¹ᵁ ⊤ ≤ f ⁻¹ᵁ ⊤))
      exact this

lemma finite_finAlg [IsAffine Y] [IsFinite f] :
    (@AlgHom.toRingHom ℂ Γ(Y, ⊤) Γ(X, f ⁻¹ᵁ ⊤) _ _ _ (secAlg t ⊤) (secAlg s (f ⁻¹ᵁ ⊤))
      (finAlg s t f hf)).Finite := by
  have := Scheme.Hom.finite_appTop f
  change (f.appLE ⊤ (f ⁻¹ᵁ ⊤) le_rfl).hom.Finite
  rw [Scheme.Hom.appLE_eq_app]
  exact this

variable [IsAffine Y] [IsFinite f]

omit [IsFinite f] in
lemma Pt_map_chart (ξ : ChartPt s (f ⁻¹ᵁ ⊤)) (hW : IsAffineOpen (f ⁻¹ᵁ ⊤)) :
    Pt.map s f hf (chart s hW ξ) =
      chart t (isAffineOpen_top Y) (@AffPt.comap _ _ _ (secAlg t ⊤) _ (secAlg s (f ⁻¹ᵁ ⊤))
        (finAlg s t f hf) ξ) := by
  rw [map_chart s t f hf (isAffineOpen_top Y) hW le_rfl ξ]
  rfl

lemma isAffineOpen_preimage_top : IsAffineOpen (f ⁻¹ᵁ ⊤) := (isAffineOpen_top Y).preimage f

/-- The chart homeomorphisms of `X` and `Y`. -/
abbrev cX : ChartPt s (f ⁻¹ᵁ ⊤) ≃ₜ Pt s :=
  topChartHomeo s (isAffineOpen_preimage_top f) fun _ => trivial

/-- The chart homeomorphism of `Y`. -/
abbrev cY : ChartPt t (⊤ : Y.Opens) ≃ₜ Pt t :=
  topChartHomeo t (isAffineOpen_top Y) fun _ => trivial

/-- **`Pt.map f` is conjugate to the restriction of points along `finAlg`.** -/
lemma Pt_map_eq : Pt.map s f hf = cY t ∘
    (@AffPt.comap _ _ _ (secAlg t ⊤) _ (secAlg s (f ⁻¹ᵁ ⊤)) (finAlg s t f hf)) ∘
      (cX s f).symm := by
  funext x
  obtain ⟨ξ, rfl⟩ := (cX s f).surjective x
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
  exact Pt_map_chart s t f hf ξ (isAffineOpen_preimage_top f)

/-- **Finite morphisms have finite analytic fibres.** -/
theorem finite_fibre_Pt_map_of_isFinite (y : Pt t) : (Pt.map s f hf ⁻¹' {y}).Finite := by
  let := secAlg t ⊤
  let := secAlg s (f ⁻¹ᵁ ⊤)
  rw [Pt_map_eq s t f hf, Set.preimage_comp, Set.preimage_comp]
  have hy : (cY t) ⁻¹' {y} = {(cY t).symm y} := by
    ext ξ
    simp [Homeomorph.eq_symm_apply]
  rw [hy]
  have := finite_fibre (finite_finAlg s t f hf) ((cY t).symm y)
  exact this.preimage (cX s f).symm.injective.injOn

/-- **Finite morphisms to affine complex schemes locally of finite type are closed on analytic
points.** -/
theorem isClosedMap_Pt_map_of_isFinite [LocallyOfFiniteType t] : IsClosedMap (Pt.map s f hf) := by
  let := secAlg t ⊤
  let := secAlg s (f ⁻¹ᵁ ⊤)
  have : LocallyCompactSpace (ChartPt t (⊤ : Y.Opens)) := locallyCompact_chartPt t (isAffineOpen_top Y)
  have : T2Space (ChartPt t (⊤ : Y.Opens)) := AffPt.isEmbedding_eval.t2Space
  rw [Pt_map_eq s t f hf]
  exact (cY t).isClosedMap.comp ((isClosedMap_comap (finite_finAlg s t f hf)).comp
    (cX s f).symm.isClosedMap)

end Artin

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType

namespace Artin

/-- **Finite étale maps over affine complex schemes locally of finite type are finite covering
maps of the analytic point spaces.** -/
theorem finite_etale_isCoveringMap (Z W : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    (g : W ⟶ Z) [AlgebraicGeometry.IsFinite g.left] [Etale g.left] :
    IsCoveringMap (ptFunctor.map g) ∧ ∀ z : ptFunctor.obj Z, ((ptFunctor.map g) ⁻¹' {z}).Finite := by
  have hfin : ∀ z : ptFunctor.obj Z, ((ptFunctor.map g) ⁻¹' {z}).Finite :=
    finite_fibre_Pt_map_of_isFinite W.hom Z.hom g.left (Over.w g)
  refine ⟨?_, hfin⟩
  have : IsAffine W.left := isAffine_of_isAffineHom g.left
  have : IsSeparated W.hom := inferInstance
  have : T2Space (Pt W.hom) := t2Space_Pt W.hom
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  exact (isClosedMap_Pt_map_of_isFinite W.hom Z.hom g.left (Over.w g)).isCoveringMapOn_of_isLocalHomeomorphOn
    (fun z _ => hfin z) (isLocalHomeomorph_ptFunctor_map g).isLocalHomeomorphOn

end Artin

end StableAdams.EtaleHomotopyType
