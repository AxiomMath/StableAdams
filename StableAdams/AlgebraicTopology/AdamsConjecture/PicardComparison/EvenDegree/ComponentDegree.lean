module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.EvenDegree.TupleTensorDegree
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite SSet MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.RelNerve StableAdams.PicardGammaSpace
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.PicardCore StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev CoreProjection (p : ℕ) := InvertiblePresentation.coreProjection (pres p)
private abbrev CoreLeft (p : ℕ) := InvertiblePresentation.core_left (pres p) (pres_monoidal p)
private abbrev CoreMonoidal (p : ℕ) := InvertiblePresentation.core_monoidal (pres p) (pres_monoidal p)
private abbrev PicProjection (p : ℕ) := InvertiblePresentation.projection (pres p) (pres_monoidal p)
private abbrev PicLeft (p : ℕ) := (InvertiblePresentation.properties (pres p) (pres_monoidal p)).1

private theorem componentDegree_of_inclusionClass (p : ℕ) [Fact p.Prime]
    (a : PresMon p) (A : CofSp) (hA : IsPicSpectrum p A)
    (h : InvertibleGroupLike.inclusionHom (CoreProjection p) (CoreLeft p) (CoreMonoidal p) a = cls p A) :
    componentDegree p (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p) a) =
      ULift.up (Multiplicative.ofAdd (picSetDegree p (picMk p ⟨A, hA⟩))) := by
  let C := picMk p ⟨A, hA⟩
  have he : picPresEquiv p C = a := by
    apply (presUnitsEquiv p).injective
    change (presUnitsEquiv p) ((presUnitsEquiv p).symm (picUnitsEquiv p C)) = (presUnitsEquiv p) a
    rw [MulEquiv.apply_symm_apply]
    apply Units.ext
    change (toUnits p C : CompMon p) =
      (InvertibleGroupLike.unitsEquiv (CoreProjection p) (CoreLeft p) (CoreMonoidal p) a).val
    exact (toUnits_mk p ⟨A, hA⟩).trans
      (((InvertibleGroupLike.unitsEquiv_val (CoreProjection p) (CoreLeft p) (CoreMonoidal p) a).trans h).symm)
  have hg : picGammaEquiv p C = PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p) a :=
    congrArg (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)) he
  exact (congrArg (componentDegree p) hg).symm.trans (componentDegree_class p C)

theorem retainedFamily_componentDegree (p : ℕ) [Fact p.Prime] {n : ℕ}
    (z : InvertibleComponents.vertex (PicProjection p) n) (A : SObj CofSp n)
    (hz : (InvertiblePresentation.inclusion (pres p) (pres_monoidal p)).app (op ⦋0⦌) z.val =
      (fv n (lvn p n A)).val)
    (f : FinPt.of n ⟶ FinPt.of 1)
    (hA : IsPicSpectrum p ((fib1 (C := CofSp)).obj ((pushA (InvertibleComponents.baseMap.{1} f)).obj A))) :
    componentDegree p (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)
      (InvertibleComponents.act (PicProjection p) (PicLeft p) f (π₀.mk z))) =
      ULift.up (Multiplicative.ofAdd (picSetDegree p (picMk p
        ⟨(fib1 (C := CofSp)).obj ((pushA (InvertibleComponents.baseMap.{1} f)).obj A), hA⟩))) := by
  let Q := CoreProjection p
  let P := PicProjection p
  let i := InvertibleGroupLike.inclusion Q (CoreLeft p) (CoreMonoidal p)
  let hi := InvertibleGroupLike.inclusion_over Q (CoreLeft p) (CoreMonoidal p)
  let I := InvertibleMaps.fibreMap Q P i hi n
  let x := coreV (pres p) (pres_monoidal p) n (fv n (lvn p n A))
  let B := (pushA (InvertibleComponents.baseMap.{1} f)).obj A
  apply componentDegree_of_inclusionClass p _ _ hA
  have hI : I.app (op ⦋0⦌) z = x := by
    apply Subtype.ext
    apply Subtype.ext
    exact hz
  have hmap := InvertibleMaps.component_natural Q P (CoreLeft p) (PicLeft p) i hi f (π₀.mk z)
  have hmk : mapπ₀ I (π₀.mk z) = π₀.mk x := congrArg SSet.π₀.mk hI
  have hproj := InvertibleComponents.lifted_component Q (CoreLeft p) f x _
    (lifted_fv (pres_monoidal p) f (lvn p n A))
  have hx : InvertibleComponents.act Q (CoreLeft p) f (π₀.mk x) =
      π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p B)) :=
    hproj.trans (congrArg
      (fun v ↦ π₀.mk (coreV (pres p) (pres_monoidal p) 1 (fv 1 v)))
      (map_lvn p (InvertibleComponents.baseMap.{1} f) A))
  have hs : π₀.mk (coreV (pres p) (pres_monoidal p) 1 (vtx p B)) =
      cls p ((fib1 (C := CofSp)).obj B) :=
    (core_vtx_iff_spectra p _ _).2 ⟨(sing1_iso p _).symm⟩
  exact hmap.symm.trans ((congrArg (InvertibleComponents.act Q (CoreLeft p) f) hmk).trans (hx.trans hs))

theorem retainedNativeTuple_componentDegree (p : ℕ) [Fact p.Prime] {q : ℕ}
    (s : (mayOperatorBar (singularLocalTwoSphere p)) _⦋q⦌)
    (z : InvertibleComponents.vertex (PicProjection p)
      (nativeTupleArity (singularLocalTwoSphere p) (q := q) s))
    (hz : (InvertiblePresentation.inclusion (pres p) (pres_monoidal p)).app (op ⦋0⦌) z.val =
      (fv _ (lvn p _ (mayOperatorBarTuple (singularLocalTwoSphere p) (q := q) s))).val)
    (f : FinPt.of (nativeTupleArity (singularLocalTwoSphere p) (q := q) s) ⟶ FinPt.of 1) :
    let A := mayOperatorBarTuple (singularLocalTwoSphere p) (q := q) s
    let l := fibL (fun i ↦ (InvertibleComponents.baseMap.{1} f).down.1 (A.π i)) (0 : Fin 1).succ
    componentDegree p (PicardSpectrum.parametrizedComponents (pres p) (pres_monoidal p)
      (InvertibleComponents.act (PicProjection p) (PicLeft p) f (π₀.mk z))) =
      ULift.up (Multiplicative.ofAdd
        (2 * ((l.map (nativeTupleRank (singularLocalTwoSphere p) (q := q) s)).sum : ℤ))) := by
  let X := singularLocalTwoSphere p
  let A := mayOperatorBarTuple X (q := q) s
  let l := fibL (fun i ↦ (InvertibleComponents.baseMap.{1} f).down.1 (A.π i)) (0 : Fin 1).succ
  let h := nativeMayTupleTensor_isPic p (q := q) s l
  have he := retainedFamily_componentDegree p z A hz f h
  exact he.trans (congrArg (fun d : ℤ ↦ ULift.up (Multiplicative.ofAdd d))
    (nativeMayTupleTensor_degree p (q := q) s l h))

end StableAdams.EvenPicardSpectrum.MayRectification
