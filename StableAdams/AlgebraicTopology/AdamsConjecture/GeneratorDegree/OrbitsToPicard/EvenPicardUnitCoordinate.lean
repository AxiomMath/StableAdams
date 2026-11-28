module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
import all StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow
public import StableAdams.AlgebraicTopology.Picard.Even.UnitCoordinate.FundamentalGroupUnits
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.OmegaReplacementNaturality
import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ConnectiveComplexKTheory.KGeom
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192

open private original resolved resolution resolutionIso liftToResolution liftToResolution_map
  resolvedClassifier resolvedClassifier_map from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.OrbitsToPicard.EvenPicardMap
open private realized_homotopy from StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopicMaps
open private returnToEven returnToEven_map unitIso spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.ProjectiveSpaceTorus.CommutingSquare
open private evenQUnit from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.EvenPicard
open private zeroSSet from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.ClassicalJ

private abbrev RealZero (E : Spectrum.{1}) := SSet.toTop.obj (PtSSet.toSSet.obj (E.E 0))

/-- The ordered trace uses the first stable group at every realized point of sequential Ω zero. -/
def placQZeroTrace (E : Spectrum.{1}) (x : RealZero E.qSpectrum) :
    FundamentalGroup _ x ≃* Multiplicative (E.stableHomotopyGroup 1) :=
  (traceEquiv (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 x).trans
    (replacementStableEquiv E).symm.toMultiplicative

private theorem trace_changePoint (E : Spectrum.{1}) {x y : RealZero E}
    (c : Path x y) (l : FundamentalGroup _ x) :
    traceHom E y (FundamentalGroup.fundamentalGroupMulEquivOfPath c l) = traceHom E x l := by
  obtain ⟨l⟩ := l
  induction l using Path.Homotopic.Quotient.ind with
  | mk l =>
    change traceHom E y (FundamentalGroup.fromPath ⟦c.symm.trans (l.trans c)⟧) =
      traceHom E x (FundamentalGroup.fromPath ⟦l⟧)
    rw [traceHom_loop, traceHom_loop, stableTrace_conjugate]

private theorem qTrace_homotopy (E : Spectrum.{1}) {Z : Type*} [TopologicalSpace Z]
    {a b : C(Z, RealZero E.qSpectrum)} (H : a.Homotopy b) (x : Z) (l : FundamentalGroup Z x) :
    placQZeroTrace E (a x) (FundamentalGroup.map a x l) =
      placQZeroTrace E (b x) (FundamentalGroup.map b x l) := by
  apply congrArg (replacementStableEquiv E).symm.toMultiplicative
  change traceHom E.qSpectrum (a x) (FundamentalGroup.map a x l) =
    traceHom E.qSpectrum (b x) (FundamentalGroup.map b x l)
  rw [← H.fundamentalGroupMulEquivOfPath_evalAt_map x l]
  exact (trace_changePoint E.qSpectrum (H.evalAt x) _).symm

private theorem qTrace_map {E F : Spectrum.{1}} (f : E ⟶ F) (x : RealZero E.qSpectrum)
    (l : FundamentalGroup _ x) :
    Multiplicative.toAdd (placQZeroTrace F _ (FundamentalGroup.map (realizedSpectrumMap (qMapHom f)) x l)) =
      stableHomotopyGroupMap f 1 (Multiplicative.toAdd (placQZeroTrace E x l)) := by
  apply (replacementStableEquiv F).injective
  change replacementStableEquiv F ((replacementStableEquiv F).symm
    (Multiplicative.toAdd (traceHom F.qSpectrum _
      (FundamentalGroup.map (realizedSpectrumMap (qMapHom f)) x l)))) = _
  rw [AddEquiv.apply_symm_apply, replacementStableEquiv_naturality]
  change Multiplicative.toAdd (traceHom F.qSpectrum _
    (FundamentalGroup.map (realMap (qMapHom f) 0).f x l)) =
      stableHomotopyGroupMap (qMapHom f) 1 (replacementStableEquiv E ((replacementStableEquiv E).symm
        (Multiplicative.toAdd (traceHom E.qSpectrum x l))))
  rw [AddEquiv.apply_symm_apply]
  obtain ⟨l⟩ := l
  induction l using Path.Homotopic.Quotient.ind with
  | mk l =>
    change Multiplicative.toAdd (traceHom F.qSpectrum _
      (FundamentalGroup.fromPath ⟦l.map (realMap (qMapHom f) 0).f.continuous⟧)) =
      stableHomotopyGroupMap (qMapHom f) 1 (Multiplicative.toAdd (traceHom E.qSpectrum x (FundamentalGroup.fromPath ⟦l⟧)))
    rw [traceHom_loop, traceHom_loop]
    exact (stableTrace_map (qMapHom f) l).symm

private theorem qTrace_unit (E : Spectrum.{1}) (x : RealZero E) (l : FundamentalGroup _ x) :
    placQZeroTrace E _ (FundamentalGroup.map (realizedSpectrumMap E.qUnitHom) x l) = traceHom E x l := by
  obtain ⟨l⟩ := l
  induction l using Path.Homotopic.Quotient.ind with
  | mk l =>
    change replacementTraceEquiv E x
      (FundamentalGroup.fromPath ⟦l.map (realMap E.qUnitHom 0).f.continuous⟧) =
      traceHom E x (FundamentalGroup.fromPath ⟦l⟧)
    rw [replacementTraceEquiv_map_loop, traceHom_loop]

private def realizedRightInverse {X Y : SSet.{1}} [SSet.KanComplex Y]
    (f : X ⟶ Y) (g : Y ⟶ X) (i : spaceHo.obj X ≅ spaceHo.obj Y)
    (hf : spaceHo.map f = i.hom) (hg : spaceHo.map g = i.inv) :
    ((SSet.toTop.map f).hom.comp (SSet.toTop.map g).hom).Homotopy
      (ContinuousMap.id (SSet.toTop.obj Y)) := by
  have h : Nonempty (SSet.Homotopy (g ≫ f) (𝟙 _)) := by
    apply StableAdams.EtaleHomotopyType.homotopy_of_toHo_map_eq
    change spaceHo.map (g ≫ f) = spaceHo.map (𝟙 _)
    rw [CategoryTheory.Functor.map_comp, hg, hf, CategoryTheory.Functor.map_id]
    exact i.inv_hom_id
  have H := (realized_homotopy h.some).some
  rw [SSet.toTop.map_comp, SSet.toTop.map_id] at H
  exact H

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private def projectBack :
    ((realizedSpectrumMap (qMapHom (resolution p q))).comp
      (SSet.toTop.map (liftToResolution p q)).hom).Homotopy
      (ContinuousMap.id (RealZero (original p q).qSpectrum)) := by
  let _ : SSet.KanComplex (zeroSSet.obj (original p q)) :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (original p q)).1 0
  exact realizedRightInverse (zeroSSet.map (resolution p q)) (liftToResolution p q)
    (resolutionIso p q) rfl (liftToResolution_map p q)

private def evenBack :
    ((realizedSpectrumMap (evenPicardSpectrum p).qUnitHom).comp
      (SSet.toTop.map (returnToEven p)).hom).Homotopy
      (ContinuousMap.id (RealZero (evenPicardSpectrum p).qSpectrum)) := by
  exact @realizedRightInverse _ _ ((OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy (evenPicardSpectrum p)).1 0)
    (evenQUnit p) (returnToEven p) (unitIso p) rfl (returnToEven_map p)

private theorem evenReturn_unit (x : RealZero (evenPicardSpectrum p).qSpectrum) (l : FundamentalGroup _ x) :
    placEvenPicardPointUnitEquiv p _ (FundamentalGroup.map (SSet.toTop.map (returnToEven p)).hom x l) =
      Additive.toMul (placEvenStableQCoordEquiv p (Multiplicative.toAdd (placQZeroTrace (evenPicardSpectrum p) x l))) := by
  have h := qTrace_homotopy (evenPicardSpectrum p) (evenBack p) x l
  simp only [FundamentalGroup.map_comp, ContinuousMap.comp_apply, MonoidHom.comp_apply,
    qTrace_unit, ContinuousMap.id_apply, FundamentalGroup.map_id, MonoidHom.id_apply] at h
  exact congrArg (fun t => Additive.toMul (placEvenStableQCoordEquiv p (Multiplicative.toAdd t))) h

/-- The actual right arrow evaluates the named stable classifier at each realized Ω-zero basepoint. -/
theorem placOriginalOrbitOmegaToEvenPicard_onPiOne (x : RealZero (original p q).qSpectrum)
    (l : FundamentalGroup _ x) :
    placEvenPicardPointUnitEquiv p _
      (FundamentalGroup.map (placOriginalOrbitOmegaToEvenPicard p q hpq) x l) =
      Additive.toMul (placEvenStableQCoordEquiv p
        (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) (Multiplicative.toAdd (placQZeroTrace (original p q) x l)))) := by
  let a := (SSet.toTop.map (liftToResolution p q)).hom
  let f := resolvedClassifier p q hpq
  let b := realizedSpectrumMap (qMapHom f)
  let c := (SSet.toTop.map (returnToEven p)).hom
  have hmap : placOriginalOrbitOmegaToEvenPicard p q hpq = c.comp (b.comp a) := by
    unfold placOriginalOrbitOmegaToEvenPicard placOriginalOrbitOmegaToEvenPicardSimplicial
    rw [SSet.toTop.map_comp, SSet.toTop.map_comp]
    exact (ContinuousMap.comp_assoc c b a).symm
  rw [hmap]
  simp only [FundamentalGroup.map_comp, ContinuousMap.comp_apply, MonoidHom.comp_apply]
  rw [evenReturn_unit, qTrace_map]
  have h := qTrace_homotopy (original p q) (projectBack p q) x l
  simp only [FundamentalGroup.map_comp, ContinuousMap.comp_apply, MonoidHom.comp_apply] at h
  have hId : FundamentalGroup.map (ContinuousMap.id (RealZero (original p q).qSpectrum)) x l = l :=
    DFunLike.congr_fun (FundamentalGroup.map_id x) l
  have hh : stableHomotopyGroupMap (resolution p q) 1
      (Multiplicative.toAdd (placQZeroTrace (resolved p q) (a x) (FundamentalGroup.map a x l))) =
        Multiplicative.toAdd (placQZeroTrace (original p q) x l) :=
    (qTrace_map (resolution p q) (a x) (FundamentalGroup.map a x l)).symm.trans
      (congrArg Multiplicative.toAdd (h.trans (congrArg (placQZeroTrace (original p q) x) hId)))
  change Additive.toMul (placEvenStableQCoordEquiv p (stableHomotopyGroupMap f 1 _)) = _
  rw [← stableHomotopyGroupHoMap_ofSpectrumMap, resolvedClassifier_map p q hpq, stableHomotopyGroupHoMap_comp,
    ConcreteCategory.comp_apply, stableHomotopyGroupHoMap_ofSpectrumMap]
  exact congrArg (fun t => Additive.toMul (placEvenStableQCoordEquiv p
    (stableHomotopyGroupHoMap 1 (homotopyOrbitJ p q hpq) t))) hh

open private line from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.LineSection.HomotopicRelOfTwoSkeletonEq
open private a from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.ZeroSectionTorusHomeomorph
open private rankOne from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.TorusToOrbits.UpperArrow

end StableAdams.PLocalStableAdamsConjecture
