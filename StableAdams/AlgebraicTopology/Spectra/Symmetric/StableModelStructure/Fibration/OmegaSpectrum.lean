module

import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Sites.LocalSite
import all Mathlib.CategoryTheory.Limits.HasLimits
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.SingularLoopIso
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Unit
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.KanComplex
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.KanComplex
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.SimplicialOmegaSpectrum

@[expose] public section

/-!
# Simplicial versus realized `Ω`-spectra

* `sing_weak_iff`: `Sing f` is a Kan–Quillen weak equivalence iff `f` is a weak homotopy
  equivalence (counit `|Sing Y| → Y` weak, 2-of-3).
* `curry_weak_iff` (any sequential spectrum `U` with `U_{n+1}` Kan): the curried structure map
  `U_n → M(C, U_{n+1})` is weak iff the realized adjoint `|U_n| → Ω|U_{n+1}|` is a weak homotopy
  equivalence.  Route: the unit square `StableAdams.GammaSpaceHomotopyTheory.Spectrum.unit_square`
  (`U_n → Sing|U_n| → Sing Ω|U_{n+1}| ≅ M(C, Sing|U_{n+1}|)`), the loop isomorphism
  `LoopComparison.isIso_nu`, Milnor's unit `isWeakEquivalence_unit`, and `M(C, -)` preserving weak
  equivalences of Kan complexes (`PuncturedCellRetraction.isWeakEquivalence_mapObjMap`).
* `theta`: the explicit isomorphism `Map_*(C, X) ≅ M(C, X)` between the pointed mapping
  object of `PointedSSet` (circle `PointedSSet.circle`) and the one for the circle `ptCircle` (via `ptCircleIso`);
  `adjStruct_theta`: it carries `adjStruct E n` to the curried structure map of `U E`.
* **`adjStruct_weak_iff_realAdjoint`** and **`rlp_genJ_terminal_iff_omega`**.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

universe u


namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum

lemma sing_weak_iff {Y Z : TopCat.{u}} (f : Y ⟶ Z) :
    SSetW.IsWeakEquivalence (TopCat.toSSet.map f) ↔ IsWeakHomotopyEquivalence f.hom := by
  have nat : (SSet.toTop.map (TopCat.toSSet.map f)) ≫ sSetTopAdj.counit.app Z =
      sSetTopAdj.counit.app Y ≫ f := sSetTopAdj.counit.naturality f
  have hnat : (sSetTopAdj.counit.app Z).hom.comp (SSet.toTop.map (TopCat.toSSet.map f)).hom =
      f.hom.comp (sSetTopAdj.counit.app Y).hom := by
    rw [← TopCat.hom_comp, ← TopCat.hom_comp, nat]
  have hY := KanQuillen.isWeakHomotopyEquivalence_counit Y
  have hZ := KanQuillen.isWeakHomotopyEquivalence_counit Z
  unfold SSetW.IsWeakEquivalence
  constructor
  · intro h
    have := hZ.comp h
    rw [hnat] at this
    exact hY.of_comp_right this
  · intro h
    have := h.comp hY
    rw [← hnat] at this
    exact hZ.of_comp_left this

end StableAdams.SectionedFibrationClassification.SymStab

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum SSet

instance kan_sing (A : PtTop.{u}) : KanComplex (toSSet.obj (sing A)) :=
  (inferInstance : KanComplex (TopCat.toSSet.obj A.X))

lemma toSSet_unitPt (U : Spectrum.{u}) (n : ℕ) :
    toSSet.map (U.unitPt n) = sSetTopAdj.unit.app (toSSet.obj (U.E n)) := rfl


theorem curry_weak_iff (U : Spectrum.{u}) (n : ℕ) [KanComplex (toSSet.obj (U.E (n + 1)))] :
    SSetW.IsWeakEquivalence (toSSet.map (curryEquiv (U.σ n))) ↔
      IsWeakHomotopyEquivalence (U.realAdjoint n) := by
  have e1 : toSSet.map (U.unitPt n ≫ U.bTrans n 0 ≫ U.bLoop (n + 1) 0) = toSSet.map (U.unitPt n) ≫
      toSSet.map (U.bTrans n 0) ≫ toSSet.map (U.bLoop (n + 1) 0) := rfl
  have e2 : toSSet.map (curryEquiv (U.σ n) ≫ mapObjMap (A := ptCircle) (U.unitPt (n + 1))) =
      toSSet.map (curryEquiv (U.σ n)) ≫ toSSet.map (mapObjMap (A := ptCircle) (U.unitPt (n + 1))) := rfl
  have sq := e2.symm.trans ((congrArg toSSet.map (U.unit_square n)).trans e1)
  have hM : SSetW.IsWeakEquivalence (toSSet.map (mapObjMap (A := ptCircle) (U.unitPt (n + 1)))) :=
    PuncturedCellRetraction.isWeakEquivalence_mapObjMap ptCircle _ (KanQuillen.isWeakEquivalence_unit _)
  have hη : SSetW.IsWeakEquivalence (toSSet.map (U.unitPt n)) :=
    KanQuillen.isWeakEquivalence_unit _
  have : IsIso (U.bLoop (n + 1) 0) := by
    unfold bLoop
    have := LoopComparison.isIso_nu ((iterLoopFunctor 0).obj (U.realPt (n + 1)))
    exact IsIso.comp_isIso' inferInstance this
  have hL : SSetW.IsWeakEquivalence (toSSet.map (U.bLoop (n + 1) 0)) :=
    SSetW.isWeakEquivalence_of_isIso _
  have hT : SSetW.IsWeakEquivalence (toSSet.map (U.bTrans n 0)) ↔
      IsWeakHomotopyEquivalence (U.realAdjoint n) := by
    exact sing_weak_iff (TopCat.ofHom (U.realAdjoint n))
  rw [← hT]
  constructor
  · intro h
    have h1 := h.comp hM
    rw [sq] at h1
    have h2 := SSetW.IsWeakEquivalence.of_comp_right hη h1
    exact SSetW.IsWeakEquivalence.of_comp_left hL h2
  · intro h
    have h1 : SSetW.IsWeakEquivalence (toSSet.map (curryEquiv (U.σ n)) ≫
        toSSet.map (mapObjMap (A := ptCircle) (U.unitPt (n + 1)))) := by
      rw [sq]; exact hη.comp (h.comp hL)
    exact SSetW.IsWeakEquivalence.of_comp_left hM h1

end StableAdams.SectionedFibrationClassification.SymStab

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

variable (X : PointedSSet.{0})

/-- The family attached to a simplex of `Map_*(C, X)`. -/
noncomputable def thetaFam {K : SimplexCategoryᵒᵖ} (φ : ((ihom PointedSSet.circle).obj X).right.obj K) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam StableAdams.GammaSpaceHomotopyTheory.ptCircle (PointedSSet.toSimplicialPointed.obj X) K.unop where
  app k α := ⟨fun c => (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app k α.op
      ((ptCircleToPort.app k).toFun c), by
    change (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app k α.op
      ((ptCircleToPort.app k).toFun (StableAdams.GammaSpaceHomotopyTheory.ptCircle.obj k).point) = X.point k
    rw [(ptCircleToPort.app k).map_point]
    exact PointedSSet.basedMaps_app_point φ α.op⟩
  nat {k l} θ α a := by
    change (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app l (α.op ≫ θ)
      ((ptCircleToPort.app l).toFun ((StableAdams.GammaSpaceHomotopyTheory.ptCircle.map θ).toFun a)) =
      X.right.map θ ((φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app k α.op
        ((ptCircleToPort.app k).toFun a))
    have h1 : (ptCircleToPort.app l).toFun ((StableAdams.GammaSpaceHomotopyTheory.ptCircle.map θ).toFun a) =
        PointedSSet.circle.right.map θ ((ptCircleToPort.app k).toFun a) :=
      congrArg (fun f => Pointed.Hom.toFun f a) (ptCircleToPort.naturality θ)
    rw [h1]
    exact ConcreteCategory.congr_hom
      ((φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.naturality θ α.op) _


/-- The underlying simplex of `[C, X]` attached to a family. -/
noncomputable def thetaInvHom {K : SimplexCategoryᵒᵖ}
    (ψ : StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam StableAdams.GammaSpaceHomotopyTheory.ptCircle (PointedSSet.toSimplicialPointed.obj X) K.unop) :
    (PointedSSet.circle.right.functorHom X.right).obj K where
  app k f := TypeCat.ofHom fun y => (ψ.app k f.unop).toFun ((portToPtCircle.app k).toFun y)
  naturality {k l} θ f := by
    ext y
    change (ψ.app l (θ.unop ≫ f.unop)).toFun ((portToPtCircle.app l).toFun
      (PointedSSet.circle.right.map θ y)) = X.right.map θ ((ψ.app k f.unop).toFun
        ((portToPtCircle.app k).toFun y))
    have h1 : (portToPtCircle.app l).toFun (PointedSSet.circle.right.map θ y) =
        (StableAdams.GammaSpaceHomotopyTheory.ptCircle.map θ).toFun ((portToPtCircle.app k).toFun y) :=
      congrArg (fun g : (PointedSSet.toSimplicialPointed.obj PointedSSet.circle).obj k ⟶
        StableAdams.GammaSpaceHomotopyTheory.ptCircle.obj l => g.toFun y) (portToPtCircle.naturality θ)
    rw [h1]
    exact ψ.nat θ f.unop _

/-- The simplex of `Map_*(C, X)` attached to a family. -/
noncomputable def thetaInvFam {K : SimplexCategoryᵒᵖ}
    (ψ : StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam StableAdams.GammaSpaceHomotopyTheory.ptCircle (PointedSSet.toSimplicialPointed.obj X) K.unop) :
    ((ihom PointedSSet.circle).obj X).right.obj K :=
  ⟨thetaInvHom X ψ, fun k f => by
    change (ψ.app k f.unop).toFun ((portToPtCircle.app k).toFun (PointedSSet.circle.point k)) =
      X.point k
    exact (congrArg (ψ.app k f.unop).toFun (portToPtCircle.app k).map_point).trans
      (ψ.app k f.unop).map_point⟩

/-- `Θ : Map_*(C, X) ⟶ M(C, X)` on underlying simplicial sets. -/
noncomputable def theta :
    ((ihom PointedSSet.circle).obj X).right ⟶
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObj StableAdams.GammaSpaceHomotopyTheory.ptCircle
        (PointedSSet.toSimplicialPointed.obj X)) where
  app K := TypeCat.ofHom (thetaFam X)
  naturality K L ρ := by
    ext φ
    apply StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam.ext
    funext k α
    rfl

noncomputable def thetaInv :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObj StableAdams.GammaSpaceHomotopyTheory.ptCircle
        (PointedSSet.toSimplicialPointed.obj X)) ⟶ ((ihom PointedSSet.circle).obj X).right where
  app K := TypeCat.ofHom (thetaInvFam X)
  naturality K L ρ := by
    ext ψ
    apply PointedSSet.ihom_obj_right_ext
    intro m f x
    rfl

lemma theta_thetaInv : theta X ≫ thetaInv X = 𝟙 _ := by
  ext K φ
  apply PointedSSet.ihom_obj_right_ext
  intro m f x
  change (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app m (f.unop.op)
      ((ptCircleToPort.app m).toFun ((portToPtCircle.app m).toFun x)) =
    (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj K).1.app m f x
  have : (ptCircleToPort.app m).toFun ((portToPtCircle.app m).toFun x) = x :=
    congrArg (fun g => Pointed.Hom.toFun (NatTrans.app g m) x) ptCircleIso.inv_hom_id
  rw [this]
  rfl

lemma thetaInv_theta : thetaInv X ≫ theta X = 𝟙 _ := by
  ext K ψ
  apply StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext c
  change (ψ.app k α.op.unop).toFun ((portToPtCircle.app k).toFun ((ptCircleToPort.app k).toFun c)) =
    (ψ.app k α).toFun c
  have : (portToPtCircle.app k).toFun ((ptCircleToPort.app k).toFun c) = c :=
    congrArg (fun g => Pointed.Hom.toFun (NatTrans.app g k) c) ptCircleIso.hom_inv_id
  rw [this]
  rfl

instance isIso_theta : IsIso (theta X) := ⟨⟨thetaInv X, theta_thetaInv X, thetaInv_theta X⟩⟩


/-- `Θ ∘ adjStruct` is the curried retained structure map of `U E`. -/
theorem adjStruct_theta (E : SymmetricSpectrum) (n : ℕ) :
    (adjStruct E n).right ≫ theta ((evSpectrum (n + 1)).obj E) =
      StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.curryEquiv ((forgetSeq.obj E).σ n)) := by
  ext K x
  apply StableAdams.GammaSpaceHomotopyTheory.PtSSet.MapFam.ext
  funext k α
  apply Pointed.Hom.ext
  funext c
  exact rfl


/-- Level-Kan spectra have Kan levels (in the retained vocabulary). -/
lemma kanComplex_of_isLevelKan {E : SymmetricSpectrum} (hE : IsLevelKan E) (n : ℕ) :
    SSet.KanComplex ((evSpectrum n).obj E).right := by
  have e : terminal.from ((evSpectrum n).obj E).right =
      ProjLevel.lev n (terminal.from E) ≫ terminal.from _ :=
    terminal.hom_ext _ _
  have hiso : IsIso (terminal.from ((ProjLevel.levF n).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal (isTerminal_lev_terminal n) terminalIsTerminal _
  have h : SSet.modelCategoryQuillen.J.rlp (terminal.from ((evSpectrum n).obj E).right) := by
    rw [e]
    exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _ (hE n)
      (MorphismProperty.rlp_of_isIso _ _)
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 h

/-- **Simplicial versus realized adjoints**: for a level-Kan `E`, the simplicial adjoint structure
map `E_n → Map_*(C, E_{n+1})` is a Kan–Quillen weak equivalence iff the realized adjoint
`|E_n| → Ω|E_{n+1}|` of `U E` is a weak homotopy equivalence. -/
theorem adjStruct_weak_iff_realAdjoint (E : SymmetricSpectrum) (hE : IsLevelKan E) (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (adjStruct E n).right ↔
      StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence ((forgetSeq.obj E).realAdjoint n) := by
  have : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj ((forgetSeq.obj E).E (n + 1))) :=
    kanComplex_of_isLevelKan hE (n + 1)
  rw [← curry_weak_iff (forgetSeq.obj E) n, ← adjStruct_theta E n]
  have hθ := StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (theta ((evSpectrum (n + 1)).obj E))
  exact ⟨fun h => h.comp hθ, fun h => StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hθ h⟩

/-- **`J`-injective objects are exactly the level-Kan `Ω`-spectra** (realized `Ω`). -/
theorem rlp_genJ_terminal_iff_omega (E : SymmetricSpectrum) :
    J.rlp (terminal.from E) ↔ IsLevelKan E ∧ IsOmegaSpectrum E := by
  rw [rlp_genJ_terminal_iff_simplicialOmega, isOmegaSpectrum_iff]
  exact and_congr_right fun hE => forall_congr' fun n => adjStruct_weak_iff_realAdjoint E hE n

end StableAdams.SectionedFibrationClassification.SymStab
