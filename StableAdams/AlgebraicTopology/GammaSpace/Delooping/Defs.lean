module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.Parametrized
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.PositiveOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.PreservesFiniteLimits
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.IsOmegaSpectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.UnitStableEquivalence
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bar Γ-space `B_A`, its realized loop Γ-space, and the stage-one factorization of `u_A`

For a Γ-space `A` put `B_A(T) = ∇(A_T)₁` (the bar construction of `A_T`, `Bar A`) and, for any
Γ-space `B`, `Ω̃B(T) = Sing Ω |B(T)|` (`OmB B`). Then:

* `aG A : A ⟶ Ω̃ B_A`: `A(T) ≅ ∇(A_T)₀ → Sing |∇(A_T)₀| → Sing Ω |∇(A_T)₁|` (the adjoint
  structure map of `∇(A_T)` at level `0`);
* `iotaG A : Ω̃ B_A ⟶ G_A^s`: the stage-one colimit inclusion `Sing Ω |∇(A_T)₁| → (Q∇A_T)₀`;
* `aG_iotaG : aG A ≫ iotaG A = unitG A`;
* `iotaG_weak`: for special `A`, `iotaG A` is an objectwise weak equivalence (positive `Ω`);
* `Bar_isSpecial`, `Bar_isGrouplike`: `B_A` is special and grouplike for special `A`;
* `G1_isSpecial`, `G1_isGrouplike`: `Ω̃ B_A` is special and grouplike for special `A`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification
 StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PtTop StableAdams.GammaSpaceHomotopyTheory.Spectrum

/-! ### Realized loops as a functor -/

/-- Realization as a functor `PtSSet ⥤ PtTop`. -/
@[simps]
def rpF : PtSSet.{u} ⥤ PtTop.{u} where
  obj K := OmegaSpectrumReplacement.rp K
  map f := OmegaSpectrumReplacement.rmap f
  map_id K := by
    apply PtTop.hom_ext
    change (SSet.toTop.map (toSSet.map (𝟙 K))).hom = ContinuousMap.id _
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp f g := OmegaSpectrumReplacement.rmap_comp f g

/-- `Ω̃ K = Sing Ω |K|`. -/
def omF : PtSSet.{u} ⥤ PtSSet.{u} := rpF ⋙ loopFunctor ⋙ singFunctor

lemma isReduced_omF (F : FinPt ⥤ PtSSet.{u}) (hF : IsReduced F) :
    IsReduced (F ⋙ omF) := fun K => by
  have : Subsingleton (rpF.obj (F.obj (FinPt.of 0))).X := subsingleton_real _ hF
  have : Subsingleton (loop (rpF.obj (F.obj (FinPt.of 0)))).X := subsingleton_loop _
  change Subsingleton ((sing (loop (rpF.obj (F.obj (FinPt.of 0))))).obj K)
  exact subsingleton_sing _ K

/-- **The realized loop Γ-space** `Ω̃B(T) = Sing Ω |B(T)|`. -/
def OmB (B : GammaSpace.{u}) : GammaSpace.{u} := ⟨B.obj ⋙ omF, isReduced_omF B.obj B.property⟩

/-- `Ω` of a weak homotopy equivalence of based spaces is a weak homotopy equivalence. -/
lemma loopMap_weak {W W' : PtTop.{u}} (g : W ⟶ W') (hg : IsWeakHomotopyEquivalence g.f) :
    IsWeakHomotopyEquivalence (loopMap g).f :=
  RelativeCategoryHammocks.LoopWeak.isWeakHomotopyEquivalence_pathPost g.f g.map_pt (fun k => hg.2 k W.pt)

/-! ### The bar Γ-space -/

/-- `B_A(T) = ∇(A_T)₁` as a functor. -/
def BarF (A : GammaSpace.{u}) : FinPt ⥤ PtSSet.{u} :=
  shiftFunctor A ⋙ nablaFunctor ⋙ levelFunctor 1

lemma isReduced_BarF (A : GammaSpace.{u}) : IsReduced (BarF A) := fun K =>
  subsingleton_shift_zero A _ K

/-- **The bar Γ-space** `B_A(T) = ∇(A_T)₁`. -/
def Bar (A : GammaSpace.{u}) : GammaSpace.{u} := ⟨BarF A, isReduced_BarF A⟩

/-- **The stage-one Γ-space** `Ω̃ B_A (T) = Sing Ω |∇(A_T)₁|`. -/
abbrev G1 (A : GammaSpace.{u}) : GammaSpace.{u} := OmB (Bar A)

lemma G1_obj (A : GammaSpace.{u}) (S : FinPt) :
    (G1 A).obj.obj S = (nablaFunctor.obj (shift A S)).qTerm 0 1 := rfl

lemma G1_map (A : GammaSpace.{u}) {S S' : FinPt} (f : S ⟶ S') :
    (G1 A).obj.map f = qTermMap (nablaFunctor.map (shiftMap A f)) 0 1 := rfl

/-! ### The factorization `u_A = ι ∘ a` -/

/-- The stage-one map `E₀ → Sing |E₀| → Sing Ω |E₁|` of a spectrum. -/
def stageOne (E : Spectrum.{u}) : E.E 0 ⟶ E.qTerm 0 1 := E.unitPt 0 ≫ E.qTrans 0 0

lemma stageOne_naturality {E E' : Spectrum.{u}} (f : E ⟶ E') :
    f.f 0 ≫ stageOne E' = stageOne E ≫ qTermMap f 0 1 := by
  have h3 := unitPt_naturality f 0
  have h4 := qTermMap_naturality f 0 0
  unfold stageOne
  calc f.f 0 ≫ E'.unitPt 0 ≫ E'.qTrans 0 0 = (f.f 0 ≫ E'.unitPt 0) ≫ E'.qTrans 0 0 :=
        (Category.assoc _ _ _).symm
    _ = (E.unitPt 0 ≫ singMap (realMap f 0)) ≫ E'.qTrans 0 0 := congrArg (· ≫ E'.qTrans 0 0) h3.symm
    _ = E.unitPt 0 ≫ (qTermMap f 0 0 ≫ E'.qTrans 0 0) := Category.assoc _ _ _
    _ = E.unitPt 0 ≫ (E.qTrans 0 0 ≫ qTermMap f 0 1) := congrArg (E.unitPt 0 ≫ ·) h4.symm
    _ = (E.unitPt 0 ≫ E.qTrans 0 0) ≫ qTermMap f 0 1 := (Category.assoc _ _ _).symm

lemma stageOne_nablaLevelMap {B B' : GammaSpace.{u}} (φ : B ⟶ B') :
    GammaSpace.nablaLevelMap φ 0 ≫ stageOne (nablaFunctor.obj B') =
      stageOne (nablaFunctor.obj B) ≫ qTermMap (nablaFunctor.map φ) 0 1 :=
  stageOne_naturality (nablaFunctor.map φ)

/-- The component `A(S) ≅ ∇(A_S)₀ → Sing |∇(A_S)₀| → Sing Ω |∇(A_S)₁|`. -/
def aGApp (A : GammaSpace.{u}) (S : FinPt) : A.obj.obj S ⟶ (G1 A).obj.obj S :=
  sR A S ≫ (shift A S).nablaZeroIso.inv ≫ stageOne (nablaFunctor.obj (shift A S))

/-- **The adjoint structure map `a : A ⟶ Ω̃ B_A`.** -/
def aG (A : GammaSpace.{u}) : A ⟶ G1 A :=
  ObjectProperty.homMk
    { app := aGApp A
      naturality S S' f := by
        change A.obj.map f ≫ aGApp A S' =
          aGApp A S ≫ qTermMap (nablaFunctor.map (shiftMap A f)) 0 1
        have h1 : sR A S ≫ (shiftMap A f).hom.app (FinPt.of 1) = A.obj.map f ≫ sR A S' := by
          change A.obj.map (FinPt.smashRight S (FinPt.of 1) 1) ≫
            A.obj.map (FinPt.smashHom f (𝟙 (FinPt.of 1))) =
              A.obj.map f ≫ A.obj.map (FinPt.smashRight S' (FinPt.of 1) 1)
          rw [← Functor.map_comp, ← Functor.map_comp, FinPt.smashRight_naturality]
          rfl
        have h2 := nablaZeroIso_inv_naturality (shiftMap A f)
        have h3 := stageOne_nablaLevelMap (shiftMap A f)
        unfold aGApp
        calc A.obj.map f ≫ sR A S' ≫ (shift A S').nablaZeroIso.inv ≫
              stageOne (nablaFunctor.obj (shift A S'))
            = (A.obj.map f ≫ sR A S') ≫ (shift A S').nablaZeroIso.inv ≫
              stageOne (nablaFunctor.obj (shift A S')) := (Category.assoc _ _ _).symm
          _ = (sR A S ≫ (shiftMap A f).hom.app (FinPt.of 1)) ≫ (shift A S').nablaZeroIso.inv ≫
              stageOne (nablaFunctor.obj (shift A S')) := congrArg (· ≫ _) h1.symm
          _ = sR A S ≫ ((shiftMap A f).hom.app (FinPt.of 1) ≫ (shift A S').nablaZeroIso.inv) ≫
              stageOne (nablaFunctor.obj (shift A S')) :=
                (Category.assoc _ _ _).trans (congrArg (sR A S ≫ ·) (Category.assoc _ _ _).symm)
          _ = sR A S ≫ ((shift A S).nablaZeroIso.inv ≫ GammaSpace.nablaLevelMap (shiftMap A f) 0) ≫
              stageOne (nablaFunctor.obj (shift A S')) :=
                congrArg (fun g => sR A S ≫ g ≫ stageOne (nablaFunctor.obj (shift A S'))) h2.symm
          _ = sR A S ≫ (shift A S).nablaZeroIso.inv ≫ (GammaSpace.nablaLevelMap (shiftMap A f) 0 ≫
              stageOne (nablaFunctor.obj (shift A S'))) :=
                congrArg (sR A S ≫ ·) (Category.assoc _ _ _)
          _ = sR A S ≫ (shift A S).nablaZeroIso.inv ≫ (stageOne (nablaFunctor.obj (shift A S)) ≫
              qTermMap (nablaFunctor.map (shiftMap A f)) 0 1) :=
                congrArg (fun g => sR A S ≫ (shift A S).nablaZeroIso.inv ≫ g) h3
          _ = _ := (congrArg (sR A S ≫ ·) (Category.assoc _ _ _).symm).trans
                (Category.assoc _ _ _).symm }

lemma aG_app (A : GammaSpace.{u}) (S : FinPt) : (aG A).hom.app S = aGApp A S := rfl

/-- **The stage-one inclusion `ι : Ω̃ B_A ⟶ G_A^s`.** -/
def iotaG (A : GammaSpace.{u}) : G1 A ⟶ GAs A :=
  ObjectProperty.homMk
    { app S := colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1
      naturality S S' f := by
        change qTermMap (nablaFunctor.map (shiftMap A f)) 0 1 ≫
            colimit.ι ((nablaFunctor.obj (shift A S')).qDiagram 0) 1 =
          colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1 ≫
            qMap (nablaFunctor.map (shiftMap A f)) 0
        exact (ι_qMap _ 0 1).symm }

lemma iotaG_app (A : GammaSpace.{u}) (S : FinPt) :
    (iotaG A).hom.app S = colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1 := rfl

/-- **`u_A = ι ∘ a`.** -/
theorem aG_iotaG (A : GammaSpace.{u}) : aG A ≫ iotaG A = unitG A := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun S => ?_))
  change aGApp A S ≫ colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1 = unitGApp A S
  unfold aGApp unitGApp qU stageOne
  have e : (nablaFunctor.obj (shift A S)).qUnit 0 = (nablaFunctor.obj (shift A S)).unitPt 0 ≫
      colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 0 := rfl
  have w : (nablaFunctor.obj (shift A S)).qTrans 0 0 ≫
      colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1 =
        colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 0 := by
    rw [← (nablaFunctor.obj (shift A S)).qDiagram_map_succ 0 0]
    exact colimit.w _ _
  calc (sR A S ≫ (shift A S).nablaZeroIso.inv ≫ (nablaFunctor.obj (shift A S)).unitPt 0 ≫
        (nablaFunctor.obj (shift A S)).qTrans 0 0) ≫
          colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1
      = sR A S ≫ (shift A S).nablaZeroIso.inv ≫ (nablaFunctor.obj (shift A S)).unitPt 0 ≫
        ((nablaFunctor.obj (shift A S)).qTrans 0 0 ≫
          colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 1) :=
        (Category.assoc _ _ _).trans (congrArg (sR A S ≫ ·) ((Category.assoc _ _ _).trans
          (congrArg ((shift A S).nablaZeroIso.inv ≫ ·) (Category.assoc _ _ _))))
    _ = sR A S ≫ (shift A S).nablaZeroIso.inv ≫ (nablaFunctor.obj (shift A S)).unitPt 0 ≫
          colimit.ι ((nablaFunctor.obj (shift A S)).qDiagram 0) 0 :=
        congrArg (fun g => sR A S ≫ (shift A S).nablaZeroIso.inv ≫
          (nablaFunctor.obj (shift A S)).unitPt 0 ≫ g) w
    _ = _ := congrArg (fun g => sR A S ≫ (shift A S).nablaZeroIso.inv ≫ g) e.symm

/-! ### The stage-one inclusion is weak for positive `Ω`-spectra -/

/-- **For a positive `Ω`-spectrum, `Sing Ω |E₁| → (Q E)₀` is a weak equivalence.** -/
theorem qStageOne_weak (E : Spectrum.{u}) (hE : IsPositiveOmegaSpectrum E) :
    SSetW.IsWeakEquivalence (toSSet.map (colimit.ι (E.qDiagram 0) 1)) := by
  have hsq := OmegaSpectrumReplacement.rmap_ι_succ_alphaHom E 0 0
  have hα : IsWeakHomotopyEquivalence (E.qSpectrum.alphaHom 0).f :=
    (OmegaSpectrumReplacement.explicit_omega_colimit_fibrancy E).2 0
  -- the loop of the level-one unit stage
  have hu1 : SSetW.IsWeakEquivalence (toSSet.map ((qUnitNat.app E).f 1)) :=
    (qUnit_pos_iff E).2 hE 1 Nat.one_pos
  have hη : SSetW.IsWeakEquivalence (toSSet.map (E.unitPt 1)) :=
    KanQuillen.isWeakEquivalence_unit _
  have hι0 : SSetW.IsWeakEquivalence (toSSet.map (colimit.ι (E.qDiagram 1) 0)) := by
    have e : toSSet.map ((qUnitNat.app E).f 1) =
        toSSet.map (E.unitPt 1) ≫ toSSet.map (colimit.ι (E.qDiagram 1) 0) :=
      Functor.map_comp toSSet (E.unitPt 1) (colimit.ι (E.qDiagram 1) 0)
    rw [e] at hu1
    exact SSetW.IsWeakEquivalence.of_comp_right hη hu1
  have hL : IsWeakHomotopyEquivalence
      (loopMap (OmegaSpectrumReplacement.rmap (colimit.ι (E.qDiagram (0 + 1)) 0))).f := loopMap_weak _ hι0
  -- `Λ` is weak
  have hlam : IsWeakHomotopyEquivalence (OmegaSpectrumReplacement.lamMap E 0 0).f := by
    have hc := OmegaSpectrumReplacement.counit_loop_identity (E.realPt 1)
    have hb := OmegaSpectrumReplacement.betaTermHom_zero E 0
    have heps : IsWeakHomotopyEquivalence (OmegaSpectrumReplacement.epsP (E.realPt 1)).f :=
      KanQuillen.isWeakHomotopyEquivalence_counit _
    have heps' : IsWeakHomotopyEquivalence (OmegaSpectrumReplacement.epsP (loop (E.realPt 1))).f :=
      KanQuillen.isWeakHomotopyEquivalence_counit _
    have e : OmegaSpectrumReplacement.lamMap E 0 0 ≫ loopMap (OmegaSpectrumReplacement.epsP (E.realPt 1)) =
        OmegaSpectrumReplacement.epsP (loop (E.realPt 1)) := by
      unfold OmegaSpectrumReplacement.lamMap
      rw [hb, Category.assoc]
      exact hc
    have h2 : IsWeakHomotopyEquivalence
        ((loopMap (OmegaSpectrumReplacement.epsP (E.realPt 1))).f.comp (OmegaSpectrumReplacement.lamMap E 0 0).f) := by
      change IsWeakHomotopyEquivalence (OmegaSpectrumReplacement.lamMap E 0 0 ≫ loopMap (OmegaSpectrumReplacement.epsP (E.realPt 1))).f
      rw [e]
      exact heps'
    exact (IsWeakHomotopyEquivalence.comp_iff_left (loopMap_weak _ heps)).1 h2
  have h3 : IsWeakHomotopyEquivalence
      ((E.qSpectrum.alphaHom 0).f.comp (OmegaSpectrumReplacement.rmap (colimit.ι (E.qDiagram 0) (0 + 1))).f) := by
    change IsWeakHomotopyEquivalence
      (OmegaSpectrumReplacement.rmap (colimit.ι (E.qDiagram 0) (0 + 1)) ≫ E.qSpectrum.alphaHom 0).f
    rw [hsq]
    exact hL.comp hlam
  exact (IsWeakHomotopyEquivalence.comp_iff_left hα).1 h3

/-- **`ι` is an objectwise weak equivalence** for special `A`. -/
theorem iotaG_weak (A : GammaSpace.{u}) (hA : A.IsSpecial) (S : FinPt) :
    SSetW.IsWeakEquivalence (toSSet.map ((iotaG A).hom.app S)) :=
  qStageOne_weak _ (nabla_isPositiveOmegaSpectrum _ (shift_isSpecial A hA S))

end StableAdams.GammaSpaceHomotopyTheory.DeloopingAssemblyMap
