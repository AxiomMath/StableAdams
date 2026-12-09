module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.SquareFamilyUnit
public import StableAdams.AlgebraicTopology.SimplicialNerve.DiagonalComparison.Naturality
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.SquareFamilyUnit
import all StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.UnitSquareFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.UnitSquareFamily
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.EdgeFamily.Image
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.BarEdge

@[expose] public section

open StableAdams.SectionedFibrationClassification.FreeChain
open CategoryTheory Simplicial Opposite MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable {A B : Type 1} [Category.{0} A] [Category.{0} B] [SimplicialCategory A] [SimplicialCategory B]

private theorem small_comp (H : EnrichedFunctor SSet.{0} A B) (x y z : A)
    (U : SimplexCategoryᵒᵖ) (f : (sHom x y).obj U) (g : (sHom y z).obj U) :
    (H.map x z).app U ((eComp SSet.{0} x y z).app U (f,g)) =
      (eComp SSet.{0} (H.obj x) (H.obj y) (H.obj z)).app U ((H.map x y).app U f,(H.map y z).app U g) := by
  obtain ⟨⟨n⟩⟩ := U
  exact (lvlFun H n).map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) f g


def nativeMayRaiseEnriched (H : EnrichedFunctor SSet.{0} A B) :
    EnrichedFunctor SSet.{1} (ULiftEnr A) (ULiftEnr B) where
  obj x := H.obj x
  map x y := SSet.uliftFunctor.{1,0}.map (H.map x y)
  map_id x := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun _ => ?_)
    exact congrArg ULift.up (ConcreteCategory.congr_hom (NatTrans.congr_app (H.map_id x) U) PUnit.unit)
  map_comp x y z := by
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun ab => ?_)
    exact congrArg ULift.up (small_comp H x y z U ab.1.down ab.2.down)

theorem nativeMayCutPrism_lower_projection (H : EnrichedFunctor SSet.{0} A B) :
    (CoherentNerveUniverseLift.ulNerveIso.{0,1} A).hom ≫ DiscreteHc.hcMap H =
      DiscreteHc.hcMap (nativeMayRaiseEnriched H) ≫ (CoherentNerveUniverseLift.ulNerveIso.{0,1} B).hom := by
  rfl

open private cutChain cutChain_pre cutChain_post from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.SquareFamilyUnit
variable {O : Type 1} [EnrichedCategory SSet.{1} O] (Y : O) {K : SSet.{1}}
private abbrev hom (Y : O) := EnrichedCategory.Hom (V := SSet.{1}) Y Y

def raisedEndEdgeDiagonal (a : K ⟶ hom Y) : K ⊗ Δ[1] ⟶ D O where
  app U := ↾fun w => cutChain (show Lvl O U.unop.len from ⟨Y⟩) (a.app U w.1) (SSet.stdSimplex.objEquiv w.2)
  naturality U V θ := by
    apply ConcreteCategory.hom_ext
    intro w
    let cut := SSet.stdSimplex.objEquiv w.2
    let y : Lvl O U.unop.len := ⟨Y⟩
    change cutChain (show Lvl O V.unop.len from ⟨Y⟩) (a.app V (K.map θ w.1)) (θ.unop ≫ cut) =
      ((SimplexCategory.toCat.map θ.unop).toFunctor ⋙ cutChain y (a.app U w.1) cut) ⋙ lvlMap θ.unop
    rw [cutChain_pre, cutChain_post]
    exact congrArg (fun s => cutChain (show Lvl O V.unop.len from ⟨Y⟩) s (θ.unop ≫ cut))
      (a.naturality_apply θ w.1)

def raisedEndEdgePrism (a : K ⟶ hom Y) : K ⊗ Δ[1] ⟶ hcNerve.{1,1} O :=
  raisedEndEdgeDiagonal Y a ≫ eta

theorem raisedEndEdgePrism_natural {O' : Type 1} [EnrichedCategory SSet.{1} O']
    (H : EnrichedFunctor SSet.{1} O O') (a : K ⟶ hom Y) :
    raisedEndEdgePrism Y a ≫ DiscreteHc.hcMap H = raisedEndEdgePrism (H.obj Y) (a ≫ H.map Y Y) := by
  unfold raisedEndEdgePrism
  rw [Category.assoc, eta_natural, ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  exact cutChain_post (show Lvl O U.unop.len from ⟨Y⟩) (a.app U w.1) (SSet.stdSimplex.objEquiv w.2) (lvlFun H _)

def nativeMayLoweredEndPrism (Y' : A) (a : K ⟶ sHom Y' Y' ⋙ CategoryTheory.uliftFunctor.{1,0}) :=
  raisedEndEdgePrism (show ULiftEnr A from Y') a ≫ (CoherentNerveUniverseLift.ulNerveIso.{0,1} A).hom

theorem nativeMayLoweredEndPrism_natural (H : EnrichedFunctor SSet.{0} A B)
    (Y' : A) (a : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y' Y')) :
    nativeMayLoweredEndPrism Y' a ≫ DiscreteHc.hcMap H =
      nativeMayLoweredEndPrism (H.obj Y') (a ≫ SSet.uliftFunctor.{1,0}.map (H.map Y' Y')) := by
  unfold nativeMayLoweredEndPrism
  rw [Category.assoc, nativeMayCutPrism_lower_projection, ← Category.assoc, raisedEndEdgePrism_natural]
  rfl

private theorem comp_app_apply {S T V : SSet.{1}} (f : S ⟶ T) (g : T ⟶ V) (U : SimplexCategoryᵒᵖ)
    (x : S.obj U) : (f ≫ g).app U x = g.app U (f.app U x) := rfl

private theorem raisedDiagonal_map_heq (a : K ⟶ (Y ⟶[SSet.{1}] Y)) {q : ℕ} (s : K _⦋q⦌)
    (α : (Δ[1] : SSet.{1}) _⦋q⦌) {i j : Fin (q+1)} (f : i ⟶ j) :
    HEq (((raisedEndEdgeDiagonal Y a).app (op ⦋q⦌) (s, α) : ComposableArrows (Lvl O q) q).map f)
      (show (⟨Y⟩ : Lvl O q) ⟶ ⟨Y⟩ from
        if (SSet.stdSimplex.objEquiv α).toOrderHom i = (SSet.stdSimplex.objEquiv α).toOrderHom j
        then lid q Y else a.app _ s) := HEq.rfl

private theorem lowered_app (Y' : A) (a : K ⟶ sHom Y' Y' ⋙ CategoryTheory.uliftFunctor.{1,0})
    (r : ULiftEnr A) (b : K ⟶ (r ⟶[SSet.{1}] r)) (hr : r = Y') (hb : HEq b a) {q : ℕ}
    (s : K _⦋q⦌) (α : (Δ[1] : SSet.{1}) _⦋q⦌) :
    (nativeMayLoweredEndPrism Y' a).app (op ⦋q⦌) (s, α) =
      CoherentNerveUniverseLift.lowerF (eta.app (op ⦋q⦌) ((raisedEndEdgeDiagonal r b).app (op ⦋q⦌) (s, α))) := by
  subst hr
  cases eq_of_heq hb
  rfl

private theorem enrichedFunctor_map_heq {O₁ O₂ D₁ D₂ : Type 1}
    (i₁ : EnrichedCategory SSet.{0} O₁) (i₂ : EnrichedCategory SSet.{0} O₂)
    (j₁ : EnrichedCategory SSet.{0} D₁) (j₂ : EnrichedCategory SSet.{0} D₂)
    (F₁ : @EnrichedFunctor SSet.{0} _ _ O₁ i₁ D₁ j₁) (F₂ : @EnrichedFunctor SSet.{0} _ _ O₂ i₂ D₂ j₂)
    (x₁ y₁ : O₁) (x₂ y₂ : O₂) (hO : O₁ = O₂) (hD : D₁ = D₂) (hi : HEq i₁ i₂) (hj : HEq j₁ j₂)
    (hF : HEq F₁ F₂) (hx : HEq x₁ x₂) (hy : HEq y₁ y₂) :
    HEq (@EnrichedFunctor.map _ _ _ O₁ i₁ D₁ j₁ F₁ x₁ y₁)
      (@EnrichedFunctor.map _ _ _ O₂ i₂ D₂ j₂ F₂ x₂ y₂) := by
  subst hO
  subst hD
  cases hi
  cases hj
  cases hF
  cases hx
  cases hy
  rfl

private theorem loweredEndPrism_natural_congr (H : EnrichedFunctor SSet.{0} A B) (Y' : A)
    (a : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y' Y')) (Z : B) (hZ : H.obj Y' = Z)
    {S₀ T : SSet.{0}} (hS : S₀ = sHom Y' Y') (hT : T = sHom Z Z) (g : S₀ ⟶ T)
    (hg : HEq (H.map Y' Y') g) (F' : K ⟶ SSet.uliftFunctor.{1,0}.obj S₀) (hF : HEq a F')
    (c : K ⟶ SSet.uliftFunctor.{1,0}.obj T) (hc : F' ≫ SSet.uliftFunctor.{1,0}.map g = c)
    (Z' : B) (hZ' : Z = Z') (b : K ⟶ sHom Z' Z' ⋙ CategoryTheory.uliftFunctor.{1,0})
    (hb : HEq c b) :
    nativeMayLoweredEndPrism Y' a ≫ DiscreteHc.hcMap H = nativeMayLoweredEndPrism Z' b := by
  subst hZ
  subst hS
  subst hT
  cases eq_of_heq hg
  cases eq_of_heq hF
  subst hc
  subst hZ'
  cases eq_of_heq hb
  exact nativeMayLoweredEndPrism_natural H Y' a

open private labelTop LabelMap from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.Basic
open StableAdams.SmashingLocalization
attribute [local instance] symSimplicial
attribute [local irreducible] symSimplicial
variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

theorem nativeMayRawRankAction_loweredEdge {m : ℕ} {label : LabelMap X m}
    (laws : NativeMayRawRankLabelLaws X m label) :
    selfEqRankMonoidBarEdgeFamily X (m+1) ≫ nativeMayRawRankActionOfLabel laws =
      nativeMayLoweredEndPrism (nativeMayRawRankActionObject X m) label := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun w => ?_)
  obtain ⟨⟨q⟩⟩ := U
  obtain ⟨s, α⟩ := w
  have key := nativeMayRawRankAction_edgeRead X laws s α _ (fun _ => rfl)
    (fun f => raisedDiagonal_map_heq _ label s α f)
  exact (comp_app_apply _ _ _ _).trans (key.trans (lowered_app _ label _ label rfl HEq.rfl s α).symm)

open private B from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.UnitSquareFamily

private instance forgetSimplicial {C : Type 1} [EnrichedCategory SSet.{0} C] :
    SimplicialCategory (ForgetEnrichment SSet.{0} C) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{0} (ForgetEnrichment SSet.{0} C))

def nativeMayLoweredSquarePrism (p m : ℕ) :=
  nativeMayLoweredEndPrism (show ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p) from nativePositiveCentralSquareObject X p m)
    (nativePositiveCentralSquareFamily X p m)

theorem nativeMayLoweredSquarePrism_raw (p m : ℕ) :
    nativeMayLoweredSquarePrism X p m ≫ nativeCentralRawNerve p =
      nativeMayLoweredEndPrism (nativeMayRawRankActionObject X m) (nativePositiveEnrichedSingMap X m) := by
  have h1 : nativeMayLoweredSquarePrism X p m =
      nativeMayLoweredEndPrism (A := ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p)) _
        (nativePositiveCentralSquareFamily X p m) := rfl
  have h2 : nativeCentralRawNerve p =
      DiscreteHc.hcMap (O := ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p))
        (EnrichedUnitSquares.projectRaw (η := nativeCentralCofUnit p)) := rfl
  rw [h1, h2]
  refine loweredEndPrism_natural_congr _ _ _ ?Z ?hZ ?hS ?hT _ ?hg
    (nativePositiveCentralSquareFamily X p m) ?hF _ (nativePositiveCentralSquareFamily_raw X p m)
    _ ?hZ' _ ?hb
  case hT => exact rfl
  case hZ => exact rfl
  case hS => exact rfl
  case hg =>
    refine enrichedFunctor_map_heq _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact rfl
    · exact rfl
    all_goals exact HEq.rfl
  case hF => exact HEq.rfl
  case hZ' => exact rfl
  case hb => exact HEq.refl (nativePositiveEnrichedSingMap X m)

theorem nativeMayLoweredSquarePrism_reflected (p m : ℕ) :
    nativeMayLoweredSquarePrism X p m ≫ DiscreteHc.hcMap (nativeCentralReflected p) =
      nativeMayLoweredEndPrism ((nativeCentralReflected p).obj (nativePositiveCentralSquareObject X p m))
        (nativePositiveCentralEnrichedSingMap X p m) := by
  have h1 : nativeMayLoweredSquarePrism X p m =
      nativeMayLoweredEndPrism (A := ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p)) _
        (nativePositiveCentralSquareFamily X p m) := rfl
  have h2 : DiscreteHc.hcMap (nativeCentralReflected p) =
      DiscreteHc.hcMap (O := ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p))
        (nativeCentralReflected p) := rfl
  rw [h1, h2]
  refine loweredEndPrism_natural_congr _ _ _ ?Z ?hZ ?hS ?hT _ ?hg
    (nativePositiveCentralSquareFamily X p m) ?hF _
    (nativePositiveCentralSquareFamily_reflected X p m) _ ?hZ' _ ?hb
  case hT => exact rfl
  case hZ => exact rfl
  case hS => exact rfl
  case hg =>
    refine enrichedFunctor_map_heq _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact rfl
    · exact rfl
    all_goals exact HEq.rfl
  case hF => exact HEq.rfl
  case hZ' => exact rfl
  case hb => exact HEq.refl (nativePositiveCentralEnrichedSingMap X p m)

open private cutChain_const square_unit from StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.LocalizationCore.SquareFamilyUnit

private theorem raised_const {n : ℕ} (a : K ⟶ hom Y) (s : K _⦋n⦌) (v : (Δ[1] : SSet.{1}) _⦋n⦌)
    (h : (a.app _ s) = lid n Y ∨ ∀ i j, (SSet.stdSimplex.objEquiv v).toOrderHom i =
      (SSet.stdSimplex.objEquiv v).toOrderHom j) :
    (raisedEndEdgePrism Y a).app _ (s,v) = (SSet.const (X := K) (constSimplex Y 0)).app _ s := by
  change (eta (O := O)).app (op ⦋n⦌) (cutChain (show Lvl O n from ⟨Y⟩) (a.app _ s) (SSet.stdSimplex.objEquiv v)) = _
  rw [cutChain_const _ _ _ h]
  change (eta (O := O)).app (op ⦋n⦌) (constChain Y n) = _
  rw [eta_constChain]
  rfl

private theorem lowered_const (Y' : A) {n : ℕ} (a : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y' Y'))
    (s : K _⦋n⦌) (v : (Δ[1] : SSet.{1}) _⦋n⦌)
    (h : a.app _ s = lid n (show ULiftEnr A from Y') ∨ ∀ i j, (SSet.stdSimplex.objEquiv v).toOrderHom i =
      (SSet.stdSimplex.objEquiv v).toOrderHom j) :
    (nativeMayLoweredEndPrism Y' a).app _ (s,v) = (SSet.const (X := K) (constSimplex Y' 0)).app _ s :=
  congrArg CoherentNerveUniverseLift.lowerF (raised_const (show ULiftEnr A from Y') a s v h)

private theorem lowered_zero (Y₁ Y₂ : A) (hY : Y₁ = Y₂)
    (a : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y₁ Y₁)) :
    SSet.ι₀ ≫ nativeMayLoweredEndPrism Y₁ a = SSet.const (constSimplex Y₂ 0) := by
  subst hY
  apply NatTrans.ext
  funext U
  obtain ⟨⟨n⟩⟩ := U
  apply ConcreteCategory.hom_ext
  intro s
  exact lowered_const _ _ _ _
    (.inr fun i j => (SSet.ι₀_app_snd_apply s i).trans (SSet.ι₀_app_snd_apply s j).symm)

private theorem lowered_one (Y₁ Y₂ : A) (hY : Y₁ = Y₂)
    (a : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y₁ Y₁)) :
    SSet.ι₁ ≫ nativeMayLoweredEndPrism Y₁ a = SSet.const (constSimplex Y₂ 0) := by
  subst hY
  apply NatTrans.ext
  funext U
  obtain ⟨⟨n⟩⟩ := U
  apply ConcreteCategory.hom_ext
  intro s
  exact lowered_const _ _ _ _
    (.inr fun i j => (SSet.ι₁_app_snd_apply s i).trans (SSet.ι₁_app_snd_apply s j).symm)

private theorem ulift_up_of_down {β : Type} {x : ULift.{1} β} {y : β} (h : x.down = y) :
    x = ULift.up y := by
  cases x
  exact congrArg ULift.up h

private theorem lowered_unit (Y₁ Y₂ : A) (hY : Y₁ = Y₂) {G : SSet.{1}}
    (hG : G = SSet.uliftFunctor.{1,0}.obj (sHom Y₁ Y₁)) (a : K ⟶ G)
    (a' : K ⟶ SSet.uliftFunctor.{1,0}.obj (sHom Y₁ Y₁)) (haa' : HEq a a') {n : ℕ} (s : K _⦋n⦌)
    (v : (Δ[1] : SSet.{1}) _⦋n⦌) (h : HEq (a.app (op ⦋n⦌) s) (ULift.up.{1} (lid n Y₁))) :
    (nativeMayLoweredEndPrism Y₁ a').app _ (s, v) =
      (SSet.const (X := K) (constSimplex Y₂ 0)).app _ s := by
  subst hY
  subst hG
  cases eq_of_heq haa'
  exact lowered_const _ _ _ _ (.inl (eq_of_heq h))

theorem nativeMayLoweredSquarePrism_pointed (p m : ℕ) :
    EdgeCylinderPointed X (m+1) (nativeMayLoweredSquarePrism X p m) (constSimplex (nativePositiveCentralSquareObject X p m) 0) := by
  have h1 : nativeMayLoweredSquarePrism X p m =
      nativeMayLoweredEndPrism (A := ForgetEnrichment SSet.{0} (NativeCentralUnitSquares p)) _
        (nativePositiveCentralSquareFamily X p m) := rfl
  rw [h1]
  refine ⟨lowered_zero _ _ rfl _, lowered_one _ _ rfl _, fun U α => ?_⟩
  obtain ⟨⟨n⟩⟩ := U
  have hx := ulift_up_of_down (square_unit X p m n)
  refine lowered_unit _ _ rfl ?hG (nativePositiveCentralSquareFamily X p m) _ ?haa _ α ?h
  case hG => exact rfl
  case haa => exact HEq.rfl
  case h => exact heq_of_eq hx

theorem nativeMayLoweredSquarePrism_lift (p m : ℕ)
    (laws : NativeMayRawRankLabelLaws X m (nativePositiveEnrichedSingMap X m)) :
    ∃ a : selfEqRankSing X (m+1) ⟶ hcNerve.{0,1} (NativeCentralUnitSquares p),
      selfEqRankMonoidBarEdgeFamily X (m+1) ≫ a = nativeMayLoweredSquarePrism X p m ∧
      a ≫ nativeCentralRawNerve p = nativeMayRawRankAction (X := X) m laws :=
  selfEqRankMonoidBarEdgeImage_lift X (m+1) p _ _ (nativeMayLoweredSquarePrism_pointed X p m)
    ((nativeMayLoweredSquarePrism_raw X p m).trans (nativeMayRawRankAction_loweredEdge X laws).symm)

end StableAdams.EvenPicardSpectrum.MayRectification
