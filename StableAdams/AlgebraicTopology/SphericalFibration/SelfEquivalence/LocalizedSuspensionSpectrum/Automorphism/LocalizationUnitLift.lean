module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitPrecomposition
import all StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitPrecomposition
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.ULiftTrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting

@[expose] public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp StableAdams.SmashingLocalization
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification

open private centralVertex_square from StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.SimplicialNerve.UnitPrecomposition
attribute [local instance] symSimplicial
variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private abbrev E (m : ℕ) := (Lfree 0).obj (PtTop.sing (commonRealPointed X m))
private abbrev K (m : ℕ) := TopCat.toSSet.obj (TopCat.of (SM X (m+1)))
private abbrev up := SSet.uliftFunctor.{1,0}

def nativePositiveEnrichedSingMap_toCentral (p m : ℕ) :
    K X m ⟶ up.obj (sHom (E X m) (Lc p (E X m))) :=
  nativePositiveEnrichedSingMap X m ≫ up.map
    (((sHomFunctor SymmetricSpectrum).obj (op (E X m))).map (centralUnit p (E X m)))

theorem nativePositiveCentralEnrichedSingMap_relative_lift (p m : ℕ) {T : SSet.{1}}
    (i : T ⟶ K X m) [Mono i]
    (b : T ⟶ up.obj (sHom (Lc p (E X m)) (Lc p (E X m))))
    (h : b ≫ up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))) =
      i ≫ nativePositiveEnrichedSingMap_toCentral X p m) :
    ∃ l : K X m ⟶ up.obj (sHom (Lc p (E X m)) (Lc p (E X m))),
      i ≫ l = b ∧ l ≫ up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))) =
        nativePositiveEnrichedSingMap_toCentral X p m := by
  obtain ⟨hf, hw⟩ := (central_unit_reflection p (E X m)).2.2.2 (Lc p (E X m))
    (central_unit_reflection p (E X m)).2.2.1
  have hp := (StableAdams.SectionedFibrationClassification.KQ.rlp_mono_iff (centralNativeSourcePre p (E X m) (Lc p (E X m)))).mp
    (StableAdams.SectionedFibrationClassification.KQ.rlp_mono_of_trivialFibration _ hf hw)
  have lifted := (StableAdams.SectionedFibrationClassification.KQ.rlp_mono_iff
    (up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))))).mpr (TrivialFibrationUniverseLift.rlp_I_ulift _ hp)
  haveI := lifted i (monomorphisms.infer_property i)
  have sq : CommSq b i (up.map (centralNativeSourcePre p (E X m) (Lc p (E X m))))
      (nativePositiveEnrichedSingMap_toCentral X p m) := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private def mark {m : ℕ} (a : SM X (m+1)) : (Δ[0] : SSet.{1}) ⟶ K X m :=
  SSet.yonedaEquiv.symm (((TopCat.of (SM X (m+1))).toSSetObjEquivSet (op ⦋0⦌)).symm
    (ContinuousMap.const (simplexParameter 0) a))

private abbrev vertexParam : (Δ[0] : SSet.{0}) ⟶ 𝟙_ SSet.{0} :=
  (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{0})).from _

private def centralLabelVertex {A B : SymmetricSpectrum} (f : A ⟶ B) :
    (Δ[0] : SSet.{1}) ⟶ up.obj (sHom A B) :=
  SSet.yonedaEquiv.symm (ULift.up (SSet.yonedaEquiv (vertexParam ≫ eHomEquiv SSet.{0} f)))

private theorem vertex_val {A B : SymmetricSpectrum} (f : A ⟶ B) :
    SSet.yonedaEquiv (centralLabelVertex f) = ULift.up (SSet.yonedaEquiv (vertexParam ≫ eHomEquiv SSet.{0} f)) :=
  SSet.yonedaEquiv.apply_symm_apply _

private abbrev rawLabel {m : ℕ} (a : SM X (m+1)) : E X m ⟶ E X m :=
  (Lfree 0).map (PtTop.singMap (nativeConstantLabelAtPoint X a))

open private assembleSingMap from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SuspensionSpectrum.MappingSimplex

private theorem assembly_const (T : TopCat.{1}) (K₀ : SSet.{0})
    (F : ∀ {q : ℕ}, C(simplexParameter q, T) → ((Δ[q] : SSet.{0}) ⟶ K₀))
    (res : ∀ {q r : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (g : C(simplexParameter q, T)),
      SSet.stdSimplex.map θ ≫ F g = F (g.comp ⟨_, stdSimplex.continuous_map θ.toOrderHom⟩))
    (g : C(simplexParameter 0, T)) :
    (assembleSingMap T K₀ F res).app (op ⦋0⦌) ((T.toSSetObjEquivSet (op ⦋0⦌)).symm g) =
      ULift.up (SSet.yonedaEquiv (F g)) :=
  congrArg (fun k => ULift.up (SSet.yonedaEquiv (F k)))
    ((T.toSSetObjEquivSet (op ⦋0⦌)).apply_symm_apply g)

private theorem map_const_simplex {m : ℕ} (g : C(simplexParameter 0, SM X (m+1))) :
    (nativePositiveEnrichedSingMap X m).app (op ⦋0⦌)
      (((TopCat.of (SM X (m+1))).toSSetObjEquivSet (op ⦋0⦌)).symm g) =
      ULift.up (SSet.yonedaEquiv (nativePositiveEnrichedLabel X g)) :=
  assembly_const (TopCat.of (SM X (m+1))) _
    (nativePositiveEnrichedLabel X (m := m)) (nativePositiveEnrichedLabel_restriction X) g

private theorem mark_raw_aux {G : PtSSet.{0} ⥤ SymmetricSpectrum} {B B' : PtSSet.{0}} {T : SSet.{1}}
    (S : T ⟶ up.obj (sHom (G.obj B) (G.obj B))) (mk : (Δ[0] : SSet.{1}) ⟶ T) (x : T.obj (op ⦋0⦌))
    (n : (Δ[0] : SSet.{0}) ⟶ sHom (G.obj B) (G.obj B)) (v : _ ⟶ (Δ[0] : SSet.{0}))
    (ρ' ρ : B' ⟶ B') (hB : B' = B) (hmk : mk = SSet.yonedaEquiv.symm x)
    (hx : S.app (op ⦋0⦌) x = ULift.up (SSet.yonedaEquiv n))
    (hV : v ≫ n = Eq.rec (motive := fun B₀ _ => _ ⟶ sHom (G.obj B₀) (G.obj B₀))
      (eHomEquiv SSet.{0} (G.map ρ')) hB)
    (hv : vertexParam ≫ v = 𝟙 _) (hρ : ρ' = ρ) :
    mk ≫ S = Eq.rec (motive := fun B₀ _ => (Δ[0] : SSet.{1}) ⟶ up.obj (sHom (G.obj B₀) (G.obj B₀)))
      (centralLabelVertex (G.map ρ)) hB := by
  subst hB hρ hmk
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, vertex_val, hx]
  apply congrArg (fun k => ULift.up (SSet.yonedaEquiv k))
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ n) hv.symm).trans
    ((Category.assoc _ _ _).trans (congrArg (vertexParam ≫ ·) hV)))

private theorem mark_raw {m : ℕ} (a : SM X (m+1)) :
    mark X a ≫ nativePositiveEnrichedSingMap X m = centralLabelVertex (rawLabel X a) :=
  mark_raw_aux (nativePositiveEnrichedSingMap X m) (mark X a) _ _ _ _
    (PtTop.singMap (nativeConstantLabelAtPoint X a)) rfl rfl
    (map_const_simplex X (ContinuousMap.const (simplexParameter 0) a))
    (nativePositiveEnrichedLabel_vertex X (𝟙 ⦋0⦌) (ContinuousMap.const (simplexParameter 0) a))
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (congrArg (fun y => PtTop.singMap (nativeConstantLabelAtPoint X y)) (ContinuousMap.const_apply a _))

private theorem vertex_central_aux {A B A₁ B₁ A₂ B₂ : SymmetricSpectrum} {Q : SSet.{0}}
    (f : A ⟶ B) (f' : A₁ ⟶ B₁) (pre : sHom A₂ B₂ ⟶ Q) (post : sHom A B ⟶ Q)
    (hA : A₂ = A₁) (hB : B₂ = B₁)
    (h : eHomEquiv SSet.{0} f' ≫ (Eq.rec (motive := fun Y _ => sHom A₁ Y ⟶ Q)
        (Eq.rec (motive := fun X _ => sHom X B₂ ⟶ Q) pre hA) hB) = eHomEquiv SSet.{0} f ≫ post) :
    centralLabelVertex f' ≫ up.map (Eq.rec (motive := fun Y _ => sHom A₁ Y ⟶ Q)
        (Eq.rec (motive := fun X _ => sHom X B₂ ⟶ Q) pre hA) hB) =
      centralLabelVertex f ≫ up.map post := by
  subst hA hB
  have h' : eHomEquiv SSet.{0} f' ≫ pre = eHomEquiv SSet.{0} f ≫ post := h
  show centralLabelVertex f' ≫ up.map pre = centralLabelVertex f ≫ up.map post
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, vertex_val, vertex_val]
  apply congrArg ULift.up
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    ((Category.assoc _ _ _).trans ((congrArg (vertexParam ≫ ·) h').trans
      (Category.assoc _ _ _).symm))).trans (SSet.yonedaEquiv_comp _ _))

private theorem vertex_central (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B) :
    centralLabelVertex ((LcFun p).map f) ≫ up.map (centralNativeSourcePre p A (Lc p B)) =
      centralLabelVertex f ≫ up.map (((sHomFunctor SymmetricSpectrum).obj (op A)).map (centralUnit p B)) :=
  vertex_central_aux f ((LcFun p).map f) (centralNativeSourcePre p A (Lc p B)) _ rfl rfl
    (centralVertex_square p f)

end StableAdams.EvenPicardSpectrum.MayRectification
