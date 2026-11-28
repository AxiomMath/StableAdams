module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.SmashCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.CornerMap
import Mathlib.CategoryTheory.Adhesive.Over
import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.KanFibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Map(A, -)` for projectively cofibrant `A`: SM7 in the second variable and Ken Brown

* `isTerminal_mapG_initial`: `Map(∅, W)` is terminal.
* `rlp_I_mapObj_of_rlp_genI`: for projectively cofibrant `A`, `Map(A, q)` is a trivial Kan
  fibration for a level trivial fibration `q` (`pp_cof` with `∅ ⟶ A`, `lift_spTensor_pp_iff_plus`).
* `levelF_prod_fst`: `Y ⨯ X ⟶ Y` is a level fibration for level-Kan `X`.
* **`weak_mapObj_of_levelW`** (Ken Brown): for projectively cofibrant `A` and a level weak map `f` between
  level-Kan spectra, `Map(A, f)` is a weak equivalence (factor `(f, 𝟙)` by the `J₀` small object argument).
-/

open CategoryTheory MonoidalCategory Limits Opposite MorphismProperty MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- `[∅, W]` is terminal (generic). -/
noncomputable def isTerminal_ihom_initial {C : Type*} [Category C] [MonoidalCategory C]
    [BraidedCategory C] [MonoidalClosed C] {I : C} (i : IsInitial I) (W : C) :
    IsTerminal ((ihom I).obj W) :=
  IsTerminal.ofUniqueHom (fun K => (ihom.adjunction I).homEquiv K W ((initialTensor K i).to W))
    (fun K g => ((ihom.adjunction I).homEquiv K W).symm.injective (by
      rw [Equiv.symm_apply_apply]; exact (initialTensor K i).hom_ext _ _))

/-- `Map(∅, W)` is terminal. -/
noncomputable def isTerminal_mapG_initial (W : SymmetricSpectrum) :
    IsTerminal ((MapG.obj (op (⊥_ SymmetricSpectrum))).obj W) := by
  haveI := (freeSpectrumAdj 0).rightAdjoint_preservesLimits
  exact (isTerminal_ihom_initial initialIsInitial W).isTerminalObj (evSpectrum 0) _

/-- `Map(A, q)` factors through the corner map up to an isomorphism. -/
lemma mapObj_eq_corner_comp {A E B : SymmetricSpectrum} (q : E ⟶ B) :
    ((MapG.obj (op A)).map q).right =
      (cornerMap (initial.to A) q) ≫
        (Functor.PullbackObjObj.ofHasPullback MapG (initial.to A) q).snd.right := by
  rw [← Under.comp_right, (Functor.PullbackObjObj.ofHasPullback MapG (initial.to A) q).π_snd]

lemma isIso_snd_right {A E B : SymmetricSpectrum} (q : E ⟶ B) :
    IsIso (Functor.PullbackObjObj.ofHasPullback MapG (initial.to A) q).snd.right := by
  haveI : IsIso ((MapG.obj (op (⊥_ SymmetricSpectrum))).map q) :=
    isIso_of_isTerminal (isTerminal_mapG_initial E) (isTerminal_mapG_initial B) _
  haveI : IsIso (Functor.PullbackObjObj.ofHasPullback MapG (initial.to A) q).snd := by
    change IsIso (pullback.snd _ _)
    infer_instance
  exact (CategoryTheory.Under.forget _).map_isIso _

/-- **`Map(A, q)` is a trivial fibration** for cofibrant `A` and `I`-injective `q`. -/
theorem rlp_I_mapObj_of_rlp_genI {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : genI.rlp q) :
    SSet.modelCategoryQuillen.I.rlp ((MapG.obj (op A)).map q).right := by
  have hc : SSet.modelCategoryQuillen.I.rlp (cornerMap (initial.to A) q) := by
    rintro _ _ _ ⟨m⟩
    have hj := plus_right_mono_weak (SSet.boundary.{0} m).ι
    refine (lift_spTensor_pp_iff_plus (initial.to A) _ q).1 ?_
    exact (HasLiftingProperty.iff_of_arrow_iso_left (spPPIsoPlus (initial.to A) _) q).2
      ((pp_cof (initial.to A) hA (plus.map (SSet.boundary.{0} m).ι) hj.1).1 _ hq)
  have := isIso_snd_right (A := A) q
  rw [mapObj_eq_corner_comp]
  exact SSet.modelCategoryQuillen.I.rlp.comp_mem _ _ hc
    (MorphismProperty.rlp_of_isIso SSet.modelCategoryQuillen.I _)

/-- `Y ⨯ X ⟶ Y` is a level fibration for level-Kan `X`. -/
lemma levelF_prod_fst {X Y : SymmetricSpectrum} (hX : IsLevelKan X) :
    levelF (prod.fst : Y ⨯ X ⟶ Y) := by
  have h : genJ0.rlp (terminal.from X) := (rlp_genJ0_iff _).2 hX
  exact (rlp_genJ0_iff _).1 (genJ0.rlp.of_isPullback (IsPullback.of_hasBinaryProduct' Y X).flip h)

lemma levelF_prod_snd {X Y : SymmetricSpectrum} (hY : IsLevelKan Y) :
    levelF (prod.snd : Y ⨯ X ⟶ X) := by
  have h : genJ0.rlp (terminal.from Y) := (rlp_genJ0_iff _).2 hY
  exact (rlp_genJ0_iff _).1 (genJ0.rlp.of_isPullback (IsPullback.of_hasBinaryProduct' Y X) h)

lemma levelF_comp {X Y Z : SymmetricSpectrum} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : levelF f)
    (hg : levelF g) : levelF (f ≫ g) :=
  (rlp_genJ0_iff _).1 (genJ0.rlp.comp_mem _ _ ((rlp_genJ0_iff _).2 hf) ((rlp_genJ0_iff _).2 hg))

/-- **Ken Brown** (generic in the functor): a functor to pointed simplicial sets carrying `I`-injective
maps to trivial Kan fibrations carries level weak maps between level-Kan spectra to weak equivalences. -/
theorem weak_map_of_levelW_of_rlp (M : SymmetricSpectrum ⥤ PointedSSet.{0})
    (hM : ∀ {E B : SymmetricSpectrum} (q : E ⟶ B), genI.rlp q →
      SSet.modelCategoryQuillen.I.rlp (M.map q).right)
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hX : IsLevelKan X) (hY : IsLevelKan Y)
    (hf : levelW f) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (M.map f).right := by
  let h := factorizationData genJ0.rlp.llp genJ0.rlp (prod.lift f (𝟙 X))
  have hiW : levelW h.i := genJ0_cof_levelW _ h.hi
  have hpF : levelF h.p := (rlp_genJ0_iff _).1 h.hp
  have e1 : h.i ≫ (h.p ≫ prod.fst) = f := by rw [← Category.assoc, h.fac, prod.lift_fst]
  have e2 : h.i ≫ (h.p ≫ prod.snd) = 𝟙 X := by rw [← Category.assoc, h.fac, prod.lift_snd]
  have hT : ∀ {T : SymmetricSpectrum} (g : h.Z ⟶ T), levelF g → levelW (h.i ≫ g) → genI.rlp g :=
    fun g hg hw => (rlp_genI_iff g).2 ((levelF_levelW_iff g).1 ⟨hg, levelW.of_precomp h.i g hiW hw⟩)
  have h1 : genI.rlp (h.p ≫ prod.fst) :=
    hT _ (levelF_comp hpF (levelF_prod_fst hX)) (by rw [e1]; exact hf)
  have h2 : genI.rlp (h.p ≫ prod.snd) :=
    hT _ (levelF_comp hpF (levelF_prod_snd hY)) (by rw [e2]; exact levelW_iso (Iso.refl _))
  have w1 := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hM _ h1)
  have w2 := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hM _ h2)
  have wi : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (M.map h.i).right := by
    refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left w2 ?_
    rw [← Under.comp_right, ← Functor.map_comp, e2, CategoryTheory.Functor.map_id]
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  rw [← e1, Functor.map_comp, Under.comp_right]
  exact wi.comp w1

/-- **Ken Brown for `Map(A, -)`**: for cofibrant `A` and a level weak map `f` between level-Kan spectra,
`Map(A, f)` is a weak equivalence. -/
theorem weak_mapObj_of_levelW {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hX : IsLevelKan X) (hY : IsLevelKan Y)
    (hf : levelW f) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((MapG.obj (op A)).map f).right :=
  weak_map_of_levelW_of_rlp (MapG.obj (op A)) (fun q hq => rlp_I_mapObj_of_rlp_genI hA q hq)
    f hX hY hf

end StableAdams.ConnectiveComplexKTheory.SymStab
