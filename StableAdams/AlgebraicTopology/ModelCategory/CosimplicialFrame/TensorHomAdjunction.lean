module

public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Weighting by a cosimplicial object: the adjunction and monomorphisms

`K ↦ F ⊗ K` is left adjoint to `T ↦ H(F, T)`. For a Reedy-cofibrant `F`, `H(F, -)` sends trivial
fibrations to trivial Kan fibrations (lifting against boundary inclusions is lifting of the latching
maps), so weighting a simplicial monomorphism gives a cofibration.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Frame

universe v u

open SSet

variable {M : Type u} [Category.{v} M]

/-- **`H(F, -)` as a functor** `M ⥤ SSet`. -/
abbrev homFunctor (F : SimplexCategory ⥤ M) : M ⥤ SSet.{v} := yoneda ⋙ (Functor.whiskeringLeft _ _ _).obj F.op

lemma homFunctor_obj (F : SimplexCategory ⥤ M) (T : M) : (homFunctor F).obj T = homObj F T := rfl

lemma homFunctor_map_app (F : SimplexCategory ⥤ M) {T T' : M} (g : T ⟶ T') (U : SimplexCategoryᵒᵖ)
    (φ : (homObj F T).obj U) : ((homFunctor F).map g).app U φ = φ ≫ g := rfl

variable [HasColimitsOfSize.{0, v} M]

lemma tensorHomEquiv_apply (F : SimplexCategory ⥤ M) (K : SSet.{v}) (T : M) (h : tensor F K ⟶ T)
    (U : SimplexCategoryᵒᵖ) (x : K.obj U) :
    (tensorHomEquiv F K T h).app U x = colimit.ι (simpπ K ⋙ F) (op (K.elementsMk U x)) ≫ h := rfl

lemma tensorHomEquiv_symm_ι (F : SimplexCategory ⥤ M) (K : SSet.{v}) (T : M) (g : K ⟶ homObj F T)
    (e : Simp K) : colimit.ι (simpπ K ⋙ F) e ≫ (tensorHomEquiv F K T).symm g = g.app e.unop.1 e.unop.2 := by
  change colimit.ι _ e ≫ colimit.desc _ _ = _
  rw [colimit.ι_desc]
  rfl

lemma tensorHomEquiv_naturality (F : SimplexCategory ⥤ M) (K : SSet.{v}) {T T' : M} (g : T ⟶ T')
    (h : tensor F K ⟶ T) :
    tensorHomEquiv F K T' (h ≫ g) = tensorHomEquiv F K T h ≫ (homFunctor F).map g := by
  ext U x
  exact (Category.assoc _ _ _).symm

/-- **The weighting functor** `K ↦ F ⊗ K`. -/
noncomputable abbrev tensorFunctor (F : SimplexCategory ⥤ M) : SSet.{v} ⥤ M :=
  Adjunction.leftAdjointOfEquiv (G := homFunctor F) (F_obj := tensor F) (fun K T => tensorHomEquiv F K T)
    (fun K T T' g h => tensorHomEquiv_naturality F K g h)

/-- **`F ⊗ - ⊣ H(F, -)`.** -/
noncomputable def tensorAdj (F : SimplexCategory ⥤ M) : tensorFunctor F ⊣ homFunctor F :=
  Adjunction.adjunctionOfEquivLeft _ _

lemma tensorFunctor_obj (F : SimplexCategory ⥤ M) (K : SSet.{v}) : (tensorFunctor F).obj K = tensor F K := rfl

@[reassoc]
lemma ι_tensorFunctor_map (F : SimplexCategory ⥤ M) {K L : SSet.{v}} (f : K ⟶ L) (e : Simp K) :
    colimit.ι (simpπ K ⋙ F) e ≫ (tensorFunctor F).map f =
      colimit.ι (simpπ L ⋙ F) (op (L.elementsMk e.unop.1 (f.app e.unop.1 e.unop.2))) := by
  change colimit.ι _ e ≫ (tensorHomEquiv F K _).symm (f ≫ tensorHomEquiv F L _ (𝟙 _)) = _
  rw [tensorHomEquiv_symm_ι]
  change colimit.ι _ _ ≫ 𝟙 _ = _
  exact Category.comp_id _

lemma ι_tensorStdSimplexIso_hom (F : SimplexCategory ⥤ M) (n : ℕ) (e : Simp (Δ[n] : SSet.{v})) :
    colimit.ι (simpπ _ ⋙ F) e ≫ (tensorStdSimplexIso F n).hom = F.map (stdSimplex.objEquiv e.unop.2) := by
  unfold tensorStdSimplexIso
  erw [colimit.isoColimitCocone_ι_hom]
  rfl

section Latching

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

local notation "R" => SimplexReedy.reedy

lemma ι_tensorBoundaryIso_hom (F : SimplexCategory ⥤ M) (n : ℕ)
    (a : Reedy.LatchObj (monomorphisms SimplexCategory) ⦋n⦌) :
    colimit.ι (simpπ (bdry.{v} n) ⋙ F) ((latchToSimp.{v} n).obj a) ≫ (tensorBoundaryIso F n).hom =
      Reedy.latchι R (Reedy.restr R F (SimplexReedy.reedy.deg ⦋n⦌)) le_rfl a := by
  unfold tensorBoundaryIso
  erw [Iso.trans_hom, Iso.symm_hom, Functor.Final.ι_colimitIso_inv_assoc, HasColimit.isoOfNatIso_ι_hom]
  exact Category.id_comp _

lemma latchι_tensorBoundaryIso_inv (F : SimplexCategory ⥤ M) (n : ℕ)
    (a : Reedy.LatchObj (monomorphisms SimplexCategory) ⦋n⦌) :
    Reedy.latchι R (Reedy.restr R F (SimplexReedy.reedy.deg ⦋n⦌)) le_rfl a ≫ (tensorBoundaryIso F n).inv =
      colimit.ι (simpπ (bdry.{v} n) ⋙ F) ((latchToSimp.{v} n).obj a) := by
  refine (congrArg (· ≫ (tensorBoundaryIso F n).inv) (ι_tensorBoundaryIso_hom F n a)).symm.trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))

/-- **Weighting the boundary inclusion gives the latching map.** -/
lemma tensor_boundary_latchMap (F : SimplexCategory ⥤ M) (n : ℕ) :
    (tensorBoundaryIso F n).inv ≫ (tensorFunctor F).map (boundary.{v} n).ι ≫ (tensorStdSimplexIso F n).hom =
      Reedy.latchMap R F ⦋n⦌ := by
  refine Reedy.latching_hom_ext R _ le_rfl fun a => ?_
  have s1 := latchι_tensorBoundaryIso_inv F n a
  have s2 := ι_tensorFunctor_map F (boundary.{v} n).ι ((latchToSimp.{v} n).obj a)
  have s3 := ι_tensorStdSimplexIso_hom F n
    (op ((Δ[n] : SSet.{v}).elementsMk ((latchToSimp.{v} n).obj a).unop.1
      ((boundary.{v} n).ι.app _ ((latchToSimp.{v} n).obj a).unop.2)))
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) s1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) s2).trans ?_
  refine s3.trans ?_
  refine Eq.trans ?_ (Reedy.latchι_latchMap R F ⦋n⦌ a).symm
  exact congrArg F.map (Equiv.apply_symm_apply _ _)

variable [ModelCategory M]

end Latching

end Frame

end StableAdams.SectionedFibrationClassification
