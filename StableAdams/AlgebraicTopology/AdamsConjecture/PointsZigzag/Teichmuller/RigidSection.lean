module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.StructuralFamily
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ConstantSymmetryLabels
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.BasepointFixed
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.ActionNerve
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.RigidLiftNaturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller arrow of Γ-spaces with rigid sections

For a field `F`, `rigSObjF F` is the normalized Γ-space with rigid sections (`normGraded`, `normRigS`) of
the `F`-point functor `E0F F : X ↦ Hom(Spec F, X)` on simplicial `ℤ`-schemes, for the `(S, N)` system
(`basepointFixed_SN`, `constSymm_SN`). The Teichmüller maps of full and rigid nerve points (`teichDiag`,
`teichRigPts`) are natural in every structural map: May pieces (`teichST_piece`), rigid-category maps
(`teichST_rig`), insertions (`teichST_ins`) and rigid May lifts (`teichST_fdRig`). They therefore form a
`StructTrans` (`teichST`) and give the morphism of `RigSObj`
`teichRigS : rigSObjF \overline{𝔽}_q ⟶ rigSObjF ℂ`, whose section maps are the normalized `teichRigPts`.
-/

universe v

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- The full subcategory of all simplicial `ℤ`-schemes over `Spec ℤ`. -/
abbrev CT : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB) := ⊤

lemma hDT : ∀ {n : ℕ} (J : Fin n → ℕ), CT (diagN PZ J) := fun _ => trivial
lemma hRT : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), CT (rigN PZ J S) := fun _ _ => trivial
lemma hTT : CT ptSimp := trivial

/-- **The `F`-point functor** `X ↦ X(F) = Hom(Spec F, X)` on simplicial `ℤ`-schemes. -/
abbrev E0F (F : Type) [Field F] : CT.FullSubcategory ⥤ SSet.{0} :=
  CT.ι ⋙ (Functor.whiskeringRight _ _ _).obj (coyoneda.obj (op (TF F)))

/-- The (unique) vertex of the points of the terminal nerve. -/
def eF (F : Type) [Field F] : ((E0F F).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) := toUnit (TF F)

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

lemma teichDiag_eqToHom {n : ℕ} {J J' : Fin n → ℕ} (h : J = J') :
    Functor.whiskerRight (eqToHom (congrArg (diagN PZ) h)) (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichDiag E J' =
      teichDiag E J ≫ Functor.whiskerRight (eqToHom (congrArg (diagN PZ) h)) (coyoneda.obj (op (TF ℂ))) := by
  subst h; simp

lemma teichRigPts_eqToHom {n : ℕ} {J J' : Fin n → ℕ} {S S' : Finset (Fin n)} (hJ : J = J') (hS : S = S')
    (h : rigN PZ J S = rigN PZ J' S') :
    Functor.whiskerRight (eqToHom h) (coyoneda.obj (op (TF (Fqbar q)))) ≫ teichRigPts E J' S' =
      teichRigPts E J S ≫ Functor.whiskerRight (eqToHom h) (coyoneda.obj (op (TF ℂ))) := by
  subst hJ hS; simp

lemma E0F_map (F : Type) [Field F] {X Y : CT.FullSubcategory} (f : X ⟶ Y) :
    (E0F F).map f = Functor.whiskerRight f.hom (coyoneda.obj (op (TF F))) := rfl

private lemma E0F_comp_sq {F F' : Type} [Field F] [Field F'] {X Y : CT.FullSubcategory}
    {Z : SimplexCategoryᵒᵖ ⥤ Over ZB} {g : X ⟶ Y} {a : X.obj ⟶ Z} {e : Z ⟶ Y.obj}
    {tX : X.obj ⋙ coyoneda.obj (op (TF F)) ⟶ X.obj ⋙ coyoneda.obj (op (TF F'))}
    {tZ : Z ⋙ coyoneda.obj (op (TF F)) ⟶ Z ⋙ coyoneda.obj (op (TF F'))}
    {tY : Y.obj ⋙ coyoneda.obj (op (TF F)) ⟶ Y.obj ⋙ coyoneda.obj (op (TF F'))}
    (h1 : Functor.whiskerRight a (coyoneda.obj (op (TF F))) ≫ tZ =
      tX ≫ Functor.whiskerRight a (coyoneda.obj (op (TF F'))))
    (h2 : Functor.whiskerRight e (coyoneda.obj (op (TF F))) ≫ tY =
      tZ ≫ Functor.whiskerRight e (coyoneda.obj (op (TF F'))))
    (hg : g.hom = a ≫ e) : (E0F F).map g ≫ tY = tX ≫ (E0F F').map g := by
  rw [E0F_map, E0F_map, hg, Functor.whiskerRight_comp, Functor.whiskerRight_comp, Category.assoc, h2,
    ← Category.assoc, h1, Category.assoc]

lemma teichST_piece {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    (E0F (Fqbar q)).map (pieceC PZ CT hDT f a) ≫ teichDiag E (vecI (MonoidGamma.push f a)) =
      teichDiag E (vecI a) ≫ (E0F ℂ).map (pieceC PZ CT hDT f a) :=
  E0F_comp_sq (teichDiag_diagMap E (vecI a) (toPtMap f)) (teichDiag_eqToHom E (vecI_push f a)) rfl

lemma teichST_rig (n : ℕ) (I : Vec n) {S T : RS n} (f : S ⟶ T) :
    (E0F (Fqbar q)).map ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map f) ≫
        teichRigPts E (vecI I) (nz T.carrier) =
      teichRigPts E (vecI I) (nz S.carrier) ≫ (E0F ℂ).map ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map f) :=
  teichRigPts_rig (vecI I) E _ _

lemma teichST_ins {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    (E0F (Fqbar q)).map (insCF CT hDT hRT (basepointFixed_SN ZB) J R) ≫ teichDiag E J =
      teichRigPts E J R ≫ (E0F ℂ).map (insCF CT hDT hRT (basepointFixed_SN ZB) J R) :=
  (congrArg (CategoryStruct.comp _) (teichRigPts_univ E J).symm).trans (teichRigPts_ins E J R Finset.univ)

lemma teichST_fdRig {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (E0F (Fqbar q)).map (fdRigC CT hRT (basepointFixed_SN ZB) d I U) ≫
        teichRigPts E (vecI (MonoidGamma.push d I)) (nz (imageRS d I U).carrier) =
      teichRigPts E (vecI I) (nz U.carrier) ≫ (E0F ℂ).map (fdRigC CT hRT (basepointFixed_SN ZB) d I U) :=
  E0F_comp_sq (teichRigPts_fdRig E (vecI I) (toPtMap d) (nz U.carrier))
    (teichRigPts_eqToHom E (vecI_push d I) (nz_imageRS d I U) (rigN_img PZ d I U)) rfl

/-- **The Teichmüller family is natural in every structural map** of the full and rigid nerves. -/
def teichST : StructTrans CT hDT hRT (basepointFixed_SN ZB) (E0F (Fqbar q)) (E0F ℂ) where
  appF J := teichDiag E J
  appR J S := teichRigPts E J S
  nat_piece f a := teichST_piece E f a
  nat_rig n I _ _ f := teichST_rig E n I f
  nat_ins J R := teichST_ins E J R
  nat_fdRig d I U := teichST_fdRig E d I U

/-- **The Γ-space with rigid sections of `F`-points of the `(S, N)` system** (the normalized `normRigS` of the
point functor `E0F F`, with the vertex of the terminal nerve). -/
abbrev rigSObjF (F : Type) [Field F] : RigSObj.{0} :=
  ⟨normGraded PZ CT hDT (E0F F) hTT (eF F),
    normRigS CT hDT (E0F F) hTT (eF F) hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

theorem teichRigS_secMap_app (n : ℕ) (I : Vec n) (S : RS n) :
    ((structSecMap (teichST E) n I).app S : (E0F (Fqbar q)).obj (rigC PZ CT hRT (vecI I) (nz S.carrier)) ⟶
      (E0F ℂ).obj (rigC PZ CT hRT (vecI I) (nz S.carrier))) = teichRigPts E (vecI I) (nz S.carrier) := rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
