module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryNormalized
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.OnePointSchemePoints
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# Nerve maps and graded maps induced by functors of graded permutative categories, on any domain

For a functor `F : P ⟶ Q` of graded permutative categories over `ZB` and a domain `C` containing the
full and rigid nerves of `P` and `Q`:

* `homRCC`, `homFCC`: the maps of rigid and of full nerves given by `homDiag F`, in `C`. They
  commute with the piece maps `pieceC` of the full nerves (`homFCC_pieceC`), with the maps `insCF`
  from the rigid nerves to the full nerves (`homRCC_insCF`) and with the rigid maps
  (`homRCC_rigid`);
* `preHomCC`, `normHomCC`, `gradedHomCC`: for a functor `E` from `C` to simplicial sets, the induced
  map of unbased Γ-diagrams, the induced map of normalized Γ-spaces, and that map as a
  grade-preserving map.

`zRigHomC` is the map of normalized Γ-spaces with rigid sections with base map `gradedHomCC` and
section maps the collapsed `E(homRCC)`.
-/

universe v

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
 StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

variable {P Q : GradedPermCat (Over ZB)} (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over ZB))
  (hDP : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (hRP : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S))
  (hDQ : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN Q J)) (hRQ : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN Q J S))
  (F : GradedPermCat.Hom P Q)

/-- `homDiag` commutes with the transports along an equation of gradings. -/
lemma homDiag_eqToHomG {n : ℕ} {J J' : Fin n → ℕ} (h : J = J') (hA : diagN P J = diagN P J')
    (hB : diagN Q J = diagN Q J') :
    homDiag F J Finset.univ ≫ eqToHom hB = eqToHom hA ≫ homDiag F J' Finset.univ := by
  subst h
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]

/-- The induced map of rigid nerves, in `C`. -/
abbrev homRCC {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : rigC P C hRP J S ⟶ rigC Q C hRQ J S :=
  ObjectProperty.homMk (homDiag F J S)

/-- The induced map of full nerves, in `C`. -/
abbrev homFCC {n : ℕ} (J : Fin n → ℕ) : fullC P C hDP J ⟶ fullC Q C hDQ J :=
  ObjectProperty.homMk (homDiag F J Finset.univ)

theorem homFCC_pieceC {X Y : FinPt} (f : X ⟶ Y) (a : MonoidGamma.Vec ℕ X) :
    homFCC C hDP hDQ F (vecI a) ≫ pieceC Q C hDQ f a =
      pieceC P C hDP f a ≫ homFCC C hDP hDQ F (vecI (MonoidGamma.push f a)) :=
  ObjectProperty.hom_ext _ (by
    show homDiag F (vecI a) Finset.univ ≫ (diagMap Q (vecI a) (toPtMap f) ≫ eqToHom _) =
      (diagMap P (vecI a) (toPtMap f) ≫ eqToHom _) ≫ homDiag F _ Finset.univ
    rw [← Category.assoc, diagMap, diagMap, homDiag_fd, Category.assoc, Category.assoc]
    congr 1
    exact homDiag_eqToHomG F (vecI_push f a) _ _)

variable (hpP : P.BasepointFixed) (hpQ : Q.BasepointFixed)

theorem homRCC_insCF {n : ℕ} (J : Fin n → ℕ) (R : Finset (Fin n)) :
    homRCC C hRP hRQ F J R ≫ insCF C hDQ hRQ hpQ J R = insCF C hDP hRP hpP J R ≫ homFCC C hDP hDQ F J :=
  ObjectProperty.hom_ext _ (homDiag_ins F J hpP hpQ R Finset.univ).symm

theorem homRCC_rigid {n : ℕ} (J : Fin n → ℕ) {S T : RS n} (g : S ⟶ T) :
    (rigidNerveC C hRP hpP J).map g ≫ homRCC C hRP hRQ F J (nz T.carrier) =
      homRCC C hRP hRQ F J (nz S.carrier) ≫ (rigidNerveC C hRQ hpQ J).map g := by
  apply ObjectProperty.hom_ext
  change (rigCoord P hpP J _ _).diagHom ≫ homDiag F J _ = homDiag F J _ ≫ (rigCoord Q hpQ J _ _).diagHom
  rw [rigCoord, rigCoord, SimplicialCoordFunctor.diagHom_comp, SimplicialCoordFunctor.diagHom_comp,
    Category.assoc, homDiag_ins F J hpP hpQ, ← Category.assoc, homDiag_retr, Category.assoc]

variable (E : C.FullSubcategory ⥤ SSet.{v})

/-- `E` of the induced nerve maps on the summands. -/
def preHomCCFun (X : FinPt) (k : SimplexCategoryᵒᵖ) :
    FullDomain.Summ P C hDP E X k → FullDomain.Summ Q C hDQ E X k :=
  fun p => ⟨p.1, (E.map (homFCC C hDP hDQ F (vecI p.1))).app k p.2⟩

/-- **The induced map of unbased Γ-diagrams.** -/
def preHomCC : FullDomain.preGamma P C hDP E ⟶ FullDomain.preGamma Q C hDQ E where
  app X :=
    { app := fun k => TypeCat.ofHom (preHomCCFun C hDP hDQ F E X k)
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (fun y => (⟨a, y⟩ : FullDomain.Summ Q C hDQ E X k'))
          (NatTrans.naturality_apply (E.map (homFCC C hDP hDQ F (vecI a))) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    show (⟨MonoidGamma.push f a, (E.map (homFCC C hDP hDQ F _)).app k ((E.map (pieceC P C _ f a)).app k x)⟩ :
        FullDomain.Summ Q C hDQ E Y k) =
      ⟨MonoidGamma.push f a, (E.map (pieceC Q C _ f a)).app k ((E.map (homFCC C hDP hDQ F _)).app k x)⟩
    rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, ← E.map_comp, ← E.map_comp, homFCC_pieceC])

variable (hT : C ptSimp) (e : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (e' : (E.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))

/-- **The induced map of normalized Γ-spaces.** -/
def normHomCC : normGammaC P C hDP E hT e ⟶ normGammaC Q C hDQ E hT e' :=
  ObjectProperty.homMk (EtGamma.normMap (zeroFam P C hDP E hT e) (zeroFam Q C hDQ E hT e') (preHomCC C hDP hDQ F E))

/-- **The grade-preserving map.** -/
def gradedHomCC : GradedHom (normGraded P C hDP E hT e) (normGraded Q C hDQ E hT e') :=
  ⟨normHomCC C hDP hDQ F E hT e e', fun n K q => by
    induction q using Quot.ind with
    | mk p => obtain ⟨a, x⟩ := p; rfl⟩

end StableAdams.ArithmeticFractureSquare.PointNerve
