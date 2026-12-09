module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.LabelProjection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.NormalizerZeroSection
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Group coordinates of the labels and the full rank-one support

For a grading `J : Fin n → ℕ`:

* `kFst`, `compHom`: group coordinates of the labels `K_J(ℂ) ⟶ ∏_t N_{J t}(ℂ)` and the complement
  restriction, both continuous;
* **`anEmptyToBG_label`** (`rfl`): `anEmptyToBG` is `labelSS J ∅` followed by `B(compHom ∘ kFst)`.

At the frame grade `rankOneGrade` and full support `rankOneSupport`
(`nz_rankOneSupport : nz = univ`):

* `k0`: the unique sphere coordinate of the full support (`subsingleton_fullIdx`);
* `isEmpty_compFull`, `subsingleton_compFull`: the complement of the full support is empty and
  its complementary group is trivial.

Generic: `dsm_comp` (`diagSingMap` preserves composition) and `collapse_iso_natural` (the inactive
collapse isomorphism `collapseIsoOfNot` is natural).
-/

open CategoryTheory CategoryTheory.Limits Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.RankOneFiberDegree StableAdams.AlgebraicPermutativeCategories.BlockPres
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

set_option maxHeartbeats 4000000

variable {n : ℕ} (J : Fin n → ℕ)

/-! ### Group coordinates of the labels -/

/-- The singleton group coordinates of the labels `K_J(ℂ) ⟶ ∏_t N_{J t}(ℂ)`. -/
def kFst : Pt (fixedSN.KI J).hom →* ∀ t, fixedSN.GP (J t) where
  toFun g := (kiPt J g).1
  map_one' := congrArg Prod.fst (kiPt_one J)
  map_mul' g h := congrArg Prod.fst (kiPt_mul J g h)

theorem continuous_kFst : Continuous (kFst J) := continuous_fst.comp (kiPt J).continuous

/-- Restriction to the complement of a support. -/
def compHom (S : Finset (Fin n)) : (∀ t, fixedSN.GP (J t)) →* anCompGroup fixedSN J S where
  toFun g t := g t.1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem continuous_compHom (S : Finset (Fin n)) : Continuous (compHom J S) :=
  continuous_pi fun t => continuous_apply t.1

/-- **The zero-support map `anEmptyToBG` is the label projection followed by the complementary coordinates.** -/
theorem anEmptyToBG_label : anEmptyToBG J =
    labelSS J ∅ ≫ diagSingMap (homCoord ((compHom J ∅).comp (kFst J))
      ((continuous_compHom J ∅).comp (continuous_kFst J))).topDiagHom := rfl

/-! ### Bar maps of group coordinates -/

lemma dsm_comp {Y Y' Y'' : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (f : Y ⟶ Y') (g : Y' ⟶ Y'') :
    diagSingMap (f ≫ g) = diagSingMap f ≫ diagSingMap g :=
  (congrArg bisimplicialDiag.map (Functor.whiskerRight_comp _ _ _)).trans (bisimplicialDiag.map_comp _ _)

/-! ### The rank-one grade -/

theorem nz_rankOneSupport : nz rankOneSupport.carrier = Finset.univ := by
  ext t
  simp [nz, rankOneSupport]

instance subsingleton_fullIdx : Subsingleton (Fin (nz rankOneSupport.carrier).card) :=
  Fin.subsingleton_iff_le_one.2 ((Finset.card_le_univ _).trans (by simp))

/-- The unique sphere coordinate of the full rank-one support. -/
def k0 : Fin (nz rankOneSupport.carrier).card := ⟨0, by rw [nz_rankOneSupport]; simp⟩

/-! ### Naturality of the inactive collapse -/

theorem collapse_iso_natural {c : Prop} (hc : ¬ c) {X Y : SSet.{1}} (f : X ⟶ Y) :
    (collapseF c).map f ≫ (collapseIsoOfNot hc Y).hom = (collapseIsoOfNot hc X).hom ≫ f :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => by
    induction q using Quot.ind with | mk x => rfl)

/-! ### The complementary group of the full support is trivial -/

instance isEmpty_compFull : IsEmpty {t : Fin 1 // t ∉ nz rankOneSupport.carrier} :=
  ⟨fun t => t.2 (by have h := Finset.mem_univ (t : Fin 1); rwa [← nz_rankOneSupport] at h)⟩

instance subsingleton_compFull : Subsingleton (anCompGroup fixedSN (vecI rankOneGrade) (nz rankOneSupport.carrier)) :=
  inferInstanceAs (Subsingleton (∀ _t : {t : Fin 1 // t ∉ nz rankOneSupport.carrier}, _))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
