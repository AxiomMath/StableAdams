module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.FixedGradingModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.DegreeComponents
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.PrincipalPieces
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.QuasiProjective.FixedDegreeModels
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finiteness and quasi-projectivity of the fixed-index action nerves
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B : Scheme.{0}}

/-- An object over `B` that is a finite coproduct of paper pieces. -/
def GoodOver (X : Over B) : Prop := IsFinCoprod B (IsPaperPiece B) X.hom

lemma goodOver_unit : GoodOver (𝟙_ (Over B)) := IsFinCoprod.piece IsPaperPiece.base

lemma goodOver_tensor {X Y : Over B} (hX : GoodOver X) (hY : GoodOver Y) : GoodOver (X ⊗ Y) :=
  IsFinCoprod.prod (fun h h' => IsPaperPiece.prod h h') hX hY

lemma goodOver_iso {X Y : Over B} (e : X ≅ Y) (hY : GoodOver Y) : GoodOver X :=
  (IsFinCoprod.iso ((Over.forget B).mapIso e) hY).of_eq (Over.w e.hom)

lemma goodOver_finProd : ∀ {m : ℕ} (f : Fin m → Over B), (∀ k, GoodOver (f k)) → GoodOver (finProd m f)
  | 0, _, _ => goodOver_unit
  | _ + 1, f, h => goodOver_tensor (h 0) (goodOver_finProd (fun k => f k.succ) fun k => h k.succ)

/-- The categorical power is the iterated binary power. -/
noncomputable def piIsoFinProd {m : ℕ} (f : Fin m → Over B) : ∏ᶜ f ≅ finProd m f where
  hom := finLift f fun k => Pi.π f k
  inv := Pi.lift fun k => finπ f k
  hom_inv_id := Pi.hom_ext _ _ fun k => by simp [finLift_π]
  inv_hom_id := finProd_ext f fun k => by simp [finLift_π]

lemma goodOver_pi {m : ℕ} (f : Fin m → Over B) (h : ∀ k, GoodOver (f k)) : GoodOver (∏ᶜ f) :=
  goodOver_iso (piIsoFinProd f) (goodOver_finProd f h)

namespace GradedPermCat

/-- A graded permutative category whose sphere and group factors are finite coproducts of paper
pieces. -/
def GoodFactors (P : GradedPermCat (Over B)) : Prop :=
  (∀ i s, GoodOver ((P.X i).obj s)) ∧ ∀ i, GoodOver (P.G i)

variable {P : GradedPermCat (Over B)} {n : ℕ}

theorem goodOver_nerve (hP : GoodFactors P) (I : Fin n → ℕ) (s : SimplexCategoryᵒᵖ) (S : Finset (Fin n)) (r : ℕ) :
    GoodOver (nerveObj (P.OIS I s S) (P.KI I) r) :=
  goodOver_tensor
    (goodOver_tensor (goodOver_finProd _ fun _ => hP.1 _ _) (goodOver_finProd _ fun _ => hP.2 _))
    (goodOver_pi _ fun _ => goodOver_tensor (goodOver_finProd _ fun _ => hP.2 _)
      (goodOver_finProd _ fun _ => hP.2 _))

lemma goodFactors_DGL : GoodFactors fixedDGL :=
  ⟨fun i s => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.D (a + 1) s.unop),
   fun i => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.GL (a + 1))⟩

lemma goodFactors_EN : GoodFactors fixedEN :=
  ⟨fun i s => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.E (a + 1) s.unop),
   fun i => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.N (a + 1))⟩

lemma goodFactors_SN : GoodFactors fixedSN :=
  ⟨fun i s => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.S (a + 1) s.unop),
   fun i => match i with
    | 0 => goodOver_unit
    | a + 1 => SphereFactor.finCoprod (.N (a + 1))⟩

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
