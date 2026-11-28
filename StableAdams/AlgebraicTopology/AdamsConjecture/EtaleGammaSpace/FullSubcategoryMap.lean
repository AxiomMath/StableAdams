module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.FullSubcategoryNormalized
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.LocallyFiniteTypeDomain
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.ActionNerveQuasiProjective
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transformations of the full-domain algebraic Γ-space, and the locally-finite-type domain

On an arbitrary full subcategory `C` (witnesses `hT`, `hD`, `hR`) with an unbased `E0 : C ⥤ SSet.{v}`:

* **transformations**: `preGammaMap α` for every `α : E0 ⟶ E0'` (no vertex preservation), and the
  induced maps of normalized Γ-spaces for arbitrary vertices `normGammaMap`, which preserve the rank
  grading (`normGammaMap_grade`);
* **the `Spec ℂ`, locally-finite-type application**: `lftC` with the witnesses `lft_hT`, `lft_hD`, `lft_hR`
  (from `GoodFactors`, i.e. every degree of every `D_I`, `D_I^S` locally of finite type).
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories

namespace FullDomain

open GradedPermCat StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B))
  (hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)) (E0 : C.FullSubcategory ⥤ SSet.{v})

/-! ### Transformations of `E0` (no vertex preservation) -/

variable {E0} {E0' : C.FullSubcategory ⥤ SSet.{v}} (α : E0 ⟶ E0')

/-- The induced map of unbased diagrams, summandwise `α`. -/
def preGammaMap : preGamma P C hD E0 ⟶ preGamma P C hD E0' where
  app X :=
    { app := fun k => TypeCat.ofHom fun p => ⟨p.1, (α.app _).app k p.2⟩
      naturality := fun k k' θ => ConcreteCategory.hom_ext _ _ fun p => by
        obtain ⟨a, x⟩ := p
        exact congrArg (Sigma.mk a) (NatTrans.naturality_apply (α.app _) θ x) }
  naturality X Y f := NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk _) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _))
      (α.naturality (pieceC P C hD f a))) x))

lemma preGammaMap_app {X : FinPt} (k : SimplexCategoryᵒᵖ) (p : Summ P C hD E0 X k) :
    (((preGammaMap P C hD α).app X).app k p) = ⟨p.1, (α.app _).app k p.2⟩ := rfl

/-- The induced map of normalized Γ-spaces, for arbitrary (unrelated) vertices. -/
def normGammaMap (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
    (e' : (E0'.obj (termC C hT)).obj (op (SimplexCategory.mk 0))) :
    normGammaC P C hD E0 hT e ⟶ normGammaC P C hD E0' hT e' :=
  ObjectProperty.homMk (EtGamma.normMap _ _ (preGammaMap P C hD α))

/-- The induced maps preserve the rank grading. -/
theorem normGammaMap_grade (hT : C ptSimp) (e : (E0.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
    (e' : (E0'.obj (termC C hT)).obj (op (SimplexCategory.mk 0))) (n : ℕ) (k : SimplexCategoryᵒᵖ)
    (q : EtGamma.NLevel (preGamma P C hD E0) (FinPt.of n) k) :
    (normGraded P C hD E0' hT e').grade n k ((((normGammaMap P C hD α hT e e').hom.app _).app k).toFun q) =
      (normGraded P C hD E0 hT e).grade n k q := by
  induction q using Quot.ind with | mk p => rfl

/-! ### The `Spec ℂ` application on schemes locally of finite type -/

section lft

variable (P : GradedPermCat (Over specC)) (hP : GoodFactors P)

/-- The locally-finite-type full subcategory. -/
abbrev lftC : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over specC) := EtGamma.IsLFT

theorem lft_hT : lftC ptSimp := fun _ => by
  show LocallyOfFiniteType (𝟙 _)
  infer_instance

include hP in
theorem lft_hD {n : ℕ} (J : Fin n → ℕ) : lftC (diagN P J) := EtGamma.lft_rigN P hP J Finset.univ

include hP in
theorem lft_hR {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) : lftC (rigN P J S) := EtGamma.lft_rigN P hP J S

end lft

end FullDomain

end StableAdams.AlgebraicPermutativeCategories
