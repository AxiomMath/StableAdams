module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of rigid Čech types over arbitrary maps of simplicial schemes

A family of degreewise rigid-cover maps `A_n ⟶ S_n` over a map `χ : Z ⟶ X` of simplicial schemes
induces a map `Z_ret(A) ⟶ X_ret(S)`. Since rigid-cover maps over a fixed base map are unique,
this map depends only on `χ`, and these maps compose. The pullback maps
`rigidCechTypeMap φ` are the case of the canonical maps `φ^* S ⟶ S`.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

open StableAdams.AlgebraicPermutativeCategories

variable {Ω : Type u} [Field Ω]

namespace RigidCover

variable {X Y Z : Scheme.{u}}

lemma total_eq_of_eq {f f' : X ⟶ Y} (hf : f = f') {A : RigidCover Ω X} {B : RigidCover Ω Y}
    (φ : RigidCover.HomOver f A B) (ψ : RigidCover.HomOver f' A B) : φ.total = ψ.total := by
  subst hf
  rw [Subsingleton.elim φ ψ]

lemma total_comp {f : X ⟶ Y} {g : Y ⟶ Z} {A : RigidCover Ω X} {B : RigidCover Ω Y}
    {C : RigidCover Ω Z} (φ : RigidCover.HomOver f A B) (ψ : RigidCover.HomOver g B C) :
    (φ.comp ψ).total = φ.total ≫ ψ.total := by
  refine Sigma.hom_ext _ _ fun x => ?_
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total_assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total]
  simp only [RigidCover.HomOver.comp, Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.transport_ι]

end RigidCover

namespace SimplicialRigidCover

variable {X Y Z : SimplicialObject Scheme.{u}}

/-- The arrow map induced by degreewise rigid-cover maps over a simplicial map. -/
noncomputable def arrowsOver (χ : Z ⟶ X) (A : SimplicialRigidCover Ω Z)
    (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (S.cover n)) :
    @Quiver.Hom (SimplexCategoryᵒᵖ ⥤ Arrow Scheme.{u}) Functor.category.toQuiver
      A.arrows S.arrows where
  app n := Arrow.homMk (h n.unop).total (χ.app n) (by simp [SimplicialRigidCover.arrows])
  naturality {m n} β := by
    refine Arrow.hom_ext _ _ ?_ (χ.naturality β)
    change (A.str β.unop).total ≫ (h n.unop).total = (h m.unop).total ≫ (S.str β.unop).total
    rw [← RigidCover.total_comp, ← RigidCover.total_comp]
    exact RigidCover.total_eq_of_eq (χ.naturality β) _ _

/-- The functor from simplicial arrows to simplicial sets: Čech nerves, diagonal, `π₀`. -/
noncomputable abbrev cechDiagPi0 : (SimplexCategoryᵒᵖ ⥤ Arrow Scheme.{u}) ⥤ SSet.{u} :=
  (Functor.whiskeringRight _ _ _).obj SimplicialObject.cechNerve ⋙
    bisimplicialDiag ⋙ (Functor.whiskeringRight _ _ _).obj pi0

lemma rigidCechType_eq (X : SimplicialObject Scheme.{u}) :
    SimplicialRigidCover.rigidCechType Ω X = SimplicialRigidCover.arrowsFunctor ⋙ cechDiagPi0 :=
  rfl

/-- The map of rigid Čech types induced by degreewise rigid-cover maps over `χ`. -/
noncomputable def retOver (χ : Z ⟶ X) (A : SimplicialRigidCover Ω Z)
    (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (S.cover n)) :
    (SimplicialRigidCover.rigidCechType Ω Z).obj A ⟶ (SimplicialRigidCover.rigidCechType Ω X).obj S :=
  cechDiagPi0.map (arrowsOver χ A S h)

lemma arrowsOver_eq_of_eq {χ χ' : Z ⟶ X} (hχ : χ = χ') (A : SimplicialRigidCover Ω Z)
    (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (S.cover n))
    (h' : ∀ n : SimplexCategory, RigidCover.HomOver (χ'.app (op n)) (A.cover n) (S.cover n)) :
    arrowsOver χ A S h = arrowsOver χ' A S h' := by
  subst hχ
  congr
  funext n
  exact Subsingleton.elim _ _

/-- `retOver` depends only on the base map. -/
lemma retOver_eq_of_eq {χ χ' : Z ⟶ X} (hχ : χ = χ') (A : SimplicialRigidCover Ω Z)
    (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (A.cover n) (S.cover n))
    (h' : ∀ n : SimplexCategory, RigidCover.HomOver (χ'.app (op n)) (A.cover n) (S.cover n)) :
    retOver χ A S h = retOver χ' A S h' := by
  rw [retOver, retOver, arrowsOver_eq_of_eq hχ A S h h']

/-- `retOver` is compatible with composition. -/
lemma retOver_comp (χ : Y ⟶ X) (ψ : Z ⟶ Y) (A : SimplicialRigidCover Ω Z)
    (B : SimplicialRigidCover Ω Y) (S : SimplicialRigidCover Ω X)
    (h : ∀ n : SimplexCategory, RigidCover.HomOver (ψ.app (op n)) (A.cover n) (B.cover n))
    (h' : ∀ n : SimplexCategory, RigidCover.HomOver (χ.app (op n)) (B.cover n) (S.cover n))
    (h'' : ∀ n : SimplexCategory,
      RigidCover.HomOver ((ψ ≫ χ).app (op n)) (A.cover n) (S.cover n)) :
    retOver ψ A B h ≫ retOver χ B S h' = retOver (ψ ≫ χ) A S h'' := by
  refine (cechDiagPi0.{u}.map_comp (arrowsOver ψ A B h) (arrowsOver χ B S h')).symm.trans
    (congrArg (fun f => cechDiagPi0.{u}.map f) ?_)
  apply NatTrans.ext
  funext n
  refine Arrow.hom_ext (T := Scheme.{u}) _ _ ?_ rfl
  change (h n.unop).total ≫ (h' n.unop).total = (h'' n.unop).total
  rw [← RigidCover.total_comp]
  exact RigidCover.total_eq_of_eq (by simp) _ _

end SimplicialRigidCover

end StableAdams.EtaleHomotopyType
