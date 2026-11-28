module

public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness is preserved by isomorphisms of Γ-spaces

* `powMap`, `powIso`: the `n`-th power of a map, respectively of an isomorphism, of simplicial sets;
* `compIso e n`: the component at `𝐧` of an isomorphism `e` of Γ-spaces, on underlying simplicial
  sets;
* `segal_square e n`: the actual Segal square for any isomorphism of Γ-spaces, in every rank;
* `isSpecial_of_iso`: specialness is preserved by isomorphisms.

No fibrancy, contractibility or cofibration hypothesis is used.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.ChosenPoint

variable (E : GammaSpace.{u})

/-! ### Segal maps -/

/-- The power of a map of simplicial sets. -/
def powMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) : SSetPow X n ⟶ SSetPow Y n where
  app K := TypeCat.ofHom fun x i => f.app K (x i)
  naturality K L θ := by
    ext x
    funext i
    exact NatTrans.naturality_apply f θ (x i)

/-- The power of an isomorphism. -/
def powIso {X Y : SSet.{u}} (e : X ≅ Y) (n : ℕ) : SSetPow X n ≅ SSetPow Y n where
  hom := powMap e.hom n
  inv := powMap e.inv n
  hom_inv_id := by
    ext K x
    funext i
    exact ConcreteCategory.congr_hom (congrArg (fun g : X ⟶ X => g.app K) e.hom_inv_id) (x i)
  inv_hom_id := by
    ext K x
    funext i
    exact ConcreteCategory.congr_hom (congrArg (fun g : Y ⟶ Y => g.app K) e.inv_hom_id) (x i)

/-- The component of a Γ-space isomorphism at `𝐧`, on underlying simplicial sets. -/
def compIso {A B : GammaSpace.{u}} (e : A ≅ B) (n : ℕ) :
    PtSSet.toSSet.obj (A.obj.obj (FinPt.of n)) ≅ PtSSet.toSSet.obj (B.obj.obj (FinPt.of n)) :=
  PtSSet.toSSet.mapIso (((ObjectProperty.ι _).mapIso e).app (FinPt.of n))

/-- **The actual Segal square** for every isomorphism of Γ-spaces and every rank. -/
theorem segal_square {A B : GammaSpace.{u}} (e : A ≅ B) (n : ℕ) :
    A.segalMap n ≫ (powIso (compIso e 1) n).hom = (compIso e n).hom ≫ B.segalMap n := by
  ext K x
  funext i
  change ((e.hom.hom.app (FinPt.of 1)).app K).toFun (A.act (FinPt.proj n i) K x) =
    B.act (FinPt.proj n i) K (((e.hom.hom.app (FinPt.of n)).app K).toFun x)
  exact congrFun (congrArg Pointed.Hom.toFun (congrArg (fun t => NatTrans.app t K)
    (e.hom.hom.naturality (FinPt.proj n i)))) x

/-- **Specialness is preserved by isomorphisms.** -/
theorem isSpecial_of_iso {A B : GammaSpace.{u}} (e : A ≅ B) (hA : A.IsSpecial) : B.IsSpecial := fun n => by
  have h1 : SSetW.IsWeakEquivalence ((compIso e n).hom ≫ B.segalMap n) := by
    rw [← segal_square]
    exact (hA n).comp (SSetW.isWeakEquivalence_of_isIso _)
  have h2 : B.segalMap n = (compIso e n).inv ≫ (compIso e n).hom ≫ B.segalMap n := by
    rw [Iso.inv_hom_id_assoc]
  rw [h2]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp h1

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.ChosenPoint
