module

public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Restriction
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CoreProduct
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification CTest
open StableAdams.PicardGammaSpace.FullRestriction

namespace StableAdams.PicardGammaSpace.FullProducts

noncomputable section
universe u

variable {I : Type} (F : I → SSet.{u}) (Q : ∀ i, (F i) _⦋0⦌ → Prop)

def predicate (y : (∏ᶜ F : SSet.{u}) _⦋0⦌) : Prop :=
  ∀ i, Q i ((Pi.π F i).app _ y)

def toProduct : (TermFam.full (predicate F Q) : SSet.{u}) ⟶
    ∏ᶜ fun i => (TermFam.full (Q i) : SSet.{u}) :=
  Pi.lift fun i => fullMap (Pi.π F i) (predicate F Q) (Q i) fun _ h => h i

def fromProduct : (∏ᶜ fun i => (TermFam.full (Q i) : SSet.{u})) ⟶
    (TermFam.full (predicate F Q) : SSet.{u}) :=
  liftFull (Limits.Pi.map fun i => (TermFam.full (Q i)).ι) (predicate F Q) (by
    intro x i
    have h := congrArg (fun m => m.app (op ⦋0⦌) x)
      (Limits.Pi.map_π (fun i => (TermFam.full (Q i)).ι) i)
    change (Pi.π F i).app _ ((Limits.Pi.map fun i => (TermFam.full (Q i)).ι).app _ x) =
      ((Pi.π (fun i => (TermFam.full (Q i) : SSet.{u})) i).app _ x).1 at h
    rw [h]
    exact (TermFam.mem_full_zero_iff _).1
      ((Pi.π (fun i => (TermFam.full (Q i) : SSet.{u})) i).app _ x).2)

@[reassoc (attr := simp)]
theorem fromProduct_ι :
    fromProduct F Q ≫ (TermFam.full (predicate F Q)).ι =
      Limits.Pi.map fun i => (TermFam.full (Q i)).ι := rfl

@[reassoc (attr := simp)]
theorem toProduct_π (i : I) :
    toProduct F Q ≫ Pi.π (fun j => (TermFam.full (Q j) : SSet.{u})) i =
      fullMap (Pi.π F i) (predicate F Q) (Q i) (fun _ h => h i) :=
  Pi.lift_comp_π _ _

def fullProductIso : (TermFam.full (predicate F Q) : SSet.{u}) ≅
    (∏ᶜ fun i => (TermFam.full (Q i) : SSet.{u})) where
  hom := toProduct F Q
  inv := fromProduct F Q
  hom_inv_id := by
    rw [← cancel_mono (TermFam.full (predicate F Q)).ι, Category.assoc,
      fromProduct_ι, Category.id_comp]
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, toProduct_π, fullMap_ι]
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, toProduct_π, Category.id_comp]
    rw [← cancel_mono (TermFam.full (Q i)).ι, Category.assoc, fullMap_ι,
      ← Category.assoc, fromProduct_ι, Limits.Pi.map_π]

attribute [local instance] CoreProducts.pi_quasicategory

theorem predicate_saturated [∀ i, (F i).Quasicategory]
    (hQ : ∀ i y y', EqRel (F i) y y' → Q i y → Q i y') :
    ∀ y y', EqRel (∏ᶜ F : SSet.{u}) y y' →
      predicate F Q y → predicate F Q y' := by
  intro y y' he hy i
  exact hQ i _ _ (CTest.eqRel_map (Pi.π F i) he) (hy i)

theorem predicate_lift {X : SSet.{u}} (f : ∀ i, X ⟶ F i) (x : X _⦋0⦌) :
    predicate F Q ((Pi.lift f).app _ x) ↔ ∀ i, Q i ((f i).app _ x) := by
  have h (i : I) :
      (Pi.π F i).app _ ((Pi.lift f).app _ x) = (f i).app _ x :=
    congrArg (fun m => m.app (op ⦋0⦌) x) (Pi.lift_comp_π f i)
  simp only [predicate, h]

theorem fullTuple_catEquiv [∀ i, (F i).Quasicategory]
    {X : SSet.{u}} [X.Quasicategory]
    (f : ∀ i, X ⟶ F i) (hf : JInv.IsCatEquivJ (Pi.lift f))
    (P : X _⦋0⦌ → Prop)
    (hP : ∀ x x', EqRel X x x' → P x → P x')
    (hQ : ∀ i y y', EqRel (F i) y y' → Q i y → Q i y')
    (hPQ : ∀ x, P x ↔ ∀ i, Q i ((f i).app _ x)) :
    JInv.IsCatEquivJ (Pi.lift fun i =>
      fullMap (f i) P (Q i) fun x hx => (hPQ x).1 hx i) := by
  have hpq : ∀ x, P x ↔ predicate F Q ((Pi.lift f).app _ x) :=
    fun x => (hPQ x).trans (predicate_lift F Q f x).symm
  have he := fullMap_catEquiv (Pi.lift f) hf P (predicate F Q)
    hP (predicate_saturated F Q hQ) hpq
  have hc := JHomotopyEquivalence.isCatEquivJ_comp he (JHomotopyEquivalence.isCatEquivJ_of_iso (fullProductIso F Q))
  have h :
      fullMap (Pi.lift f) P (predicate F Q) (fun x hx => (hpq x).1 hx) ≫
        (fullProductIso F Q).hom =
      Pi.lift (fun i => fullMap (f i) P (Q i) (fun x hx => (hPQ x).1 hx i)) := by
    apply Pi.hom_ext
    intro i
    change (_ ≫ toProduct F Q) ≫ Pi.π _ i = _
    rw [Category.assoc, toProduct_π, Pi.lift_comp_π]
    rw [← cancel_mono (TermFam.full (Q i)).ι, Category.assoc, fullMap_ι,
      ← Category.assoc, fullMap_ι, Category.assoc, Pi.lift_comp_π, fullMap_ι]
  rwa [h] at hc

end
end StableAdams.PicardGammaSpace.FullProducts
