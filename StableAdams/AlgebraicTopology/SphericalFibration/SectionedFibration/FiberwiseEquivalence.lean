module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.Fibrewise

variable {n : ℕ} {E F G : Rig n ⥤ TopCat.{u}}

def mapTo (φ : E ⟶ F) (S : Rig n) (b : Bse E) (c : Bse F)
    (h : φ.app (zero n) b = c) : C(Fib E S b, Fib F S c) :=
  ⟨fun x ↦ ⟨φ.app S x.val,
    ((ConcreteCategory.congr_hom (φ.naturality (retr0 S)) x.val).symm.trans
      (congrArg (φ.app (zero n)) x.property)).trans h⟩,
    ((φ.app S).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapTo_val (φ : E ⟶ F) (S : Rig n) (b : Bse E) (c : Bse F)
    (h : φ.app (zero n) b = c) (x : Fib E S b) :
    (mapTo φ S b c h x).val = φ.app S x.val := rfl

theorem mapTo_point (φ : E ⟶ F) (S : Rig n) (b : Bse E) (c : Bse F)
    (h : φ.app (zero n) b = c) :
    mapTo φ S b c h (secF E S b) = secF F S c := by
  apply Subtype.ext
  exact (ConcreteCategory.congr_hom (φ.naturality (incl0 S)) b).trans
    (congrArg (F.map (incl0 S)) h)

theorem mapTo_id (S : Rig n) (b : Bse E) :
    mapTo (𝟙 E) S b b rfl = ContinuousMap.id _ := rfl

theorem mapTo_comp (φ : E ⟶ F) (ψ : F ⟶ G) (S : Rig n)
    (b : Bse E) (c : Bse F) (e : Bse G)
    (h : φ.app (zero n) b = c) (k : ψ.app (zero n) c = e) :
    mapTo (φ ≫ ψ) S b e ((congrArg (ψ.app (zero n)) h).trans k) =
      (mapTo ψ S c e k).comp (mapTo φ S b c h) := rfl

def IsEquivalence (φ : E ⟶ F) : Prop :=
  ∀ (S : Rig n) (b : Bse E) (c : Bse F) (h : φ.app (zero n) b = c),
    IsCubicalWeakEquivalence (mapTo φ S b c h)

theorem isEquivalence_id (E : Rig n ⥤ TopCat.{u}) : IsEquivalence (𝟙 E) := by
  intro S b c h
  change b = c at h
  subst c
  exact cweak_homeo (Homeomorph.refl _)

theorem IsEquivalence.comp {φ : E ⟶ F} {ψ : F ⟶ G}
    (hφ : IsEquivalence φ) (hψ : IsEquivalence ψ) : IsEquivalence (φ ≫ ψ) := by
  intro S b e h
  have hmap : mapTo (φ ≫ ψ) S b e h =
      (mapTo ψ S (φ.app (zero n) b) e h).comp
        (mapTo φ S b (φ.app (zero n) b) rfl) := rfl
  rw [hmap]
  exact cweak_comp (hφ S b _ rfl) (hψ S _ e h)

variable {A B C : RigSObj.{u}} (f : A ⟶ B) (g : B ⟶ C)

def sections (n : ℕ) (I : Vec n) :
    A.X.sec n I ⟶ B.X.sec n I where
  app S := f.φ n I S
  naturality _ _ k := f.φ_natural n I k

def realSections (n : ℕ) (I : Vec n) :
    A.X.sec n I ⋙ SSet.toTop ⟶ B.X.sec n I ⋙ SSet.toTop :=
  Functor.whiskerRight (sections f n I) SSet.toTop

theorem realSections_id (A : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    realSections (𝟙 A) n I = 𝟙 (A.X.sec n I ⋙ SSet.toTop) := by
  apply NatTrans.ext
  funext S
  exact SSet.toTop.map_id _

theorem realSections_comp (n : ℕ) (I : Vec n) :
    realSections (f ≫ g) n I = realSections f n I ≫ realSections g n I := by
  apply NatTrans.ext
  funext S
  exact SSet.toTop.map_comp _ _

def IsRigidEquivalence (f : A ⟶ B) : Prop :=
  ∀ n I, IsEquivalence (realSections f n I)

theorem isRigidEquivalence_id (A : RigSObj.{u}) : IsRigidEquivalence (𝟙 A) := by
  intro n I
  rw [realSections_id]
  exact isEquivalence_id _

theorem IsRigidEquivalence.comp {f : A ⟶ B} {g : B ⟶ C}
    (hf : IsRigidEquivalence f) (hg : IsRigidEquivalence g) : IsRigidEquivalence (f ≫ g) := by
  intro n I
  rw [realSections_comp]
  exact (hf n I).comp (hg n I)

end StableAdams.SectionedSmashFibration.Fibrewise
