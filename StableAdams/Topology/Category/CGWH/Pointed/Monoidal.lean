module

public import StableAdams.Topology.Category.CGWH.Pointed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# The symmetric monoidal structure on pointed CGWH spaces

* `A ⊗ B = A ∧ B = (A ×ₖ B)/(A ∨ B)` (`smash`), `f ⊗ g` induced by `f ×ₖ g`;
* unit `S⁰ = PUnit₊ = PUnit ⊔ {+}` based at the added point;
* associator `(a ∧ b) ∧ c ↦ a ∧ (b ∧ c)`, continuous because `k`-products preserve quotient
  maps (`isQuotientMap_kProdMap_id`) and `kAssoc`;
* unitors `s ∧ a ↦ a` (`s` the non-base point), `s₀ ∧ a ↦ a₀`;
* symmetry `a ∧ b ↦ b ∧ a` (from `kSwap`).
-/

open CategoryTheory MonoidalCategory Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification.PtCGWH

/-! ### The unit `S⁰` -/

instance : UCompactlyGeneratedSpace.{u} (Plus PUnit.{u + 1}) := ucg_of_isGeneratedBy _

/-- `S⁰ = PUnit₊`, based at the added point `+`. -/
def sphereZero : PtCGWH.{u} :=
  of (Plus PUnit.{u + 1}) isWeakHausdorff_of_t2 (Sum.inr PUnit.unit)

theorem sphereZero_carrier : ((sphereZero : PtCGWH.{u}) : Type u) = Plus PUnit.{u + 1} := rfl

/-- The non-base point of `S⁰`. -/
def one : sphereZero.{u} := (Sum.inl PUnit.unit : Plus PUnit.{u + 1})

theorem sphereZero_cases (s : sphereZero.{u}) : s = one ∨ s = sphereZero.pt := by
  change Plus PUnit.{u + 1} at s
  rcases s with ⟨⟩ | ⟨⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### Tensor of maps -/

/-- `f ∧ g`. -/
def tensorHom' {A A' B B' : PtCGWH.{u}} (f : A ⟶ A') (g : B ⟶ B') : smash A B ⟶ smash A' B' :=
  desc ((smashMk A' B').comp (kProdMap (Hom.toFun f) (Hom.toFun g))) (by
    rintro a b (rfl | rfl)
    · exact (congrArg (fun x => sm x (g b)) (map_pt' f)).trans (mk_pt_left _)
    · exact (congrArg (fun y => sm (f a) y) (map_pt' g)).trans (mk_pt_right _))

@[simp] theorem tensorHom'_sm {A A' B B' : PtCGWH.{u}} (f : A ⟶ A') (g : B ⟶ B') (a : A) (b : B) :
    tensorHom' f g (sm a b) = sm (f a) (g b) := rfl

/-! ### Associator -/

/-- `(a ∧ b) ∧ c ↦ a ∧ (b ∧ c)`. -/
def assocHom (A B C : PtCGWH.{u}) : smash (smash A B) C ⟶ smash A (smash B C) :=
  desc3L (fun a b c => sm a (sm b c))
    ((smashMk A (smash B C)).continuous.comp
      ((kProdMap.{u} (ContinuousMap.id A) (smashMk B C)).continuous.comp kAssoc.{u}.continuous))
    (by
      rintro a b c (rfl | rfl | rfl)
      · exact mk_pt_left _
      · exact (congrArg (sm a) (mk_pt_left c)).trans (mk_pt_right _)
      · exact (congrArg (sm a) (mk_pt_right b)).trans (mk_pt_right _))

/-- `a ∧ (b ∧ c) ↦ (a ∧ b) ∧ c`. -/
def assocInv (A B C : PtCGWH.{u}) : smash A (smash B C) ⟶ smash (smash A B) C :=
  desc3R (fun a b c => sm (sm a b) c)
    ((smashMk (smash A B) C).continuous.comp
      ((kProdMap.{u} (smashMk A B) (ContinuousMap.id C)).continuous.comp
        kAssoc.{u}.symm.continuous))
    (by
      rintro a b c (rfl | rfl | rfl)
      · exact (congrArg (fun x => sm x c) (mk_pt_left b)).trans (mk_pt_left _)
      · exact (congrArg (fun x => sm x c) (mk_pt_right a)).trans (mk_pt_left _)
      · exact mk_pt_right _)

/-- The associator `(A ∧ B) ∧ C ≅ A ∧ (B ∧ C)`. -/
def associator' (A B C : PtCGWH.{u}) : smash (smash A B) C ≅ smash A (smash B C) where
  hom := assocHom A B C
  inv := assocInv A B C
  hom_inv_id := hom_ext3L fun _ _ _ => rfl
  inv_hom_id := hom_ext3R fun _ _ _ => rfl

/-! ### Unitors -/

/-- `s ∧ a ↦ a` for `s = 1`, `↦ a₀` for `s = +`. -/
def leftUnitorFun (A : PtCGWH.{u}) (p : sphereZero.{u} × A) : A :=
  Sum.elim (fun _ => p.2) (fun _ => A.pt) (show Plus PUnit.{u + 1} from p.1)

theorem continuous_leftUnitorFun (A : PtCGWH.{u}) : Continuous (leftUnitorFun A) := by
  have : DiscreteTopology (sphereZero.{u} : Type u) :=
    inferInstanceAs (DiscreteTopology (Plus PUnit.{u + 1}))
  refine continuous_prod_of_discrete_left.2 fun s => ?_
  change Plus PUnit.{u + 1} at s
  rcases s with ⟨⟩ | ⟨⟩
  · exact continuous_id
  · exact continuous_const

/-- `λ : S⁰ ∧ A → A`. -/
def leftUnitorHom (A : PtCGWH.{u}) : smash sphereZero A ⟶ A :=
  desc ⟨fun p => leftUnitorFun A (WithGeneratedByTopology.equiv p),
    (continuous_leftUnitorFun A).comp WithGeneratedByTopology.continuous_equiv⟩ (by
      rintro s a (rfl | rfl)
      · rfl
      · rcases sphereZero_cases s with rfl | rfl <;> rfl)

/-- `λ⁻¹ : a ↦ 1 ∧ a`. -/
def leftUnitorInv (A : PtCGWH.{u}) : A ⟶ smash sphereZero A :=
  homMk ⟨fun a => sm one a, (smashMk sphereZero A).continuous.comp
    (continuous_symm_comp (continuous_const.prodMk continuous_id))⟩ (mk_pt_right _)

/-- The left unitor `S⁰ ∧ A ≅ A`. -/
def leftUnitor' (A : PtCGWH.{u}) : smash sphereZero A ≅ A where
  hom := leftUnitorHom A
  inv := leftUnitorInv A
  hom_inv_id := hom_ext2 fun s a => by
    rcases sphereZero_cases s with rfl | rfl
    · rfl
    · exact (mk_pt_right _).trans (mk_pt_left _).symm
  inv_hom_id := hom_ext fun _ => rfl

/-- `a ∧ s ↦ a` for `s = 1`, `↦ a₀` for `s = +`. -/
def rightUnitorFun (A : PtCGWH.{u}) (p : A × sphereZero.{u}) : A :=
  Sum.elim (fun _ => p.1) (fun _ => A.pt) (show Plus PUnit.{u + 1} from p.2)

theorem continuous_rightUnitorFun (A : PtCGWH.{u}) : Continuous (rightUnitorFun A) :=
  (continuous_leftUnitorFun A).comp continuous_swap

/-- `ρ : A ∧ S⁰ → A`. -/
def rightUnitorHom (A : PtCGWH.{u}) : smash A sphereZero ⟶ A :=
  desc ⟨fun p => rightUnitorFun A (WithGeneratedByTopology.equiv p),
    (continuous_rightUnitorFun A).comp WithGeneratedByTopology.continuous_equiv⟩ (by
      rintro a s (rfl | rfl)
      · rcases sphereZero_cases s with rfl | rfl <;> rfl
      · rfl)

/-- `ρ⁻¹ : a ↦ a ∧ 1`. -/
def rightUnitorInv (A : PtCGWH.{u}) : A ⟶ smash A sphereZero :=
  homMk ⟨fun a => sm a one, (smashMk A sphereZero).continuous.comp
    (continuous_symm_comp (continuous_id.prodMk continuous_const))⟩ (mk_pt_left _)

/-- The right unitor `A ∧ S⁰ ≅ A`. -/
def rightUnitor' (A : PtCGWH.{u}) : smash A sphereZero ≅ A where
  hom := rightUnitorHom A
  inv := rightUnitorInv A
  hom_inv_id := hom_ext2 fun a s => by
    rcases sphereZero_cases s with rfl | rfl
    · rfl
    · exact (mk_pt_left _).trans (mk_pt_right _).symm
  inv_hom_id := hom_ext fun _ => rfl

/-! ### Monoidal structure -/

instance : MonoidalCategoryStruct PtCGWH.{u} where
  tensorObj := smash
  whiskerLeft A _ _ g := tensorHom' (𝟙 A) g
  whiskerRight f B := tensorHom' f (𝟙 B)
  tensorHom := tensorHom'
  tensorUnit := sphereZero
  associator := associator'
  leftUnitor := leftUnitor'
  rightUnitor := rightUnitor'

theorem tensorObj_eq (A B : PtCGWH.{u}) : A ⊗ B = smash A B := rfl

theorem tensorUnit_eq : 𝟙_ PtCGWH.{u} = sphereZero := rfl

@[simp] theorem tensorHom_sm {A A' B B' : PtCGWH.{u}} (f : A ⟶ A') (g : B ⟶ B') (a : A) (b : B) :
    (f ⊗ₘ g) (sm a b) = sm (f a) (g b) := rfl

@[simp] theorem associator_hom_sm (A B C : PtCGWH.{u}) (a : A) (b : B) (c : C) :
    (α_ A B C).hom (sm (sm a b) c) = sm a (sm b c) := rfl

@[simp] theorem associator_inv_sm (A B C : PtCGWH.{u}) (a : A) (b : B) (c : C) :
    (α_ A B C).inv (sm a (sm b c)) = sm (sm a b) c := rfl

theorem leftUnitor_hom_one (A : PtCGWH.{u}) (a : A) : (λ_ A).hom (sm one a) = a := rfl

theorem leftUnitor_hom_pt (A : PtCGWH.{u}) (a : A) : (λ_ A).hom (sm sphereZero.pt a) = A.pt := rfl

theorem rightUnitor_hom_one (A : PtCGWH.{u}) (a : A) : (ρ_ A).hom (sm a one) = a := rfl

theorem rightUnitor_hom_pt (A : PtCGWH.{u}) (a : A) : (ρ_ A).hom (sm a sphereZero.pt) = A.pt :=
  rfl

instance : MonoidalCategory PtCGWH.{u} where
  tensorHom_def _ _ := hom_ext2 fun _ _ => rfl
  id_tensorHom_id _ _ := hom_ext2 fun _ _ => rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext2 fun _ _ => rfl
  whiskerLeft_id _ _ := hom_ext2 fun _ _ => rfl
  id_whiskerRight _ _ := hom_ext2 fun _ _ => rfl
  associator_naturality _ _ _ := hom_ext3L fun _ _ _ => rfl
  leftUnitor_naturality f := hom_ext2 fun s a => by
    rcases sphereZero_cases s with rfl | rfl
    · rfl
    · exact (map_pt' f).symm
  rightUnitor_naturality f := hom_ext2 fun a s => by
    rcases sphereZero_cases s with rfl | rfl
    · rfl
    · exact (map_pt' f).symm
  pentagon _ _ _ _ := hom_ext4 fun _ _ _ _ => rfl
  triangle _ _ := hom_ext3L fun a s b => by
    rcases sphereZero_cases s with rfl | rfl
    · rfl
    · exact (mk_pt_right _).trans (mk_pt_left _).symm

/-! ### Symmetry -/

/-- `a ∧ b ↦ b ∧ a`. -/
def braidHom (A B : PtCGWH.{u}) : smash A B ⟶ smash B A :=
  desc ((smashMk B A).comp ⟨kSwap.{u} (A := A) (B := B), kSwap.continuous⟩) (by
    rintro a b (rfl | rfl)
    · exact mk_pt_right _
    · exact mk_pt_left _)

@[simp] theorem braidHom_sm (A B : PtCGWH.{u}) (a : A) (b : B) : braidHom A B (sm a b) = sm b a :=
  rfl

/-- The symmetry `A ∧ B ≅ B ∧ A`. -/
def braiding' (A B : PtCGWH.{u}) : A ⊗ B ≅ B ⊗ A where
  hom := braidHom A B
  inv := braidHom B A
  hom_inv_id := hom_ext2 fun _ _ => rfl
  inv_hom_id := hom_ext2 fun _ _ => rfl

instance : SymmetricCategory PtCGWH.{u} where
  braiding := braiding'
  braiding_naturality_right _ _ _ _ := hom_ext2 fun _ _ => rfl
  braiding_naturality_left _ _ := hom_ext2 fun _ _ => rfl
  hexagon_forward _ _ _ := hom_ext3L fun _ _ _ => rfl
  hexagon_reverse _ _ _ := hom_ext3R fun _ _ _ => rfl
  symmetry _ _ := hom_ext2 fun _ _ => rfl

@[simp] theorem braiding_hom_sm (A B : PtCGWH.{u}) (a : A) (b : B) :
    (β_ A B).hom (sm a b) = sm b a := rfl

end StableAdams.SectionedFibrationClassification.PtCGWH
