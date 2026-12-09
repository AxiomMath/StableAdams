module

public import StableAdams.Topology.Category.CGWH.Pointed.Collapse
public import StableAdams.Topology.Category.CGWH.FiniteLimits
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap

@[expose] public section

/-!
# The category of pointed CGWH spaces and the smash product

`PtCGWH.{u}`: an object of the project's category `CGWH.{u}` (compactly generated weak Hausdorff
spaces, `StableAdams.SectionedFibrationClassification.CGWH`) with a basepoint; morphisms are basepoint-preserving continuous maps.

The smash `A ∧ B` is the quotient of the compact-test `k`-product `A ×ₖ B` (`StableAdams.ArithmeticFractureSquare`'s
`kProd`) collapsing the closed wedge `A ∨ B = {a = a₀} ∪ {b = b₀}`, with the quotient topology.
The quotient topology is already compactly generated (`ucg_collapse`), and it is weak Hausdorff
(`isWeakHausdorff_collapse`). For `B = T₊` this is literally `StableAdams.ArithmeticFractureSquare.CompactTest.Smash`.
-/

open CategoryTheory Topology TopologicalSpace StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification

/-- Pointed compactly generated weak Hausdorff spaces. -/
structure PtCGWH : Type (u + 1) where
  /-- The underlying CGWH space. -/
  X : CGWH.{u}
  /-- The basepoint. -/
  pt : X.obj

namespace PtCGWH

instance : CoeSort PtCGWH.{u} (Type u) := ⟨fun A => A.X.obj⟩

instance (A : PtCGWH.{u}) : UCompactlyGeneratedSpace.{u} A := A.X.property.1

instance (A : PtCGWH.{u}) : IsGeneratedBy tests.{u} A := isGeneratedBy_of_ucg _

theorem wh (A : PtCGWH.{u}) : IsWeakHausdorff A := A.X.property.2

/-- The pointed CGWH space `(Y, y)`. -/
def of (Y : Type u) [TopologicalSpace Y] [UCompactlyGeneratedSpace.{u} Y] (hY : IsWeakHausdorff Y)
    (y : Y) : PtCGWH.{u} :=
  ⟨⟨TopCat.of Y, ‹_›, hY⟩, y⟩

/-- Basepoint-preserving continuous maps. -/
@[ext]
structure Hom (A B : PtCGWH.{u}) where
  /-- The underlying continuous map. -/
  toFun : C(A, B)
  map_pt : toFun A.pt = B.pt

instance : Category PtCGWH.{u} where
  Hom := Hom
  id A := ⟨ContinuousMap.id A, rfl⟩
  comp f g := ⟨g.toFun.comp f.toFun, by simp [f.map_pt, g.map_pt]⟩

instance {A B : PtCGWH.{u}} : FunLike (A ⟶ B) A B where
  coe f := (Hom.toFun f : A → B)
  coe_injective f g h := Hom.ext (ContinuousMap.ext (congrFun h))

@[simp] theorem comp_apply {A B C : PtCGWH.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : A) :
    (f ≫ g) x = g (f x) := rfl

@[simp] theorem id_apply {A : PtCGWH.{u}} (x : A) : (𝟙 A : A ⟶ A) x = x := rfl

theorem map_pt' {A B : PtCGWH.{u}} (f : A ⟶ B) : f A.pt = B.pt := Hom.map_pt f

theorem continuous_hom {A B : PtCGWH.{u}} (f : A ⟶ B) : Continuous f := (Hom.toFun f).continuous

@[ext] theorem hom_ext {A B : PtCGWH.{u}} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

/-- A pointed continuous map as a morphism. -/
def homMk {A B : PtCGWH.{u}} (f : C(A, B)) (hf : f A.pt = B.pt) : A ⟶ B := ⟨f, hf⟩

@[simp] theorem homMk_apply {A B : PtCGWH.{u}} (f : C(A, B)) (hf : f A.pt = B.pt) (x : A) :
    homMk f hf x = f x := rfl

/-! ### The smash quotient -/

section Wedge

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

/-- The wedge `A ∨ B = {a = a₀} ∪ {b = b₀} ⊆ A ×ₖ B`. -/
def wedge2 (a₀ : A) (b₀ : B) : Set (kProd.{u} A B) :=
  {p | (WithGeneratedByTopology.equiv p).1 = a₀ ∨ (WithGeneratedByTopology.equiv p).2 = b₀}

/-- The smash quotient `(A ×ₖ B) / (A ∨ B)`. -/
abbrev SmashQ (a₀ : A) (b₀ : B) := Collapse (wedge2.{u} a₀ b₀)

/-- For `B = T₊` with its added basepoint, `SmashQ` is literally `StableAdams.ArithmeticFractureSquare`'s `Smash`. -/
theorem smashQ_plus_eq_smash {T : Type u} [TopologicalSpace T] (a₀ : A) :
    SmashQ.{u} a₀ (Sum.inr PUnit.unit : Plus T) = Smash.{u} (T := T) a₀ := rfl

theorem isClosed_wedge2 (hA : IsWeakHausdorff A) (hB : IsWeakHausdorff B) (a₀ : A) (b₀ : B) :
    IsClosed (wedge2.{u} a₀ b₀) := by
  have := hA.t1Space
  have := hB.t1Space
  exact (isClosed_singleton.preimage continuous_kProd_fst).union
    (isClosed_singleton.preimage continuous_kProd_snd)

theorem isWeakHausdorff_smashQ (hA : IsWeakHausdorff A) (hB : IsWeakHausdorff B) (a₀ : A)
    (b₀ : B) : IsWeakHausdorff (SmashQ.{u} a₀ b₀) :=
  isWeakHausdorff_collapse (isWeakHausdorff_kify (hA.prod hB)) (isClosed_wedge2 hA hB a₀ b₀)

end Wedge

instance (A B : PtCGWH.{u}) : UCompactlyGeneratedSpace.{u} (SmashQ.{u} A.pt B.pt) :=
  ucg_collapse

/-- **The smash product** `A ∧ B = (A ×ₖ B) / (A ∨ B)`, based at the class of the wedge. -/
def smash (A B : PtCGWH.{u}) : PtCGWH.{u} :=
  of (SmashQ.{u} A.pt B.pt) (isWeakHausdorff_smashQ A.wh B.wh A.pt B.pt)
    (Quot.mk _ (WithGeneratedByTopology.equiv.symm (A.pt, B.pt)))

theorem smash_carrier (A B : PtCGWH.{u}) :
    ((smash A B : PtCGWH.{u}) : Type u) = SmashQ.{u} A.pt B.pt := rfl

/-- The quotient map `A ×ₖ B → A ∧ B`. -/
def smashMk (A B : PtCGWH.{u}) : C(kProd.{u} A B, smash A B) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

theorem isQuotientMap_smashMk (A B : PtCGWH.{u}) : IsQuotientMap (smashMk A B) :=
  isQuotientMap_quot_mk

/-- `a ∧ b`. -/
def sm {A B : PtCGWH.{u}} (a : A) (b : B) : smash A B :=
  Quot.mk _ (WithGeneratedByTopology.equiv.symm (a, b))

theorem smashMk_apply {A B : PtCGWH.{u}} (a : A) (b : B) :
    smashMk A B (WithGeneratedByTopology.equiv.symm (a, b)) = sm a b := rfl

theorem smash_pt (A B : PtCGWH.{u}) : (smash A B).pt = sm A.pt B.pt := rfl

theorem mk_pt_left {A B : PtCGWH.{u}} (b : B) : sm A.pt b = (smash A B).pt :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

theorem mk_pt_right {A B : PtCGWH.{u}} (a : A) : sm a B.pt = (smash A B).pt :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

theorem mk_eq_pt_of {A B : PtCGWH.{u}} {a : A} {b : B} (h : a = A.pt ∨ b = B.pt) :
    sm a b = (smash A B).pt := by
  rcases h with rfl | rfl
  · exact mk_pt_left b
  · exact mk_pt_right a

@[elab_as_elim]
theorem smash_ind {A B : PtCGWH.{u}} {P : smash A B → Prop} (h : ∀ a b, P (sm a b))
    (x : smash A B) : P x :=
  Quot.ind (fun p => h (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2) x

/-- Pointed maps out of `A ∧ B` from maps out of `A ×ₖ B` collapsing the wedge. -/
def desc {A B Z : PtCGWH.{u}} (F : C(kProd.{u} A B, Z))
    (hF : ∀ a b, a = A.pt ∨ b = B.pt → F (WithGeneratedByTopology.equiv.symm (a, b)) = Z.pt) :
    smash A B ⟶ Z :=
  homMk ⟨Quot.lift F fun p q h => (hF _ _ h.1).trans (hF _ _ h.2).symm,
    continuous_quot_lift _ F.continuous⟩ (hF _ _ (Or.inl rfl))

@[simp] theorem desc_mk {A B Z : PtCGWH.{u}} (F : C(kProd.{u} A B, Z)) (hF) (a : A) (b : B) :
    desc F hF (sm a b) = F (WithGeneratedByTopology.equiv.symm (a, b)) := rfl

theorem hom_ext2 {A B Z : PtCGWH.{u}} {f g : smash A B ⟶ Z} (h : ∀ a b, f (sm a b) = g (sm a b)) :
    f = g :=
  hom_ext fun x => smash_ind (P := fun x => f x = g x) h x

theorem hom_ext3L {A B C Z : PtCGWH.{u}} {f g : smash (smash A B) C ⟶ Z}
    (h : ∀ a b c, f (sm (sm a b) c) = g (sm (sm a b) c)) : f = g :=
  hom_ext2 fun x c => smash_ind (P := fun x => f (sm x c) = g (sm x c)) (fun a b => h a b c) x

theorem hom_ext3R {A B C Z : PtCGWH.{u}} {f g : smash A (smash B C) ⟶ Z}
    (h : ∀ a b c, f (sm a (sm b c)) = g (sm a (sm b c))) : f = g :=
  hom_ext2 fun a x => smash_ind (P := fun x => f (sm a x) = g (sm a x)) (fun b c => h a b c) x

theorem hom_ext4 {A B C D Z : PtCGWH.{u}} {f g : smash (smash (smash A B) C) D ⟶ Z}
    (h : ∀ a b c d, f (sm (sm (sm a b) c) d) = g (sm (sm (sm a b) c) d)) : f = g :=
  hom_ext2 fun x d => smash_ind (P := fun x => f (sm x d) = g (sm x d))
    (fun y c => smash_ind (P := fun y => f (sm (sm y c) d) = g (sm (sm y c) d))
      (fun a b => h a b c d) y) x

/-! ### Continuity out of `k`-products with a smash factor -/

theorem continuous_kProd_smash_left {A B C : PtCGWH.{u}} {Z : Type*} [TopologicalSpace Z]
    {F : kProd.{u} (smash A B) C → Z}
    (hF : Continuous fun x : kProd.{u} (kProd.{u} A B) C =>
      F (WithGeneratedByTopology.equiv.symm
        (smashMk A B (WithGeneratedByTopology.equiv x).1, (WithGeneratedByTopology.equiv x).2))) :
    Continuous F := by
  have hQ : IsQuotientMap (kProdMap.{u} (smashMk A B) (ContinuousMap.id C)) :=
    isQuotientMap_kProdMap_id (isQuotientMap_smashMk A B)
  exact hQ.continuous_iff.2 hF

theorem continuous_kProd_smash_right {A B C : PtCGWH.{u}} {Z : Type*} [TopologicalSpace Z]
    {F : kProd.{u} A (smash B C) → Z}
    (hF : Continuous fun x : kProd.{u} A (kProd.{u} B C) =>
      F (WithGeneratedByTopology.equiv.symm
        ((WithGeneratedByTopology.equiv x).1, smashMk B C (WithGeneratedByTopology.equiv x).2))) :
    Continuous F := by
  have hQ : IsQuotientMap (kProdMap.{u} (ContinuousMap.id A) (smashMk B C)) :=
    isQuotientMap_kProdMap_id_left (isQuotientMap_smashMk B C)
  exact hQ.continuous_iff.2 hF

/-- Pointed maps out of `(A ∧ B) ∧ C` from "trilinear" maps. -/
def desc3L {A B C Z : PtCGWH.{u}} (F : A → B → C → Z)
    (hF : Continuous fun x : kProd.{u} (kProd.{u} A B) C =>
      F (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv x).1).1
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv x).1).2
        (WithGeneratedByTopology.equiv x).2)
    (h0 : ∀ a b c, a = A.pt ∨ b = B.pt ∨ c = C.pt → F a b c = Z.pt) :
    smash (smash A B) C ⟶ Z :=
  desc ⟨fun x : kProd.{u} (smash A B) C => Quot.lift (fun p : kProd.{u} A B =>
      F (WithGeneratedByTopology.equiv p).1
      (WithGeneratedByTopology.equiv p).2 (WithGeneratedByTopology.equiv x).2)
      (fun p q h => (h0 _ _ _ (h.1.elim Or.inl fun h => Or.inr (Or.inl h))).trans
        (h0 _ _ _ (h.2.elim Or.inl fun h => Or.inr (Or.inl h))).symm)
      (WithGeneratedByTopology.equiv x).1,
    continuous_kProd_smash_left hF⟩ (by
      rintro x c (rfl | rfl)
      · exact h0 _ _ _ (Or.inl rfl)
      · exact smash_ind (P := fun x : smash A B => Quot.lift (fun p : kProd.{u} A B =>
            F (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 C.pt)
            (fun p q h => (h0 _ _ _ (h.1.elim Or.inl fun h => Or.inr (Or.inl h))).trans
              (h0 _ _ _ (h.2.elim Or.inl fun h => Or.inr (Or.inl h))).symm) x = Z.pt)
          (fun a b => h0 _ _ _ (Or.inr (Or.inr rfl))) x)

@[simp] theorem desc3L_mk {A B C Z : PtCGWH.{u}} (F : A → B → C → Z) (hF) (h0) (a : A) (b : B)
    (c : C) : desc3L F hF h0 (sm (sm a b) c) = F a b c := rfl

/-- Pointed maps out of `A ∧ (B ∧ C)` from "trilinear" maps. -/
def desc3R {A B C Z : PtCGWH.{u}} (F : A → B → C → Z)
    (hF : Continuous fun x : kProd.{u} A (kProd.{u} B C) =>
      F (WithGeneratedByTopology.equiv x).1
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv x).2).1
        (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv x).2).2)
    (h0 : ∀ a b c, a = A.pt ∨ b = B.pt ∨ c = C.pt → F a b c = Z.pt) :
    smash A (smash B C) ⟶ Z :=
  desc ⟨fun x : kProd.{u} A (smash B C) => Quot.lift (fun p : kProd.{u} B C =>
      F (WithGeneratedByTopology.equiv x).1
      (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2)
      (fun p q h => (h0 _ _ _ (Or.inr h.1)).trans (h0 _ _ _ (Or.inr h.2)).symm)
      (WithGeneratedByTopology.equiv x).2,
    continuous_kProd_smash_right hF⟩ (by
      rintro a x (rfl | rfl)
      · exact smash_ind (P := fun x : smash B C => Quot.lift (fun p : kProd.{u} B C =>
            F A.pt (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2)
            (fun p q h => (h0 _ _ _ (Or.inr h.1)).trans (h0 _ _ _ (Or.inr h.2)).symm) x = Z.pt)
          (fun b c => h0 _ _ _ (Or.inl rfl)) x
      · exact h0 _ _ _ (Or.inr (Or.inl rfl)))

@[simp] theorem desc3R_mk {A B C Z : PtCGWH.{u}} (F : A → B → C → Z) (hF) (h0) (a : A) (b : B)
    (c : C) : desc3R F hF h0 (sm a (sm b c)) = F a b c := rfl

end PtCGWH

end StableAdams.SectionedFibrationClassification
