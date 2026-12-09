module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.SkeletalInduction
public import StableAdams.Topology.Homotopy.Cube.GridCover.Lifting
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.ConeSmash.MappingConeSeparation
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The attaching subspace as a pushout and its weak invariance

* `unionPushHomeo`: a finite closed union `C₁ ∪ C₂` is the ordinary pushout
  `C₁ ⊔_{C₁ ∩ C₂} C₂`;
* `latchRestr f n : Lₙ W → Lₙ Z`, the restriction of `fₙ` to the latching subspaces;
* **`isWeak_attachMap`**: if `fₙ` and `Lₙ f` are weak homotopy equivalences then so is
  `P_n(f) : (Lₙ W × Δⁿ) ∪ (Wₙ × ∂Δⁿ) → (Lₙ Z × Δⁿ) ∪ (Zₙ × ∂Δⁿ)` (closed-HEP pushout gluing along
  `Lₙ × ∂Δⁿ ⊂ Lₙ × Δⁿ`).
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.NDR Set

universe u

namespace StableAdams.SimplicialSpaceRealization

/-- Weak equivalences transported along homeomorphisms. -/
theorem isWeak_of_homeo_square {P Q R S : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [TopologicalSpace R] [TopologicalSpace S] {g : C(Q, S)} (e : P ≃ₜ Q) (e' : R ≃ₜ S) {φ : C(P, R)}
    (hsq : ∀ p, g (e p) = e' (φ p)) (hφ : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φ) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence g :=
  isWeak_of_square (e := (e : C(P, Q))) (e' := (e' : C(R, S))) (ContinuousMap.ext hsq)
    (isWeak_of_homeomorph e) (isWeak_of_homeomorph e') hφ

section Union

variable {Y : Type u} [TopologicalSpace Y] (C1 C2 : Set Y)

/-- The attaching map of a closed union. -/
def unionAtt : C((Subtype.val ⁻¹' C2 : Set C1), C2) :=
  ⟨fun p => ⟨p.1.1, p.2⟩, Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩

variable {C1 C2} (h1 : IsClosed C1) (h2 : IsClosed C2)

/-- The inverse map on the union. -/
def unionInv : C(↥(C1 ∪ C2), Pushout (unionAtt C1 C2)) :=
  Grid.glue h1 h2
    (⟨fun z : C1 => Pushout.inB (unionAtt C1 C2) z, (Pushout.inB _).continuous⟩)
    (⟨fun z : C2 => Pushout.inX (unionAtt C1 C2) z, (Pushout.inX _).continuous⟩)
    fun x hs ht => Pushout.inB_eq_inX (f := unionAtt C1 C2) ⟨⟨x, hs⟩, ht⟩

theorem unionInv_left (x : Y) (hx : x ∈ C1) :
    unionInv h1 h2 ⟨x, Or.inl hx⟩ = Pushout.inB (unionAtt C1 C2) ⟨x, hx⟩ :=
  Grid.glue_left h1 h2 _ _ _ x hx

theorem unionInv_right (x : Y) (hx : x ∈ C2) :
    unionInv h1 h2 ⟨x, Or.inr hx⟩ = Pushout.inX (unionAtt C1 C2) ⟨x, hx⟩ :=
  Grid.glue_right h1 h2 _ _ _ x hx

/-- The forward map. -/
def unionFwd : C(Pushout (unionAtt C1 C2), ↥(C1 ∪ C2)) :=
  ⟨Pushout.desc (fun b : C1 => (⟨b.1, Set.mem_union_left _ b.2⟩ : ↥(C1 ∪ C2)))
    (fun x : C2 => (⟨x.1, Set.mem_union_right _ x.2⟩ : ↥(C1 ∪ C2))) fun _ => rfl,
    Pushout.continuous_of (Continuous.subtype_mk continuous_subtype_val _)
      (Continuous.subtype_mk continuous_subtype_val _)⟩

/-- **A closed union is a pushout.** -/
def unionPushHomeo : Pushout (unionAtt C1 C2) ≃ₜ ↥(C1 ∪ C2) where
  toFun := unionFwd
  invFun := unionInv h1 h2
  left_inv p := by
    induction p using Pushout.ind with
    | hB b => exact unionInv_left h1 h2 b.1 b.2
    | hX x => exact unionInv_right h1 h2 x.1 x.2
  right_inv z := by
    obtain ⟨z, hz | hz⟩ := z
    · change unionFwd (unionInv h1 h2 ⟨z, Or.inl hz⟩) = _
      rw [unionInv_left h1 h2 z hz]; rfl
    · change unionFwd (unionInv h1 h2 ⟨z, Or.inr hz⟩) = _
      rw [unionInv_right h1 h2 z hz]; rfl
  continuous_toFun := unionFwd.continuous
  continuous_invFun := (unionInv h1 h2).continuous

end Union

variable {W Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : W ⟶ Z)

/-- The restriction of `fₙ` to the latching subspaces. -/
def latchRestr (n : ℕ) : C(degenUnion W n, degenUnion Z n) :=
  ⟨fun z => ⟨f.app _ z.1, f_degenUnion f z.2⟩,
    Continuous.subtype_mk ((f.app _).hom.continuous.comp continuous_subtype_val) _⟩

section Pn

variable (n : ℕ)

/-- `C₁ = Lₙ × Δⁿ`. -/
abbrev C1s (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : Set (Y.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) :=
  degenUnion Y n ×ˢ univ

/-- `C₂ = Yₙ × ∂Δⁿ`. -/
abbrev C2s (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : Set (Y.obj (op (SimplexCategory.mk n)) × Δ.{u} (SimplexCategory.mk n)) :=
  univ ×ˢ bdry (SimplexCategory.mk n)

/-- The map on `C₁`. -/
def mapC1 : C(C1s n W, C1s n Z) :=
  ⟨fun p => ⟨(f.app _ p.1.1, p.1.2), f_degenUnion f p.2.1, trivial⟩,
    Continuous.subtype_mk ((((f.app _).hom.continuous.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val) _⟩

/-- The map on `C₂`. -/
def mapC2 : C(C2s n W, C2s n Z) :=
  ⟨fun p => ⟨(f.app _ p.1.1, p.1.2), trivial, p.2.2⟩,
    Continuous.subtype_mk ((((f.app _).hom.continuous.comp continuous_fst).prodMk continuous_snd).comp
      continuous_subtype_val) _⟩

/-- `C₁ ≃ₜ Lₙ × Δⁿ`. -/
def eC1 (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : C1s n Y ≃ₜ degenUnion Y n × Δ.{u} (SimplexCategory.mk n) :=
  (Homeomorph.Set.prod _ _).trans ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))

/-- `C₂ ≃ₜ Yₙ × ∂Δⁿ`. -/
def eC2 (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : C2s n Y ≃ₜ Y.obj (op (SimplexCategory.mk n)) × bdry (SimplexCategory.mk n) :=
  (Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))

/-- `C₁ ∩ C₂ ≃ₜ Lₙ × ∂Δⁿ`. -/
def eA (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    (Subtype.val ⁻¹' C2s n Y : Set (C1s n Y)) ≃ₜ degenUnion Y n × bdry (SimplexCategory.mk n) where
  toFun p := (⟨p.1.1.1, p.1.2.1⟩, ⟨p.1.1.2, p.2.2⟩)
  invFun q := ⟨⟨(q.1.1, q.2.1), q.1.2, trivial⟩, trivial, q.2.2⟩
  left_inv p := rfl
  right_inv q := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem isClosedHEP_Apart (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    IsClosedHEP.{u} (Subtype.val ⁻¹' C2s n Y : Set (C1s n Y)) := by
  have h : IsClosedHEP.{u} ((univ : Set (degenUnion Y n)) ×ˢ bdry (SimplexCategory.mk n)) :=
    (ndrProd (ndrUniv (degenUnion Y n)) (bdryNDR (SimplexCategory.mk n))).isClosedHEP
  have h2 := isClosedHEP_transfer h (eC1 n Y).symm
  convert h2 using 1
  ext p
  simp only [mem_ofPred_eq, Homeomorph.symm_symm, mem_preimage, mem_prod, mem_univ, true_and]
  rfl

variable (hW : IsCGWHSimplicial W) (hZ : IsCGWHSimplicial Z)

theorem isClosed_C1s {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (hY : IsCGWHSimplicial Y) :
    IsClosed (C1s n Y) := (isClosed_degenUnion n hY).prod isClosed_univ

theorem isClosed_C2s (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) : IsClosed (C2s n Y) :=
  isClosed_univ.prod (isClosed_bdry _)

theorem isClosed_Apart (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    IsClosed (Subtype.val ⁻¹' C2s n Y : Set (C1s n Y)) :=
  (isClosed_C2s n Y).preimage continuous_subtype_val

include hW hZ in
/-- **Weak invariance of the attaching subspaces.** -/
theorem isWeak_attachMap (hf : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app (op (SimplexCategory.mk n))).hom)
    (hL : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (latchRestr f n)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (attachMap f n) := by
  have hφA : ∀ x ∈ (Subtype.val ⁻¹' C2s n W : Set (C1s n W)), mapC1 f n x ∈ (Subtype.val ⁻¹' C2s n Z : Set (C1s n Z)) :=
    fun x hx => ⟨trivial, hx.2⟩
  have hcomm : ∀ x : (Subtype.val ⁻¹' C2s n W : Set (C1s n W)),
      mapC2 f n (unionAtt _ _ x) = unionAtt _ _ ⟨mapC1 f n x, hφA x.1 x.2⟩ := fun x => rfl
  have hwX : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapC2 f n) := by
    exact isWeak_of_homeo_square (eC2 n W).symm (eC2 n Z).symm
      (φ := (f.app _).hom.prodMap (ContinuousMap.id _)) (fun q => rfl)
      (isWeak_prodMap hf StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
  have hwB : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (mapC1 f n) := by
    exact isWeak_of_homeo_square (eC1 n W).symm (eC1 n Z).symm
      (φ := (latchRestr f n).prodMap (ContinuousMap.id _)) (fun q => rfl)
      (isWeak_prodMap hL StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
  have hwA : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φAmap (mapC1 f n) hφA) := by
    exact isWeak_of_homeo_square (eA n W).symm (eA n Z).symm
      (φ := (latchRestr f n).prodMap (ContinuousMap.id _)) (fun q => rfl)
      (isWeak_prodMap hL StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id)
  have hpush := isWeak_pushMap (unionAtt (C1s n W) (C2s n W)) (unionAtt (C1s n Z) (C2s n Z))
    (mapC2 f n) (mapC1 f n) hφA hcomm (isClosed_Apart n W) (isClosed_Apart n Z) hwX hwA hwB
    (isClosedHEP_Apart n W) (isClosedHEP_Apart n Z)
  refine isWeak_of_homeo_square (g := attachMap f n)
    (unionPushHomeo (isClosed_C1s n hW) (isClosed_C2s n W))
    (unionPushHomeo (isClosed_C1s n hZ) (isClosed_C2s n Z))
    (φ := pushMap _ _ (mapC2 f n) (mapC1 f n) hφA hcomm) (fun q => ?_) hpush
  induction q using Pushout.ind with
  | hB b => rfl
  | hX x => rfl

end Pn

end StableAdams.SimplicialSpaceRealization
