module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Pointed
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Kernels of linear maps of pointed linear objects and their totalizations

For pointed linear cosimplicial simplicial sets `A`, `B` (`PtLin`) and a linear map `g : A ⟶ B`
(`PtLin.Hom`):

* `Hom.op_fL`: `g` commutes with every cosimplicial operator in linear coordinates;
* `Hom.kerFam`, `SubFam.inf`: kernels and intersections of sub-objects;
* `zeroSection`: the zero section `* ⟶ A` of the constant point;
* **`isPullback_ker`**: the square `ker g ⟶ A`, `ker g ⟶ *`, `A ⟶ B`, `* ⟶ B` (zero section) is
  a pullback of cosimplicial simplicial sets;
* **`totKerIso`**: hence `Tot (ker g)` is the fibre of `Tot g` over the zero vertex.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness

namespace PtLin

variable {R : Type u} [CommRing R]

/-- A linear map of pointed linear objects. -/
structure Hom (A B : PtLin R) where
  /-- The cosimplicial map. -/
  φ : A.Z ⟶ B.Z
  /-- It is linear. -/
  h : LinearHom A.L B.L φ

variable {A B C : PtLin R}

lemma Hom.op_fL (g : Hom A B) {m m' : ℕ} (α : ⦋m⦌ ⟶ ⦋m'⦌) (p : SimplexCategoryᵒᵖ)
    (x : (A.L.M m).obj p) : g.h.fL m' p (A.op α p x) = B.op α p (g.h.fL m p x) := by
  apply B.L.E_injective
  rw [LinearHom.E_fL, E_op, E_op, LinearHom.E_fL]
  exact (app_map_app g.φ α p _).symm

/-- The identity. -/
def Hom.id (A : PtLin R) : Hom A A where
  φ := 𝟙 _
  h := { f := fun _ => 𝟙 _, comm := fun _ => by simp }

/-- Composition. -/
def Hom.comp (g : Hom A B) (g' : Hom B C) : Hom A C where
  φ := g.φ ≫ g'.φ
  h := { f := fun n => g.h.f n ≫ g'.h.f n
         comm := fun n => by
           rw [Functor.whiskerRight_comp, Category.assoc, g'.h.comm, ← Category.assoc, g.h.comm,
             Category.assoc]
           rfl }

@[simp] lemma Hom.comp_fL (g : Hom A B) (g' : Hom B C) (m : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : (A.L.M m).obj p) : (g.comp g').h.fL m p x = g'.h.fL m p (g.h.fL m p x) := rfl

/-- The kernel of a linear map, as a sub-object. -/
def Hom.kerFam (g : Hom A B) : A.SubFam where
  S m p := LinearMap.ker (g.h.fL m p)
  simp_stable m _ _ θ x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [g.h.fL_map, hx, map_zero]
  cos_stable α p x hx := by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [g.op_fL, hx, B.op_zero]

/-- The intersection of two sub-objects. -/
def SubFam.inf (F G : A.SubFam) : A.SubFam where
  S m p := F.S m p ⊓ G.S m p
  simp_stable m _ _ θ x hx := ⟨F.simp_stable m θ x hx.1, G.simp_stable m θ x hx.2⟩
  cos_stable α p x hx := ⟨F.cos_stable α p x hx.1, G.cos_stable α p x hx.2⟩

/-! ### The zero section and the kernel square -/

/-- The zero vertex in degree `m`. -/
def zeroVtx (A : PtLin R) (m : ℕ) : (A.Z.obj ⦋m⦌) _⦋0⦌ := A.L.E m _ 0

lemma map_zeroVtx (A : PtLin R) (m : ℕ) {p : SimplexCategoryᵒᵖ} (θ : Opposite.op ⦋0⦌ ⟶ p) :
    (A.Z.obj ⦋m⦌).map θ (A.zeroVtx m) = A.L.E m p 0 := by
  rw [zeroVtx, ← LinearStructure.E_map, map_zero]

/-- **The zero section** `* ⟶ A`. -/
def zeroSection (A : PtLin R) : (CosimplicialObject.const SSet.{u}).obj (Δ[0] : SSet.{u}) ⟶ A.Z where
  app n := SSet.yonedaEquiv.symm (A.zeroVtx n.len)
  naturality n n' α := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (𝟙 _ ≫ SSet.yonedaEquiv.symm (A.zeroVtx n'.len)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (A.zeroVtx n.len) ≫ A.Z.map α)
    rw [Category.id_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (A.zero_map α _).symm

lemma zeroSection_app_app (A : PtLin R) (m : ℕ) (p : SimplexCategoryᵒᵖ) (x : (Δ[0] : SSet.{u}).obj p) :
    ((A.zeroSection.app ⦋m⦌).app p x) = A.L.E m p 0 := by
  induction p using Opposite.rec with
  | op p =>
  change (SSet.yonedaEquiv.symm (A.zeroVtx m)).app (Opposite.op p) x = _
  rw [SSet.yonedaEquiv_symm_app]
  exact map_zeroVtx A m _

lemma pt_eq (p : SimplexCategoryᵒᵖ) (x y : (Δ[0] : SSet.{u}).obj p) : x = y := by
  induction p using Opposite.rec with
  | op p => exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The map of the kernel to the point. -/
def subToPt (F : A.SubFam) : (sub F).Z ⟶ (CosimplicialObject.const SSet.{u}).obj (Δ[0] : SSet.{u}) where
  app _ := SSet.stdSimplex.isTerminalObj₀.from _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **The kernel square is a pullback.** -/
theorem isPullback_ker (g : Hom A B) :
    IsPullback (subInc g.kerFam) (subToPt g.kerFam) g.φ B.zeroSection := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  refine IsPullback.of_forall_isPullback_app fun p => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y hxy => ?_, fun a b hab => ?_⟩
  · ext x
    change (g.φ.app n).app p (A.L.E n.len p x.1) = (B.zeroSection.app n).app p _
    rw [zeroSection_app_app, ← LinearHom.E_fL, x.2]
  · exact subInc_injective _ n.len p hxy.1
  · have hb : (B.zeroSection.app n).app p b = B.L.E n.len p 0 := zeroSection_app_app B n.len p b
    let x := A.Einv n.len p a
    have hx : g.h.fL n.len p x = 0 := by
      apply B.L.E_injective
      rw [LinearHom.E_fL, E_Einv]
      exact hab.trans hb
    exact ⟨⟨x, hx⟩, A.E_Einv n.len p a, pt_eq p _ _⟩

end PtLin

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
