module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.HomologyDuality
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import StableAdams.CategoryTheory.Sites.Hypercover.CechNerveRefinementHomotopy
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Contiguous maps of covers induce the same homology on Čech nerves

* `fdHmap_eq_of_homotopy`: chain-homotopic maps have the same concrete homology map
  (`StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap`);
* `HHmap_eq_of_homotopy`: simplicially homotopic maps of simplicial sets have the same homology
  with field coefficients (through `SimplicialObject.Homotopy.sSetChainComplexMap`);
* **`HHmap_cech_eq`**: for two maps of arrows `F G : f ⟶ g` with the same base component and any
  `P : C ⥤ Type`, the maps of `P ∘ Čech` induced by `F` and `G` have the same homology, by the
  simplicial homotopy `cechNerveHomotopy` whiskered by `P`.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

variable {k : Type u} [Field k]

/-- **Chain-homotopic maps have the same concrete homology map.** -/
lemma fdHmap_eq_of_homotopy {C D : ChainComplex (ModuleCat.{u} k) ℕ} {φ ψ : C ⟶ D}
    (H : _root_.Homotopy φ ψ) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap φ n = StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap ψ n := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (StableAdams.ArithmeticFractureSquare.FieldDuality.Zmap φ n z) =
    Submodule.Quotient.mk (StableAdams.ArithmeticFractureSquare.FieldDuality.Zmap ψ n z)
  refine (Submodule.Quotient.eq _).2 ⟨(H.hom n (n + 1)).hom z.1, ?_⟩
  have hc := congrArg (fun χ : C.X n ⟶ D.X n => χ.hom z.1) (H.comm n)
  have h0 : (C.d n ((ComplexShape.down ℕ).next n)).hom z.1 = 0 := by
    rw [StableAdams.ArithmeticFractureSquare.BKModP.down_next]
    exact z.2
  have hp : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  simp only [ModuleCat.hom_add, LinearMap.add_apply, dNext, prevD, AddMonoidHom.mk'_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply, h0, map_zero, zero_add] at hc
  rw [hp] at hc
  change (D.d (n + 1) n).hom _ = (φ.f n).hom z.1 - (ψ.f n).hom z.1
  rw [hc, add_sub_cancel_right]

/-- Simplicially homotopic maps of simplicial sets have the same homology with field
coefficients. -/
lemma HHmap_eq_of_homotopy {X Y : SSet.{u}} {φ ψ : X ⟶ Y} (H : SimplicialObject.Homotopy φ ψ)
    (n : ℕ) : HHmap k φ n = HHmap k ψ n :=
  fdHmap_eq_of_homotopy (H.sSetChainComplexMap (ModuleCat.of k k)) n

variable {C : Type v} [Category.{w} C] {f g : Arrow C}
  [∀ n : ℕ, HasWidePullback f.right (fun _ : Fin (n + 1) => f.left) fun _ => f.hom]
  [∀ n : ℕ, HasWidePullback g.right (fun _ : Fin (n + 1) => g.left) fun _ => g.hom]

/-- **Contiguous maps of covers induce the same homology on `P ∘ Čech`.** -/
theorem HHmap_cech_eq (F G : f ⟶ g) (hR : F.right = G.right) (P : C ⥤ Type u) (n : ℕ) :
    HHmap k (((SimplicialObject.whiskering C (Type u)).obj P).map (Arrow.mapCechNerve F)) n =
      HHmap k (((SimplicialObject.whiskering C (Type u)).obj P).map (Arrow.mapCechNerve G)) n :=
  HHmap_eq_of_homotopy ((cechNerveHomotopy F G hR).whiskerRight P) n

end HolimTot

end StableAdams.EtaleHomotopyType
