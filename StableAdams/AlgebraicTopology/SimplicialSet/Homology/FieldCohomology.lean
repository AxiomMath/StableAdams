module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Algebra.Homology.ModuleCat.FieldDuality
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.RingTheory.Coalgebra.CoassocSimps
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cohomology of simplicial sets with constant field coefficients

For a field `k` and a simplicial set `X`, `ConstCoh.H k X n` is the degree-`n` cohomology of the
cochain complex `Hom_k(C_*(X; k), k)` of `StableAdams.ArithmeticFractureSquare.FieldDuality` (cocycles modulo
coboundaries), and `ConstCoh.Hmap k f n : H k Y n →ₗ[k] H k X n` is the pullback along
`f : X ⟶ Y`.

* `Hmap_id`, `Hmap_comp`: contravariant functoriality;
* `Hmap_bijective_iff_isIso_homologyMap`: `f^*` is bijective in degree `n` iff `f` induces an
  isomorphism on Mathlib's simplicial homology `SSet.homologyMap f k n`;
* `Hmap_bijective_of_isWeakEquivalence`: weak equivalences of simplicial sets induce isomorphisms
  in cohomology with coefficients in `k`
  (from `simplicial_weak_equivalences_induce_homology_isomorphisms`).
-/

noncomputable section

universe u

open CategoryTheory Simplicial

namespace StableAdams.EtaleHomotopyType

namespace ConstCoh

open StableAdams.ArithmeticFractureSquare.FieldDuality

variable (k : Type u) [Field k]

/-- **Cohomology of a simplicial set with coefficients in a field `k`.** -/
abbrev H (X : SSet.{u}) (n : ℕ) : Type u := Hdual (X.chainComplex (ModuleCat.of k k)) n

/-- **The pullback in cohomology** along `f : X ⟶ Y`. -/
def Hmap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) : H k Y n →ₗ[k] H k X n :=
  Hdualmap (SSet.chainComplexMap f (ModuleCat.of k k)) n

section functoriality

variable {k}

theorem Hdualmap_id (C : ChainComplex (ModuleCat.{u} k) ℕ) (n : ℕ) :
    Hdualmap (𝟙 C) n = LinearMap.id := by
  ext ⟨φ, hφ⟩
  rfl

theorem Hdualmap_comp {C D E : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (g : D ⟶ E)
    (n : ℕ) : Hdualmap (f ≫ g) n = Hdualmap f n ∘ₗ Hdualmap g n := by
  ext ⟨φ, hφ⟩
  rfl

end functoriality

theorem Hmap_id (X : SSet.{u}) (n : ℕ) : Hmap k (𝟙 X) n = LinearMap.id := by
  rw [Hmap, SSet.chainComplexMap, CategoryTheory.Functor.map_id, Hdualmap_id]

theorem Hmap_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    Hmap k (f ≫ g) n = Hmap k f n ∘ₗ Hmap k g n := by
  rw [Hmap, SSet.chainComplexMap, Functor.map_comp, Hdualmap_comp]
  rfl

theorem Hmap_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (c : H k Z n) :
    Hmap k (f ≫ g) n c = Hmap k f n (Hmap k g n c) := by
  rw [Hmap_comp]
  rfl

/-- Field duality for a single chain map: the dual cohomology map is bijective iff the homology
map is. -/
theorem bijective_Hdualmap_iff {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (n : ℕ) :
    Function.Bijective (Hdualmap f n) ↔ Function.Bijective (StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap f n) := by
  have hnat := dualityEquiv_natural f n
  have e : Hdualmap f n = (dualityEquiv C n).symm.toLinearMap ∘ₗ (StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap f n).dualMap ∘ₗ
      (dualityEquiv D n).toLinearMap := by
    rw [← hnat, ← LinearMap.comp_assoc]
    ext; simp
  rw [e]
  change Function.Bijective (⇑(dualityEquiv C n).symm ∘ ⇑(StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap f n).dualMap ∘
    ⇑(dualityEquiv D n)) ↔ _
  rw [Function.Bijective.of_comp_iff' (dualityEquiv C n).symm.bijective,
    Function.Bijective.of_comp_iff _ (dualityEquiv D n).bijective, LinearMap.dualMap_bijective_iff]

/-- **Cohomology with field coefficients detects homology isomorphisms, degreewise.** -/
theorem Hmap_bijective_iff_isIso_homologyMap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    Function.Bijective (Hmap k f n) ↔ IsIso (SSet.homologyMap f (ModuleCat.of k k) n) := by
  rw [Hmap, bijective_Hdualmap_iff, ← StableAdams.ArithmeticFractureSquare.BKModP.isIso_homologyMap_iff_bijective_Hmap]

/-- **Weak equivalences induce isomorphisms in cohomology with coefficients in a field.** -/
theorem Hmap_bijective_of_isWeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) (n : ℕ) : Function.Bijective (Hmap k f n) := by
  rw [Hmap_bijective_iff_isIso_homologyMap]
  have hq := StableAdams.ArithmeticFractureSquare.SimplicialModel.simplicial_weak_equivalences_induce_homology_isomorphisms
    k f hf
  exact (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)

/-- Isomorphisms induce bijections in cohomology. -/
theorem Hmap_bijective_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    Function.Bijective (Hmap k f n) := by
  refine Function.bijective_iff_has_inverse.2 ⟨Hmap k (inv f) n, fun c => ?_, fun c => ?_⟩
  · rw [← Hmap_comp_apply, IsIso.inv_hom_id, Hmap_id]; rfl
  · rw [← Hmap_comp_apply, IsIso.hom_inv_id, Hmap_id]; rfl

variable (p : ℕ) [Fact p.Prime]

end ConstCoh

end StableAdams.EtaleHomotopyType
