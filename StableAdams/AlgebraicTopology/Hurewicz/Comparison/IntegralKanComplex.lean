module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Hurewicz comparison for maps of Kan complexes

* **`bijective_mapπ_of_isIso_homology_Z`**: let `f : K ⟶ L` be a map of Kan complexes with one
  component, with `π_{j+1}(K, x) = 1` and `π_{j+1}(L, f x) = 1` for `j ≤ n`. If `f` induces an
  isomorphism on `H_{n+2}(−; ℤ)`, then it is bijective on `π_{n+2}`.

The route is that of `Killing.bijective_mapπ_of_isIso_homology`: geometric realization, the unit
`K ⟶ Sing |K|` for homology, and the cubical Hurewicz map with coefficients `ULift ℤ`. Over `ℤ` no
divisibility is needed, since `ℤ ⊗ π ≅ π`.
-/

open CategoryTheory Simplicial TensorProduct AlgebraicTopology TauCeti
open scoped Topology.Homotopy Topology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.SimpleRAcyclic StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
  StableAdams.GammaSpaceHomotopyTheory

variable {K L : SSet.{u}} [SSet.KanComplex K] [SSet.KanComplex L]

/-- `ℤ ⊗ φ` bijective implies `φ` bijective. -/
lemma bijective_of_lTensor_int {A B : Type*} [AddCommGroup A] [AddCommGroup B] (φ : A →ₗ[ℤ] B)
    (h : Function.Bijective (φ.lTensor ℤ)) : Function.Bijective φ := by
  have hsq : ⇑φ = ⇑(TensorProduct.lid ℤ B) ∘ ⇑(φ.lTensor ℤ) ∘ ⇑(TensorProduct.lid ℤ A).symm := by
    funext a
    simp
  rw [hsq]
  exact (TensorProduct.lid ℤ B).bijective.comp (h.comp (TensorProduct.lid ℤ A).symm.bijective)

/-- A weak equivalence induces isomorphisms on homology with any coefficients. -/
lemma isIso_homologyMap_of_weq {X Y : SSet.{u}} (g : X ⟶ Y) (hg : SSetW.IsWeakEquivalence g)
    (R : Type u) [CommRing R] (k : ℕ) : IsIso (SSet.homologyMap g (ModuleCat.of R R) k) :=
  (quasiIsoAt_iff_isIso_homologyMap _ k).1
    ((quasiIso_chainComplexMap_of_weakEquivalence g hg R).quasiIsoAt k)

/-- **The integral Hurewicz comparison for Kan complexes.** -/
theorem bijective_mapπ_of_isIso_homology_Z (f : K ⟶ L) (x : K _⦋0⦌) (n : ℕ)
    (hK0 : Subsingleton K.π₀) (hL0 : Subsingleton L.π₀)
    (hK : ∀ j < n + 1, Subsingleton (KanCx.π K (j + 1) x))
    (hL : ∀ j < n + 1, Subsingleton (KanCx.π L (j + 1) (f.app _ x)))
    (hH : IsIso (SSet.homologyMap f (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2))) :
    Function.Bijective (KanCx.mapπ f (rfl : f.app _ x = f.app _ x) :
      KanCx.π K (n + 2) x → KanCx.π L (n + 2) (f.app _ x)) := by
  have := pathConnectedSpace_realization x hK0
  have := pathConnectedSpace_realization (f.app _ x) hL0
  let g : C(SSet.toTop.obj K, SSet.toTop.obj L) := (SSet.toTop.map f).hom
  have hg : g (realPt K x) = realPt L (f.app _ x) := realMap_base f rfl
  have hX : ∀ k < n + 2, Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj K) (realPt K x)) := by
    intro k hk
    rcases k with _ | k
    · exact subsingleton_homotopyGroup_zero_of_pathConnected _
    · have := hK k (by omega)
      exact (realPiMulEquiv K x k).symm.injective.subsingleton
  have hY : ∀ k < n + 2,
      Subsingleton (HomotopyGroup (Fin k) (SSet.toTop.obj L) (realPt L (f.app _ x))) := by
    intro k hk
    rcases k with _ | k
    · exact subsingleton_homotopyGroup_zero_of_pathConnected _
    · have := hL k (by omega)
      exact (realPiMulEquiv L (f.app _ x) k).symm.injective.subsingleton
  have huK := isIso_homologyMap_of_weq (sSetTopAdj.unit.app K)
    (KanQuillen.isWeakEquivalence_unit K) (ULift.{u} ℤ) (n + 2)
  have huL := isIso_homologyMap_of_weq (sSetTopAdj.unit.app L)
    (KanQuillen.isWeakEquivalence_unit L) (ULift.{u} ℤ) (n + 2)
  have hu : sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) =
      f ≫ sSetTopAdj.unit.app L := (sSetTopAdj.unit.naturality f).symm
  have hcomp : IsIso (SSet.homologyMap (sSetTopAdj.unit.app K)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2) ≫
      SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
        (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2)) := by
    rw [← SSet.homologyMap_comp, hu, SSet.homologyMap_comp]
    exact IsIso.comp_isIso' hH huL
  have hH' : IsIso (SSet.homologyMap (TopCat.toSSet.map (SSet.toTop.map f))
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2)) :=
    IsIso.of_isIso_comp_left (SSet.homologyMap (sSetTopAdj.unit.app K)
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (n + 2)) _
  have hT := lTensor_bijective_of_homology (ULift.{u} ℤ) g hg hX hY hH'
  have hT0 := lTensor_bijective_of_ulift (R₀ := ℤ) _ hT
  have hb := bijective_of_lTensor_int _ hT0
  have hmap : Function.Bijective (HomotopyGroup.map (N := Fin (n + 2)) g hg) :=
    (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective
  have hsq : ⇑(realPiMulEquiv L (f.app _ x) (n + 1)) ∘ (KanCx.mapπ f rfl) =
      HomotopyGroup.map (N := Fin (n + 2)) g hg ∘ ⇑(realPiMulEquiv K x (n + 1)) :=
    funext fun s => (realMap_realPi f rfl (n + 1) s).symm
  have h2 : Function.Bijective (⇑(realPiMulEquiv L (f.app _ x) (n + 1)) ∘ (KanCx.mapπ f rfl)) := by
    rw [hsq]
    exact hmap.comp (realPiMulEquiv K x (n + 1)).bijective
  exact (Function.Bijective.of_comp_iff' (realPiMulEquiv L (f.app _ x) (n + 1)).bijective _).1 h2

end StableAdams.ArithmeticFractureSquare.ModP
