module

public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibre maps of composites

For maps of simplicial sets `q : X ⟶ B`, `q' : X' ⟶ B'`, `q'' : X'' ⟶ B''`, commuting squares
`(u, b)` from `q` to `q'` and `(u', b')` from `q'` to `q''`, and `φ : A' ⟶ B`:

* `fibMap_comp_eq`: the fibre map of the composite square over `φ` is the composite of the fibre
  maps of the two squares, over `φ` and over `φ ≫ b`;
* `weq_fibMap_comp`: it is a weak equivalence when both of those are;
* `weq_fibMap_congr`: a fibre map that is a weak equivalence remains one when the square is
  replaced by an equal one.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### Generic: fibre maps of composites -/

section Comp

variable {X X' X'' B B' B'' A' : SSet.{0}} (q : X ⟶ B) (q' : X' ⟶ B') (q'' : X'' ⟶ B'')
  {u : X ⟶ X'} {u' : X' ⟶ X''} {b : B ⟶ B'} {b' : B' ⟶ B''} (hu : u ≫ q' = q ≫ b) (hu' : u' ≫ q'' = q' ≫ b')
  (φ : A' ⟶ B)

theorem fibMap_comp_eq (h : (u ≫ u') ≫ q'' = q ≫ (b ≫ b')) :
    fibMap q q'' (u ≫ u') (b ≫ b') h φ =
      fibMap q q' u b hu φ ≫ fibMap q' q'' u' b' hu' (φ ≫ b) ≫
        (pullback.congrHom rfl (Category.assoc φ b b')).hom := by
  apply pullback.hom_ext <;> simp [fibMap]

/-- **Generic**: fibre maps of a composite over a composite base map. -/
theorem weq_fibMap_comp (h : (u ≫ u') ≫ q'' = q ≫ (b ≫ b'))
    (h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q q' u b hu φ))
    (h2 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q' q'' u' b' hu' (φ ≫ b))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q q'' (u ≫ u') (b ≫ b') h φ) := by
  rw [fibMap_comp_eq q q' q'' hu hu' φ h]
  exact h1.comp (h2.comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

omit q' in
theorem weq_fibMap_congr {v v' : X ⟶ X''} {c c' : B ⟶ B''} (h1 : v = v') (h2 : c = c')
    (hv : v ≫ q'' = q ≫ c) (hv' : v' ≫ q'' = q ≫ c')
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q q'' v c hv φ)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q q'' v' c' hv' φ) := by
  subst h1 h2
  exact h

end Comp

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
