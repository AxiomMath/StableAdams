module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Homotopy.Cube.UnitInterval
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Topology.Homotopy.SerreFibration.ContractibleBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalence of fibre maps is invariant along paths

* `cweak_*`: the two-out-of-three and homeomorphism calculus for cubical weak equivalences.
* **`fibreFamily_weak`**: let `p : E → B` be an ordinary Serre fibration, `β : I → B` a path and
  `F : Y × I → E` a jointly continuous family over `β`. If the fibre map `F₀ : Y → E_{β 0}` is a cubical
  weak homotopy equivalence, so is every `F_t : Y → E_{β t}`. Proof (the retained route of
  `proof-rigid-equivalence-subspace-fibrations`): pull `p` back along `β`; this is Serre over the contractible
  `I`, so each endpoint-fibre inclusion `fibInclAt β s : E_{β s} → β*E` is weak (`cweak_fibInclAt`, via
  `fiberIncl_weak_of_contractible`); the maps `y ↦ (τ t, F(y, τ t))` give a homotopy in `β*E` from the slice at
  `0` to the slice at `t` (`pathHomotopy`), and the slice at `s` is `fibInclAt β s ∘ F_s` (`pathTot_slice`);
  homotopy invariance and two-out-of-three conclude.
-/

open scoped unitInterval Topology
open Set StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u v w

namespace StableAdams.ConnectiveComplexKTheory.Principalization

instance : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩

section Calc

variable {X : Type u} {Y : Type v} {Z : Type w} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

theorem cweak_comp {f : C(X, Y)} {g : C(Y, Z)} (hf : IsCubicalWeakEquivalence f)
    (hg : IsCubicalWeakEquivalence g) : IsCubicalWeakEquivalence (g.comp f) := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at *
  exact hg.comp hf

theorem cweak_of_comp_left {f : C(X, Y)} {g : C(Y, Z)} (hg : IsCubicalWeakEquivalence g)
    (hgf : IsCubicalWeakEquivalence (g.comp f)) : IsCubicalWeakEquivalence f := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at *
  exact hg.of_comp_left hgf

theorem cweak_of_comp_right {f : C(X, Y)} {g : C(Y, Z)} (hf : IsCubicalWeakEquivalence f)
    (hgf : IsCubicalWeakEquivalence (g.comp f)) : IsCubicalWeakEquivalence g := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at *
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right hf hgf

theorem cweak_homeo (e : X ≃ₜ Y) : IsCubicalWeakEquivalence (e : C(X, Y)) := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical]
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopyEquiv e.toHomotopyEquiv

end Calc

section Family

variable {Y : Type u} {E : Type v} {B : Type w} [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)}

/-- The fibre map at time `t`. -/
def famAt (β : C(I, B)) (F : C(Y × I, E)) (hF : ∀ q, p (F q) = β q.2) (t : I) : C(Y, fiber p (β t)) :=
  ⟨fun y => ⟨F (y, t), hF (y, t)⟩, (F.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

/-- The total-space map `Y × I → β*E`, `(y, t) ↦ (t, f_t(y))`. -/
def pathTot (β : C(I, B)) (F : C(Y × I, E)) (hF : ∀ q, p (F q) = β q.2) : C(Y × I, StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.pb β p) :=
  ⟨fun q => ⟨(q.2, F q), (hF q).symm⟩, (continuous_snd.prodMk F.continuous).subtype_mk _⟩

/-- The slice `y ↦ (y, s)`. -/
def sliceAt (s : I) : C(Y, Y × I) := ⟨fun y => (y, s), continuous_id.prodMk continuous_const⟩

/-- The fibre over `s`, included in `β*E`, after identifying it with `E_{β s}`. -/
def fibInclAt (β : C(I, B)) (s : I) : C(fiber p (β s), StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.pb β p) :=
  (fiberIncl (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.pbFst β p) s).comp
    ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.pbFibreHomeo β p s).symm : C(fiber p (β s), fiber (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.pbFst β p) s))

theorem pathTot_slice (β : C(I, B)) (F : C(Y × I, E)) (hF : ∀ q, p (F q) = β q.2) (s : I) :
    (pathTot β F hF).comp (sliceAt s) = (fibInclAt β s).comp (famAt β F hF s) := by
  ext y <;> rfl

/-- **The homotopy `y ↦ (τ t, f_{τ t}(y))`** between the slices at `0` and `t`. -/
def pathHomotopy (β : C(I, B)) (F : C(Y × I, E)) (hF : ∀ q, p (F q) = β q.2) (t : I) :
    ((pathTot β F hF).comp (sliceAt 0)).Homotopy ((pathTot β F hF).comp (sliceAt t)) where
  toFun q := pathTot β F hF (q.2, q.1 * t)
  continuous_toFun := (pathTot β F hF).continuous.comp
    (continuous_snd.prodMk (continuous_fst.mul continuous_const))
  map_zero_left y := by simp [sliceAt]
  map_one_left y := by simp [sliceAt]

/-- The endpoint-fibre inclusions over the contractible interval are weak. -/
theorem cweak_fibInclAt (hp : IsSerreFibration p) (β : C(I, B)) (s : I) :
    IsCubicalWeakEquivalence (fibInclAt (p := p) β s) :=
  cweak_comp (cweak_homeo _) (fiberIncl_weak_of_contractible (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerreFibration_pbFst β hp) s)

/-- **Path invariance of fibrewise weak equivalence**, by the retained interval-total-space route. -/
theorem fibreFamily_weak (hp : IsSerreFibration p) (β : C(I, B)) (F : C(Y × I, E))
    (hF : ∀ q, p (F q) = β q.2) (h0 : IsCubicalWeakEquivalence (famAt β F hF 0)) (t : I) :
    IsCubicalWeakEquivalence (famAt β F hF t) := by
  have hA : ∀ s, IsCubicalWeakEquivalence (fibInclAt (p := p) β s) := cweak_fibInclAt hp β
  have hs0 : IsCubicalWeakEquivalence ((pathTot β F hF).comp (sliceAt 0)) := by
    rw [pathTot_slice]; exact cweak_comp h0 (hA 0)
  have hst : IsCubicalWeakEquivalence ((pathTot β F hF).comp (sliceAt t)) := by
    rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical] at hs0 ⊢
    exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homotopic ⟨pathHomotopy β F hF t⟩ hs0
  rw [pathTot_slice] at hst
  exact cweak_of_comp_left (hA t) hst

end Family

end StableAdams.ConnectiveComplexKTheory.Principalization
