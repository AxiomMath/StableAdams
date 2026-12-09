module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.QuotientCovering
public import TauCeti.AlgebraicTopology.Singular.ModuleChains.GroupHomology
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.SingularHomology.HomologyEquiv.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular homology of `P_θ` and of the actual homotopy fiber

* `pthetaHomologyIso E k n : Hₙ(P_θ; k) ≅ Hₙ(E_θ; k)` and `pthetaHomologyIsoAq E k n :
  Hₙ(P_θ; k) ≅ Hₙ(A_q; k)` (Mathlib group homology of the trivial representation, i.e. the
  homology of the inhomogeneous bar complex), for every commutative ring `k`: the contractible
  free quotient covering `E^M G × ℝ → P_θ` and the quotient-cover homology theorem;
* the weak equivalence `P_θ → F_f` induces isomorphisms on singular homology, so the same holds
  for the actual mapping-path fiber `F_f` of `f = B^M θ_T`;
* for `k = 𝔽_p`, `p ≠ q`: `H₀(F_f; k) ≅ k` and `Hₙ(F_f; k) = 0` for `n > 0`, and likewise for
  `P_θ`.

Singular homology is `TauCeti.singularChains k`, i.e. Mathlib's
`singularChainComplexFunctor (ModuleCat k)` at coefficient `k`, built on
`TopCat.toSSet`; the homology-equivalence
predicate `IsHomologyEquiv` is stated in the same model, so no further chain transport is needed.

The quotient-cover homology theorem
`IsQuotientCoveringMap.singularHomologyIsoGroupHomology` comes from Tau Ceti.
-/

open CategoryTheory Limits Topology MulOpposite
open StableAdams.ArithmeticFractureSquare.CircleJoin StableAdams.ArithmeticFractureSquare.PathModels TauCeti

set_option linter.unusedSectionVars false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichBar

variable {q : ℕ} [Fact q.Prime] (E : StableAdams.ArithmeticFractureSquare.ComplexEmbedding q)

/-- `u` as a morphism of `TopCat`. -/
def uHom : TopCat.of (EM (Gdisc q) × ℝ) ⟶ TopCat.of (Ptheta E.thetaT) :=
  TopCat.ofHom ⟨uMap E, continuous_uMap E⟩

/-- **`Hₙ(P_θ; k) ≅ Hₙ(A_q; k)`.** -/
def pthetaHomologyIsoAq (k : Type) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (Ptheta E.thetaT))).homology n ≅
      groupHomology (Rep.trivial k (StableAdams.ArithmeticFractureSquare.AqGroup q) k) n :=
  letI := actCoverAq E
  IsQuotientCoveringMap.singularHomologyIsoGroupHomology (p := uHom E)
    (isQuotientCoveringMap_uMap_Aq E) k n

/-- `P_θ → F_f` as a morphism of `TopCat`. -/
def fiberHom : TopCat.of (Ptheta E.thetaT) ⟶ TopCat.of (pathFiber (fθ E.thetaT) (π e₀)) :=
  TopCat.ofHom (pthetaFiberMap E.thetaT)

/-- **`P_θ → F_f` is a singular homology isomorphism** in every degree, for every commutative
ring `k`. -/
theorem isIso_homologyMap_fiberHom (k : Type) [CommRing k] (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap ((singularChains k).map (fiberHom E)) n) :=
  StableAdams.ArithmeticFractureSquare.DiscreteOrbit.isHomologyEquiv_of_isWeak k (fiberHom E)
    (isWeak_pthetaFiberMap E.thetaT) n

/-- **`Hₙ(F_f; k) ≅ Hₙ(A_q; k)`** for the actual mapping-path fiber. -/
def fiberHomologyIsoAq (k : Type) [CommRing k] (n : ℕ) :
    ((singularChains k).obj (TopCat.of (pathFiber (fθ E.thetaT) (π e₀)))).homology n ≅
      groupHomology (Rep.trivial k (StableAdams.ArithmeticFractureSquare.AqGroup q) k) n :=
  haveI := isIso_homologyMap_fiberHom E k n
  (asIso (HomologicalComplex.homologyMap ((singularChains k).map (fiberHom E)) n)).symm ≪≫
    pthetaHomologyIsoAq E k n

/-- **Mod-`p` acyclicity** of `P_θ` and of the actual homotopy fiber `F_f`, `p ≠ q`. -/
theorem fiber_mod_p_acyclic (p : ℕ) [Fact p.Prime] (hpq : p ≠ q) :
    Nonempty (((singularChains (ZMod p)).obj (TopCat.of (Ptheta E.thetaT))).homology 0 ≅
      ModuleCat.of (ZMod p) (ZMod p)) ∧
    (∀ n, 0 < n →
      IsZero (((singularChains (ZMod p)).obj (TopCat.of (Ptheta E.thetaT))).homology n)) ∧
    Nonempty (((singularChains (ZMod p)).obj
      (TopCat.of (pathFiber (fθ E.thetaT) (π e₀)))).homology 0 ≅ ModuleCat.of (ZMod p) (ZMod p)) ∧
    ∀ n, 0 < n → IsZero (((singularChains (ZMod p)).obj
      (TopCat.of (pathFiber (fθ E.thetaT) (π e₀)))).homology n) := by
  obtain ⟨⟨h0⟩, hn⟩ := StableAdams.ArithmeticFractureSquare.q_local_rational_group_mod_p_acyclicity (q := q) p hpq
  exact ⟨⟨pthetaHomologyIsoAq E (ZMod p) 0 ≪≫ h0⟩,
    fun n hn' => (hn n hn').of_iso (pthetaHomologyIsoAq E (ZMod p) n),
    ⟨fiberHomologyIsoAq E (ZMod p) 0 ≪≫ h0⟩,
    fun n hn' => (hn n hn').of_iso (fiberHomologyIsoAq E (ZMod p) n)⟩

end StableAdams.ArithmeticFractureSquare.TeichBar
