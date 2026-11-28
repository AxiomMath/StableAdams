module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.Chains
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Order.Algebra
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.Data.EReal.Operations
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# Reduced and unreduced simplicial homology

For a pointed simplicial set `X` and a coefficient module `R`:

* `ptSSet`, `ptToSSet X`: the constant point and the basepoint inclusion `* ⟶ X` (a monomorphism);
  `ptSSet` has dimension `< 1`;
* `redCofork_isColimit`: `redChains R X` is the cokernel of `C(*; R) ⟶ C(X; R)` (Mathlib's chains),
  degreewise by definition of `ZT`; hence `redChainsIsoPair : (pair (*, X)).chainComplex ≅ redChains`;
* **`isZero_homology_of_redHomology`**: in every degree `j ≥ 1`, if the reduced homology vanishes then
  so does the actual simplicial homology `H_j(X; R)` (`SSet.homology`), by the exact sequence of the
  pair `H_j(*) → H_j(X) → H_j(X, *)` and `H_j(*) = 0`.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open StableAdams.GammaSpaceHomotopyTheory

variable (R : ModuleCat.{u} ℤ)

/-- The constant point simplicial set. -/
abbrev ptSSet : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

/-- The basepoint inclusion. -/
def ptToSSet (X : PtSSet.{u}) : ptSSet ⟶ PtSSet.toSSet.obj X where
  app n := TypeCat.ofHom (ptFun (X.obj n))
  naturality m n θ := by
    ext x
    exact ((X.map θ).map_point).symm

instance (X : PtSSet.{u}) : Mono (ptToSSet X) := by
  have : ∀ n, Mono ((ptToSSet X).app n) := fun n => (mono_iff_injective _).2 (fun a b _ => rfl)
  exact NatTrans.mono_of_mono_app _

instance : ptSSet.{u}.HasDimensionLT 1 where
  degenerate_eq_top n hn := by
    ext x
    simp only [Set.top_eq_univ, Set.mem_univ, iff_true]
    refine ⟨0, by omega, SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, PUnit.unit, ?_⟩
    rfl

/-- The pair `(*, X)`. -/
abbrev ptPair (X : PtSSet.{u}) : SSetPair.{u} := SSetPair.of (ptToSSet X)

/-- The projection of chains onto reduced chains, as a natural transformation of simplicial modules. -/
def redπNat (X : PtSSet.{u}) : PtSSet.toSSet.obj X ⋙ sigmaConst.obj R ⟶ X ⋙ ZT R where
  app n := cokernel.π (ptSummand R (X.obj n))
  naturality _ _ θ := (π_ZT_map R (X.map θ)).symm

/-- The projection of chain complexes. -/
def redπ (X : PtSSet.{u}) : (PtSSet.toSSet.obj X).chainComplex R ⟶ redChains R X :=
  (alternatingFaceMapComplex (ModuleCat.{u} ℤ)).map (redπNat R X)

theorem redπ_condition (X : PtSSet.{u}) : SSet.chainComplexMap (ptToSSet X) R ≫ redπ R X = 0 := by
  ext n : 1
  exact cokernel.condition (ptSummand R (X.obj (op ⦋n⦌)))

/-- The reduced chains as a cokernel cofork. -/
abbrev redCofork (X : PtSSet.{u}) : CokernelCofork (SSet.chainComplexMap (ptToSSet X) R) :=
  CokernelCofork.ofπ (redπ R X) (redπ_condition R X)

/-- **The reduced chains are the cokernel of the chains of the basepoint.** -/
def redCofork_isColimit (X : PtSSet.{u}) : IsColimit (redCofork R X) :=
  HomologicalComplex.isColimitOfEval _ _ fun n =>
    ((redCofork R X).isColimitMapCoconeEquiv (HomologicalComplex.eval _ _ n)).symm
      (cokernelIsCokernel (ptSummand R (X.obj (op ⦋n⦌))))

/-- The relative chains of `(*, X)` are the reduced chains. -/
def redChainsIsoPair (X : PtSSet.{u}) : (ptPair X).chainComplex R ≅ redChains R X :=
  IsColimit.coconePointUniqueUpToIso ((ptPair X).isColimitCokernelCoforkChainComplex R)
    (redCofork_isColimit R X)

/-- **Reduced homology controls homology in positive degrees.** -/
theorem isZero_homology_of_redHomology (X : PtSSet.{u}) (j : ℕ) (hj : 1 ≤ j)
    (h : IsZero ((redChains R X).homology j)) : IsZero ((PtSSet.toSSet.obj X).homology R j) := by
  have hex := (ptPair X).homology_exact₂ R j
  refine hex.isZero_X₂ ?_ ?_
  · exact (ptSSet.isZero_homology_of_hasDimensionLT R j 1 hj).eq_of_src _ _
  · refine IsZero.eq_of_tgt ?_ _ _
    exact h.of_iso ((HomologicalComplex.homologyFunctor _ _ j).mapIso (redChainsIsoPair R X))

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
