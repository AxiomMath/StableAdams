module

public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.CircleShift
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.Reduced.Chains
public import StableAdams.Algebra.Homology.EilenbergZilber.AlexanderWhitneyShuffle
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
import StableAdams.Algebra.Homology.TotalComplex.VanishingOfRows
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The reduced homology of `∇(B)ₙ` vanishes below `n`

For every Γ-space `B` (reducedness is part of `GammaSpace`; no specialness is used) and every
`j < n`, the reduced simplicial homology `H̃_j(∇(B)ₙ)` (`redChains`) is zero.

Induction on `n`. Write `∇(B)ₙ₊₁ = diag(a ↦ ∇(B⟨a⟩)ₙ)` and apply `ZT` degreewise
(`nablaBisZDiagIso`). The bicomplex of the bisimplicial abelian group (outer index the simplicial
degree of `∇(B⟨a⟩)ₙ`, inner index `a`) has as row `a` the reduced chains of `∇(B⟨a⟩)ₙ`: zero for
`a = 0`
(`nablaBis_zero_subsingleton`), and with homology zero below `n` for every `a` by induction applied
to the Γ-space `B⟨a⟩`. Hence its total homology vanishes in degrees `≤ n`
(`isZero_total_homology_of_rows`), and the Eilenberg–Zilber shuffle map is a quasi-isomorphism
onto the chains of the diagonal (`StableAdams.ConnectiveComplexKTheory.quasiIso_shuffleMap`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaConnectivity

open StableAdams.GammaSpaceHomotopyTheory SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- The bisimplicial abelian group of `nablaBis B n`, outer index the inner degree. -/
abbrev nablaBisZ (R : ModuleCat.{u} ℤ) (B : GammaSpace.{u}) (n : ℕ) : BisimplicialObject (ModuleCat.{u} ℤ) :=
  (nablaBis B n).flip ⋙ (Functor.whiskeringRight _ _ _).obj (ZT R)

/-- The diagonal of `nablaBisZ B n` is `ZT` of `∇(B)ₙ₊₁`. -/
def nablaBisZDiagIso (R : ModuleCat.{u} ℤ) (B : GammaSpace.{u}) (n : ℕ) :
    diag.obj (nablaBisZ R B n) ≅ B.nablaLevel (n + 1) ⋙ ZT R :=
  NatIso.ofComponents (fun k => Iso.refl _) (fun {k l} θ => by
    dsimp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    change (ZT R).map (((nablaBis B n).obj k).map θ) ≫ (ZT R).map (((nablaBis B n).map θ).app l) =
      (ZT R).map ((B.nablaLevel (n + 1)).map θ)
    rw [← (ZT R).map_comp, ((nablaBis B n).map θ).naturality θ]
    exact congrArg (ZT R).map (nablaBis_diag_map B n θ))

/-- **Reduced homology of `∇(B)ₙ` vanishes below `n`.** -/
theorem isZero_redHomology_nablaLevel (R : ModuleCat.{u} ℤ) :
    ∀ (n : ℕ) (B : GammaSpace.{u}) (j : ℕ), j < n → IsZero ((redChains R (B.nablaLevel n)).homology j) := by
  intro n
  induction n with
  | zero => intro B j hj; omega
  | succ n ih =>
    intro B j hj
    let Y := nablaBisZ R B n
    have hrow : ∀ p q, p + q ≤ n → IsZero ((bicRow (doubleComplex Y) q).homology p) := by
      intro p q hpq
      refine IsZero.of_iso ?_ ((homologyFunctor _ _ p).mapIso (rowIso Y q))
      rcases q with _ | q
      · refine IsZero.of_iso ?_ (Iso.refl _)
        have hz : ∀ m, IsZero (((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).obj (outerRow Y 0)).X m) :=
          fun m => by
            exact @isZero_ZT_of_subsingleton R (((nablaBis B n).obj (op ⦋0⦌)).obj (op ⦋m⦌))
              (nablaBis_zero_subsingleton B n (op ⦋m⦌))
        exact ShortComplex.isZero_homology_of_isZero_X₂ _ (hz p)
      · exact ih (gammaShift B (op ⦋q + 1⦌)) p (by omega)
    have htot := isZero_total_homology_of_rows n (doubleComplex Y) hrow j (by omega)
    have h1 : IsZero ((F₁.obj Y).homology j) := htot
    have h2 : IsZero ((F₂.obj Y).homology j) :=
      h1.of_iso (asIso (homologyMap (shuffleMap Y) j)).symm
    exact h2.of_iso ((homologyFunctor _ _ j).mapIso
      ((alternatingFaceMapComplex (ModuleCat.{u} ℤ)).mapIso (nablaBisZDiagIso R B n))).symm

end StableAdams.ConnectiveComplexKTheory.GammaConnectivity
