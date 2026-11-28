module

public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.LiftingConnectivity
import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Bousfield–Kan completion over a prime field `ℤ ↠ R` preserves connectivity

For a pointed simplicial set `X` whose reduced `R`-homology vanishes in degrees `≤ c`, and
`Z = resolution (simplicialMonad R) X`:

* `isConnectedMap_totToTotS_int`: `Tot Z ⟶ Tot_s Z` is `(c+1)`-connected (slope-one growth
  `normalizedGrowth_slope`, the stage lifting lemma and its passage to the limit);
* `tot0Iso_int`: `Tot_0 Z ≅ U (V X)`;
* **`tot_connected_int`**: `Tot Z` has one component and `π_{j+1}(Tot Z, x) = 1` for `j < c`, at every
  vertex; over `𝔽_p` this is the statement for `Totalization.completion p X`.

Over `𝔽_p` the stages of the tower do not become more highly connected (the characteristic-zero
slope `c + 1` fails), so the connectivity of `Tot` is exactly that of `Tot_0`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {R : Type u} [Field R] (hZ : ∀ c : R, ∃ n : ℤ, (n : R) = c)
  (X : SSet.{u}) (x₀ : X _⦋0⦌) (c : ℕ)
  (hX : ∀ k ≤ c, Subsingleton ((moore (V R X)).homology k))

include hZ hX in
/-- **`Tot Z ⟶ Tot_s Z` is `(c+1)`-connected** over a prime field `ℤ ↠ R`. -/
theorem isConnectedMap_totToTotS_int (s : ℕ) :
    letI := tot_kanComplex_of_reedyFib (resolution (simplicialMonad R) X)
      (reedyFib_of_linear (Lres (R := R) X x₀))
    letI := totS_kanComplex (reedyFib_of_linear (Lres (R := R) X x₀)) s
    IsConnectedMap (c + 1) ((totToTotS s).app (resolution (simplicialMonad R) X)) :=
  letI := tot_kanComplex_of_reedyFib (resolution (simplicialMonad R) X)
    (reedyFib_of_linear (Lres (R := R) X x₀))
  letI := totS_kanComplex (reedyFib_of_linear (Lres (R := R) X x₀)) s
  isConnectedMap_of_hasLiftingProperty _ _ fun k hk =>
    hasLiftingProperty_totToTotS_of_tower _ _ s fun j =>
      hasLiftingProperty_totSSucc_of_homology (Lres (R := R) X x₀) (s + j) k fun i hi =>
        normalizedGrowth_slope hZ X x₀ c hX (s + j) i (by omega)

/-- `Tot_0 (C^•_{A_R} X) ≅ Map(Δ[0], A_R X) ≅ A_R X ≅ U (V X)`. -/
def tot0Iso_int :
    (TotS 0).obj (resolution (simplicialMonad R) X) ≅ SimplicialModel.U (V R X) :=
  asIso (totStageTop _ 0) ≪≫ mapSZeroIso _ ≪≫ transl R X x₀

include hZ hX in
/-- **The completion over a prime field `ℤ ↠ R` preserves connectivity.** If the reduced
`R`-homology of `X` vanishes in degrees `≤ c`, then `Tot (C^•_{A_R} X)` has one component and
`π_{j+1}` trivial at every vertex for `j < c`. -/
theorem tot_connected_int :
    letI := tot_kanComplex_of_reedyFib (resolution (simplicialMonad R) X)
      (reedyFib_of_linear (Lres (R := R) X x₀))
    Subsingleton (Tot.obj (resolution (simplicialMonad R) X)).π₀ ∧
      ∀ j < c, ∀ x, Subsingleton (KanCx.π (Tot.obj (resolution (simplicialMonad R) X)) (j + 1) x) := by
  let _ := tot_kanComplex_of_reedyFib (resolution (simplicialMonad R) X)
    (reedyFib_of_linear (Lres (R := R) X x₀))
  let L := Lres (R := R) X x₀
  let _ := totS_kanComplex (reedyFib_of_linear L) 0
  have hconn := isConnectedMap_totToTotS_int hZ X x₀ c hX 0
  let e := tot0Iso_int (R := R) X x₀
  have h0 : Subsingleton (SimplicialModel.U (V R X)).π₀ :=
    subsingleton_π₀_U _ (hX 0 (by omega))
  have h0' : Subsingleton ((TotS 0).obj (resolution (simplicialMonad R) X)).π₀ :=
    (Models.mapπ₀_bijective_of_iso e).injective.subsingleton
  refine ⟨(hconn.injective_π₀ (by omega)).subsingleton, fun j hj x => ?_⟩
  have := hX (j + 1) (by omega)
  have : Subsingleton (KanCx.π (SimplicialModel.U (V R X)) (j + 1)
      (e.hom.app _ (((totToTotS 0).app (resolution (simplicialMonad R) X)).app _ x))) :=
    (vertexEquiv _ j _).injective.subsingleton
  have : Subsingleton (KanCx.π ((TotS 0).obj (resolution (simplicialMonad R) X)) (j + 1)
      (((totToTotS 0).app (resolution (simplicialMonad R) X)).app _ x)) :=
    (mapπ_bijective_of_iso e (j + 1) _).injective.subsingleton
  exact (hconn.bijective_π j x (by omega)).injective.subsingleton

end StableAdams.ArithmeticFractureSquare.ModP
