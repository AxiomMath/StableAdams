module

public import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.SharpRange
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational completion unit in the first nonvanishing homotopy degree

* `reducedHomology_vanish_of_connected`: a Kan complex with one component whose `π_{j+1}` vanish
  at every vertex for `j < N` has vanishing reduced rational homology in degrees `≤ N`;
* `ratCompletion_connected`: if the reduced rational homology of `Y` vanishes in degrees `≤ c`
  (`c ≥ 1`), then `ℚ_∞ Y` has one component and `π_{j+1}(ℚ_∞ Y, x) = 1` for `j < c`, at every
  vertex;
* **`bijective_mapπ_ratCompletionUnit`**: for an `(n+1)`-connected Kan complex `B` (`π_{j+1}`
  trivial at every vertex for `j ≤ n`) with uniquely divisible `π_{n+2}`, the unit
  `B ⟶ ℚ_∞ B` is bijective on `π_{n+2}`.
-/

open CategoryTheory Limits Simplicial Opposite AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized

/-- **Connectivity gives vanishing reduced rational homology.** -/
theorem reducedHomology_vanish_of_connected (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌)
    (h0 : Subsingleton Y.π₀) (N : ℕ) (h : ∀ j < N, ∀ y, Subsingleton (KanCx.π Y (j + 1) y)) :
    ∀ k ≤ N, Subsingleton ((moore (V Qu.{u} Y)).homology k) := by
  let f := stdSimplex.isTerminalObj₀.from Y
  have hc : IsConnectedMap (N + 1) f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk y₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hk => by
        have := h k (by omega) x
        have := subsingleton_π_stdSimplex_zero (k + 1) (f.app _ x)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
      surjective_π := fun k x _ => by
        have := subsingleton_π_stdSimplex_zero (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u}
    (N + 1) f hc
  intro k hk
  have hiso := (mooreHomology_Vmap Qu.{u} f (x₀ := y₀) rfl k).1 (hH.isIso k (by omega))
  have hZ := (isZero_moore_homology_V_stdSimplex_zero.{u} k).of_iso (asIso
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map
      (Vmap Qu.{u} f)) k))
  exact subsingleton_of_isZero hZ

/-- **Connectivity of `ℚ_∞ Y`.** -/
theorem ratCompletion_connected (Y : SSet.{u}) (y₀ : Y _⦋0⦌) (c : ℕ) (hc : 1 ≤ c)
    (hY : ∀ k ≤ c, Subsingleton ((moore (V Qu.{u} Y)).homology k)) :
    letI := kanComplex_ratCompletion Y y₀
    Subsingleton (ratCompletion Y).π₀ ∧
      ∀ j < c, ∀ x, Subsingleton (KanCx.π (ratCompletion Y) (j + 1) x) := by
  let _ := kanComplex_ratCompletion Y y₀
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad Qu.{u}) Y)) :=
    kanComplex_ratCompletion Y y₀
  let L := Lres (R := Qu.{u}) Y y₀
  let _ := totS_kanComplex (reedyFib_of_linear L) 0
  have hconn := isConnectedMap_totToTotS_Qu Y y₀ c hc hY 0
  let e := ratTot0Iso Y y₀
  have h0 : Subsingleton (SimplicialModel.U (V Qu.{u} Y)).π₀ :=
    subsingleton_π₀_U _ (hY 0 (by omega))
  have h0' : Subsingleton ((TotS 0).obj (resolution (simplicialMonad Qu.{u}) Y)).π₀ :=
    (Models.mapπ₀_bijective_of_iso e).injective.subsingleton
  refine ⟨(hconn.injective_π₀ (by omega)).subsingleton, fun j hj x => ?_⟩
  have := hY (j + 1) (by omega)
  have : Subsingleton (KanCx.π (SimplicialModel.U (V Qu.{u} Y)) (j + 1)
      (e.hom.app _ (((totToTotS 0).app (resolution (simplicialMonad Qu.{u}) Y)).app _ x))) :=
    (vertexEquiv _ j _).injective.subsingleton
  have : Subsingleton (KanCx.π ((TotS 0).obj (resolution (simplicialMonad Qu.{u}) Y)) (j + 1)
      (((totToTotS 0).app (resolution (simplicialMonad Qu.{u}) Y)).app _ x)) :=
    (mapπ_bijective_of_iso e (j + 1) _).injective.subsingleton
  exact (hconn.bijective_π j x (by omega)).injective.subsingleton

/-- **The unit is bijective on the first nonvanishing homotopy group.** -/
theorem bijective_mapπ_ratCompletionUnit (B : SSet.{u}) [KanComplex B] (b₀ : B _⦋0⦌) (n : ℕ)
    (h0 : Subsingleton B.π₀) (hc : ∀ j < n + 1, ∀ y, Subsingleton (KanCx.π B (j + 1) y))
    (hd : UniquelyDivisible (KanCx.π B (n + 2) b₀)) :
    letI := kanComplex_ratCompletion B b₀
    Function.Bijective (KanCx.mapπ (ratCompletionUnit B) rfl :
      KanCx.π B (n + 2) b₀ → KanCx.π (ratCompletion B) (n + 2) ((ratCompletionUnit B).app _ b₀)) := by
  let _ := kanComplex_ratCompletion B b₀
  have hY := reducedHomology_vanish_of_connected B b₀ h0 (n + 1) hc
  obtain ⟨t0, tj⟩ := ratCompletion_connected B b₀ (n + 1) (by omega) hY
  have hY1 : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} B)).homology k) := fun k hk =>
    hY k (by omega)
  have hud := (ratCompletion_simplyConnected_rational B b₀ hY1).2.2 n
    ((ratCompletionUnit B).app _ b₀)
  have hH : IsIso (SSet.homologyMap (ratCompletionUnit B) QMod.{u} (n + 2)) :=
    StageTwo.isIso_homologyMap_ratCompletionUnit_three_c B b₀ hY (by omega) (n + 2) (by omega)
  exact bijective_mapπ_of_isIso_homology (ratCompletionUnit B) b₀ n h0 t0
    (fun j hj => hc j hj b₀) (fun j hj => tj j hj _) hd hud hH

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
