module

public import StableAdams.AlgebraicTopology.Completion.Rational.UniqueDivisibility
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.Growth
public import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
public import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
public import StableAdams.AlgebraicTopology.SimplicialModule.MappingSpace.BoundaryExtension
public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ℚ`-completion of a simply connected space is a simply connected rational space

Let `Y` be a simplicial set with a vertex `y₀` whose reduced `ULift ℚ`-homology vanishes in degrees
`≤ 1`, and `Z = resolution (simplicialMonad Qu) Y`, so that `ratCompletion Y = Tot Z`.

* **(R1) `ratCompletion_simplyConnected_rational`**: `Tot Z` is a Kan complex, `π₀(Tot Z) = *`,
  `π₁(Tot Z, x) = 1` at every vertex, and every `π_{k+2}(Tot Z, x)` is uniquely divisible
  (`UniquelyDivisible`: every power map `g ↦ g ^ s`, `s ≠ 0`, is bijective; for these abelian groups,
  a `ℚ`-vector space structure). Proof: `Tot_0 Z ≅ Map(Δ[0], Z^0) ≅ A_ℚ Y ≅ U (V Y)`; the fibres of
  `Tot_{s+1} Z ⟶ Tot_s Z` are simplicial `ℚ`-modules (`totSSuccFibreModIso`), so by the long exact
  sequence every `π_{k+2}(Tot_s Z)` is uniquely divisible (`uniquelyDivisible_totS`); the
  convergence theorem `isConnectedMap_totToTotS_Qu` transfers this, and `π₀`, `π₁`, to
  `Tot Z`.
* `reducedHomology_vanish_of_simplyConnected`: for a Kan complex with `π₀ = *` and `π₁ = 1` the
  reduced `ℚ`-homology vanishes in degrees `≤ 1` (relative Hurewicz,
  `piToHomologyConnectivity`, applied to `Y ⟶ Δ[0]`).
* **(R2)** `RatUnitHomologyIso` (a named `Prop`): for every simply connected Kan complex `Y`
  (`π₀ = *`, `π₁ = 1`) whose higher homotopy groups at a vertex are uniquely divisible, the unit
  `ratCompletionUnit Y : Y ⟶ ℚ_∞ Y` is a `ℚ`-homology isomorphism.
  - `isWeakEquivalence_ratCompletionUnit_of_ratUnitHomologyIso`: under it, that unit is a weak
    equivalence (R1 + the rational Whitehead theorem `isWeakEquivalence_of_isRatHomologyEquiv`);
  - `sing_hypotheses`: `Sing T` satisfies its hypotheses for every simply connected space `T`
    with uniquely divisible higher homotopy groups at a point.
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra AlgebraicTopology
open scoped Topology.Homotopy Topology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.Reedy
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.BKCoefficient StableAdams.ArithmeticFractureSquare.SphereDegree

/-! ### Homotopy of `U G` in low degrees -/

section Low

variable {R : Type u} [Ring R] (G : SimplicialObject (ModuleCat.{u} R))

lemma subsingleton_π₀_U (h : Subsingleton ((moore G).homology 0)) :
    Subsingleton (SimplicialModel.U G).π₀ := by
  have := subsingleton_π_U (G := G) 0 h
  exact (Milnor.π0Equiv (zeroV G)).symm.injective.subsingleton

lemma subsingleton_π_one_U (h : Subsingleton ((moore G).homology 1))
    (a : (SimplicialModel.U G) _⦋0⦌) : Subsingleton (KanCx.π (SimplicialModel.U G) 1 a) :=
  (vertexEquiv G 0 a).injective.subsingleton

end Low

/-! ### (R1) The `ℚ`-completion of a simply connected simplicial set -/

section R1

variable (Y : SSet.{u}) (y₀ : Y _⦋0⦌)

/-- `ℚ_∞ Y` is a Kan complex (for `Y` with a vertex). -/
theorem kanComplex_ratCompletion (Y : SSet.{u}) (y₀ : Y _⦋0⦌) : KanComplex (ratCompletion Y) :=
  tot_kanComplex_of_reedyFib (resolution (simplicialMonad Qu.{u}) Y)
    (reedyFib_of_linear (Lres (R := Qu.{u}) Y y₀))

/-- `Tot_0 (C^•_{A_ℚ} Y) ≅ Map(Δ[0], A_ℚ Y) ≅ A_ℚ Y ≅ U (V Y)`. -/
def ratTot0Iso :
    (TotS 0).obj (resolution (simplicialMonad Qu.{u}) Y) ≅ SimplicialModel.U (V Qu.{u} Y) :=
  asIso (totStageTop _ 0) ≪≫ mapSZeroIso _ ≪≫ transl Qu.{u} Y y₀

/-- **(R1) The `ℚ`-completion of a simply connected simplicial set is a simply connected Kan
complex with uniquely divisible higher homotopy groups.** If the reduced `ULift ℚ`-homology of
`Y` vanishes in degrees `≤ 1`, then `ℚ_∞ Y = Tot (C^•_{A_ℚ} Y)` is a Kan complex with `π₀ = *`,
`π₁ = 1` at every vertex, and `π_{k+2}(ℚ_∞ Y, x)` uniquely divisible at every vertex `x`. -/
theorem ratCompletion_simplyConnected_rational
    (hY : ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k)) :
    letI := kanComplex_ratCompletion Y y₀
    Subsingleton (ratCompletion Y).π₀ ∧ (∀ x, Subsingleton (KanCx.π (ratCompletion Y) 1 x)) ∧
      ∀ (k : ℕ) (x : (ratCompletion Y) _⦋0⦌),
        UniquelyDivisible (KanCx.π (ratCompletion Y) (k + 2) x) := by
  let _ := kanComplex_ratCompletion Y y₀
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad Qu.{u}) Y)) :=
    kanComplex_ratCompletion Y y₀
  let L := Lres (R := Qu.{u}) Y y₀
  let _ := totS_kanComplex (reedyFib_of_linear L) 0
  have hconn := isConnectedMap_totToTotS_Qu Y y₀ 1 le_rfl hY 0
  let e := ratTot0Iso Y y₀
  have h0 : Subsingleton (SimplicialModel.U (V Qu.{u} Y)).π₀ :=
    subsingleton_π₀_U _ (hY 0 (by omega))
  have h0' : Subsingleton ((TotS 0).obj (resolution (simplicialMonad Qu.{u}) Y)).π₀ :=
    (Models.mapπ₀_bijective_of_iso e).injective.subsingleton
  refine ⟨?_, fun x => ?_, fun k x => ?_⟩
  · exact (hconn.injective_π₀ (by omega)).subsingleton
  · have := subsingleton_π_one_U _ (hY 1 le_rfl)
      (e.hom.app _ (((totToTotS 0).app (resolution (simplicialMonad Qu.{u}) Y)).app _ x))
    have : Subsingleton (KanCx.π ((TotS 0).obj (resolution (simplicialMonad Qu.{u}) Y)) 1
        (((totToTotS 0).app (resolution (simplicialMonad Qu.{u}) Y)).app _ x)) :=
      (mapπ_bijective_of_iso e 1 _).injective.subsingleton
    exact (hconn.bijective_π 0 x (by omega)).injective.subsingleton
  · exact uniquelyDivisible_tot L 1 le_rfl (normalizedGrowth_all StableRange.Qu_surj Y y₀ 1 le_rfl hY) k x

end R1

/-! ### Simple connectivity and reduced homology -/

section Hurewicz

/-- `V` of the point vanishes. -/
lemma subsingleton_Vsub (S : Type u) [Subsingleton S] : Subsingleton (Vsub Qu.{u} S) := by
  have key : ∀ c : Vsub Qu.{u} S, (c : S →₀ Qu.{u}) = 0 := by
    intro c
    ext t
    have hc : Affine.aug Qu.{u} (c : S →₀ Qu.{u}) = 0 := (mem_Vsub Qu.{u} _).1 c.2
    have hs : (c : S →₀ Qu.{u}) = Finsupp.single t ((c : S →₀ Qu.{u}) t) := by
      ext t'
      rw [Subsingleton.elim t' t, Finsupp.single_eq_same]
    rw [hs, Affine.aug, Finsupp.sum_single_index rfl] at hc
    exact congrArg ULift.down hc
  exact ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩

lemma subsingleton_V_stdSimplex_zero (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((V Qu.{u} (Δ[0] : SSet.{u})).obj n) := by
  have : Subsingleton ((Δ[0] : SSet.{u}).obj n) := by
    refine ⟨fun a b => stdSimplex.objEquiv.injective ?_⟩
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  exact subsingleton_Vsub ((Δ[0] : SSet.{u}).obj n)

lemma isZero_moore_homology_V_stdSimplex_zero (k : ℕ) :
    IsZero ((moore (V Qu.{u} (Δ[0] : SSet.{u}))).homology k) := by
  have := subsingleton_V_stdSimplex_zero.{u} (op ⦋k⦌)
  have : Subsingleton ((moore (V Qu.{u} (Δ[0] : SSet.{u}))).X k) :=
    (mooreIncl_injective _ k).subsingleton
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((moore (V Qu.{u} (Δ[0] : SSet.{u}))).X k))

/-- **Simply connected Kan complexes have vanishing reduced `ℚ`-homology in degrees `≤ 1`**
(relative Hurewicz, `piToHomologyConnectivity`). -/
theorem reducedHomology_vanish_of_simplyConnected (Y : SSet.{u}) [KanComplex Y]
    (y₀ : Y _⦋0⦌) (h0 : Subsingleton Y.π₀) (h1 : ∀ y, Subsingleton (KanCx.π Y 1 y)) :
    ∀ k ≤ 1, Subsingleton ((moore (V Qu.{u} Y)).homology k) := by
  let f := stdSimplex.isTerminalObj₀.from Y
  have hpt : ∀ (n : ℕ) (v : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) n v) :=
    fun n v => subsingleton_π_stdSimplex_zero n v
  have hpt0 : Subsingleton (Δ[0] : SSet.{u}).π₀ := by
    have := hpt 0 (f.app _ y₀)
    exact (Milnor.π0Equiv (f.app _ y₀)).symm.injective.subsingleton
  have hc : IsConnectedMap 2 f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk y₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hk => by
        obtain rfl : k = 0 := by omega
        have := hpt 1 (f.app _ x)
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
      surjective_π := fun k x _ => by
        have := hpt (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u} 2 f hc
  intro k hk
  have hiso := (mooreHomology_Vmap Qu.{u} f (x₀ := y₀) rfl k).1 (hH.isIso k (by omega))
  have hZ := (isZero_moore_homology_V_stdSimplex_zero.{u} k).of_iso (asIso
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map
      (Vmap Qu.{u} f)) k))
  exact subsingleton_of_isZero hZ

end Hurewicz

/-! ### (R2) The reduction -/

section R2

/-- **The input (R2).** For every simply connected Kan complex `Y` (`π₀ = *`, `π₁ = 1` at
every vertex) whose higher homotopy groups at a vertex `y₀` are uniquely divisible, the unit
`ratCompletionUnit Y : Y ⟶ ℚ_∞ Y` is a `ULift ℚ`-homology isomorphism. It is proved in
`Killing.ratUnitHomologyIso`. -/
def RatUnitHomologyIso : Prop :=
  ∀ (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌), Subsingleton Y.π₀ →
    (∀ y, Subsingleton (KanCx.π Y 1 y)) → (∀ k, UniquelyDivisible (KanCx.π Y (k + 2) y₀)) →
      IsRatHomologyEquiv (ratCompletionUnit Y)

/-- **The unit of a simply connected rational Kan complex is a weak equivalence as soon as it is a
rational homology isomorphism** (R1 + rational Whitehead). -/
theorem isWeakEquivalence_ratCompletionUnit_of_isRatHomologyEquiv (Y : SSet.{u}) [KanComplex Y]
    (y₀ : Y _⦋0⦌) (h0 : Subsingleton Y.π₀) (h1 : ∀ y, Subsingleton (KanCx.π Y 1 y))
    (hk : ∀ k, UniquelyDivisible (KanCx.π Y (k + 2) y₀))
    (hH : IsRatHomologyEquiv (ratCompletionUnit Y)) :
    SSetW.IsWeakEquivalence (ratCompletionUnit Y) := by
  have hY := reducedHomology_vanish_of_simplyConnected Y y₀ h0 h1
  let _ := kanComplex_ratCompletion Y y₀
  obtain ⟨t0, t1, t2⟩ := ratCompletion_simplyConnected_rational Y y₀ hY
  exact isWeakEquivalence_of_isRatHomologyEquiv (ratCompletionUnit Y) y₀ h0 t0 (h1 y₀) (t1 _) hk
    (fun k => t2 k _) hH

/-- Under `RatUnitHomologyIso`, the unit of every simply connected rational Kan complex is a
weak equivalence. -/
theorem isWeakEquivalence_ratCompletionUnit_of_ratUnitHomologyIso (h : RatUnitHomologyIso.{u})
    (Y : SSet.{u}) [KanComplex Y] (y₀ : Y _⦋0⦌) (h0 : Subsingleton Y.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π Y 1 y)) (hk : ∀ k, UniquelyDivisible (KanCx.π Y (k + 2) y₀)) :
    SSetW.IsWeakEquivalence (ratCompletionUnit Y) :=
  isWeakEquivalence_ratCompletionUnit_of_isRatHomologyEquiv Y y₀ h0 h1 hk (h Y y₀ h0 h1 hk)

/-! ### `Sing X_ℚ` -/

/-- `π_{n+1}(Sing T, y) ≃* π_{n+1}(T, ε |y|)` through the realization and the counit. -/
def singPiMulEquiv (T : TopCat.{u}) (y : (TopCat.toSSet.obj T) _⦋0⦌) (n : ℕ) :
    KanCx.π (TopCat.toSSet.obj T) (n + 1) y ≃*
      HomotopyGroup (Fin (n + 1)) T ((sSetTopAdj.counit.app T).hom (realPt _ y)) :=
  (realPiMulEquiv _ y n).trans (MulEquiv.ofBijective
    (HomotopyGroup.mapHom (N := Fin (n + 1)) (sSetTopAdj.counit.app T).hom rfl) (by
      have := (KanQuillen.isWeakHomotopyEquivalence_counit T).2 n (realPt _ y)
      rw [homotopyGroupMap_eq_map] at this
      exact this))

/-- `Sing T` of a simply connected space with uniquely divisible higher homotopy groups at a
point satisfies the hypotheses of `RatUnitHomologyIso`. -/
theorem sing_hypotheses (T : TopCat.{u}) [SimplyConnectedSpace T] (t₀ : T)
    (ht : IsSLocalHigh LocalizationCalculus.Spositive t₀) :
    Subsingleton (TopCat.toSSet.obj T).π₀ ∧
      (∀ y, Subsingleton (KanCx.π (TopCat.toSSet.obj T) 1 y)) ∧
      ∀ k, UniquelyDivisible (KanCx.π (TopCat.toSSet.obj T) (k + 2)
        (TopCat.toSSetObj₀Equiv.symm t₀)) := by
  refine ⟨?_, fun y => ?_, fun k => ?_⟩
  · have : Subsingleton (ZerothHomotopy T) :=
      (pathConnectedSpace_iff_zerothHomotopy.1 inferInstance).2
    exact (singularPiZeroEquiv T).injective.subsingleton
  · have : Subsingleton (HomotopyGroup (Fin 1) T ((sSetTopAdj.counit.app T).hom (realPt _ y))) :=
      SphereDegreeGen.subsingleton_pi1_of_simplyConnected _
    exact (singPiMulEquiv T y 0).injective.subsingleton
  · let y₀ := TopCat.toSSetObj₀Equiv.symm t₀
    have hb : UniquelyDivisible (HomotopyGroup (Fin (k + 2)) T t₀) :=
      uniquelyDivisible_of_pos fun s hs => ht s hs k
    have δ : Path (X := T) ((sSetTopAdj.counit.app T).hom (realPt _ y₀)) t₀ :=
      (PathConnectedSpace.joined (X := T) _ t₀).somePath
    exact (hb.of_mulEquiv (Serre.basepointChangeMulEquiv δ (k + 2))).of_mulEquiv
      (singPiMulEquiv T y₀ (k + 1))

end R2

end StableAdams.ArithmeticFractureSquare.BKCompleteness
