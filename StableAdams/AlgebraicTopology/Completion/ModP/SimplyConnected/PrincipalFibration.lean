module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.FiberInclusion
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicKernelConnectivity
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechStageKan
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffectHomology
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPieceExact
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.TotConnectivity
public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.StableRange
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
public import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The principal fibration lemma over a prime field `ℤ ↠ R`

The principal fibration lemma `Principal.isWeakEquivalence_tot_fibIncl` is stated
over `ℚ`; its only characteristic-zero input is the growth of the normalized pieces of the Čech
cross effects of a connected space, used at `c = 0`, where the slope-one growth of
`ModP.normalizedGrowth_slope` gives the same bound over any prime field `ℤ ↠ R` (`R = 𝔽_p`).

* `normS_cfCech_vanish_int`, `normS_U'f_vanish_int`, `subsingleton_π₀_tot_U'f_int`;
* `principal_fibre_comparison_int`: `Tot U_1 ⟶ Tot C^• Ω` and `Tot U_1 ⟶ Tot U'_0` are trivial
  fibrations;
* `subsingleton_homology_zero_V_of_connected_gen`, `hX_of_principal_gen` (any commutative ring);
* **`isWeakEquivalence_tot_fibIncl_int`**: for a principal Kan fibration `q` (surjective in every
  degree, connected fibre `Ω`, connected Kan total space), `Tot C^•(fibInclAct) : Tot C^•Ω ⟶ Tot U'_0`
  is a weak equivalence, over `R`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
 StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal StableAdams.ArithmeticFractureSquare.BKRational SSet
  SSet.modelCategoryQuillen

section Conn

variable {F : Type u} [Field F] (hZ : ∀ c : F, ∃ n : ℤ, (n : F) = c)
  {E B : SSet.{u}} (q : E ⟶ B) (e₀ : E _⦋0⦌)

include hZ in
/-- **The normalized pieces of the Čech cross effects are `(s+1)`-acyclic**, for a connected
`CechX k W` (prime field `ℤ ↠ F`). -/
theorem normS_cfCech_vanish_int (k : ℕ) (L : LiftOv q e₀)
    (hX : Subsingleton ((moore (V F (CechX k L.W).V)).homology 0)) (s j : ℕ) (hj : j ≤ s + 1) :
    Subsingleton ((moore (normS (PtLin.sub (CFCech F k L.W)).L s)).homology j) :=
  subsingleton_homology_normS_sub _ s (cfRetract k L (s + 1)) (cfRetract_spec k L (s + 1)) j
    (normalizedGrowth_slope hZ (CechX k L.W).V (CechX k L.W).v₀ 0
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hX) s j (by omega))

variable (hq : ∀ p, Function.Surjective (q.app p))
  (hX : ∀ m, Subsingleton ((moore (V F (CechX m (Eov q e₀)).V)).homology 0))

include hZ hq hX in
/-- **The normalized pieces of the magic kernels are `(s+1)`-acyclic.** -/
theorem normS_U'f_vanish_int (j : ℕ) : ∀ (k s : ℕ), j ≤ s + 1 →
    Subsingleton ((moore (normS (PtLin.sub (U'f F q e₀ k)).L s)).homology j) := by
  induction j with
  | zero =>
    intro k s _
    exact subsingleton_homology_normS_zero (g := magicF F q e₀ k) (magicF_surjective q e₀ hq k) s
      (normS_cfCech_vanish_int hZ q e₀ (k + 1) (LiftOv.self q e₀) (hX (k + 1)) s 0 (by omega))
  | succ j ih =>
    intro k s hj
    exact subsingleton_homology_normS_succ (magicInclF F q e₀ k) (magicF F q e₀ k)
      (magicInclF_injective q e₀ k) (magicF_comp q e₀ k) (magicF_exact q e₀ k)
      (magicF_surjective q e₀ hq k) s j
      (normS_cfCech_vanish_int hZ q e₀ (k + 1) (LiftOv.self q e₀) (hX (k + 1)) s (j + 1) hj)
      (ih (k + 1) s (by omega))

include hZ hq hX in
/-- **Every `Tot U'_k` has one component.** -/
theorem subsingleton_π₀_tot_U'f_int (k : ℕ) :
    Subsingleton (Tot.obj (PtLin.sub (U'f F q e₀ k)).Z).π₀ :=
  subsingleton_π₀_tot (PtLin.sub (U'f F q e₀ k)).L (M0_U'f_vanish q e₀ hq hX k)
    fun s j hj => normS_U'f_vanish_int hZ q e₀ hq hX j k s hj

variable {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

include hZ hq hX P in
/-- **The principal fibre comparison** over a prime field `ℤ ↠ F`. -/
theorem principal_fibre_comparison_int :
    I.rlp (Tot.map (g1Cech (R := F) P (LiftOv.self q e₀)).φ) ∧
      I.rlp (Tot.map (magicHom0 F q e₀).φ) := by
  refine ⟨rlp_I_tot_g1Cech P _, ?_⟩
  have hU : ∀ k, Contr (Tot.obj (PtLin.sub (CFCech F (k + 2) (Eov q e₀))).Z) := fun k =>
    contr_tot_cfCech P (k + 2) (by omega) (LiftOv.self q e₀)
  have hcontr := contr_tot_U'succ hq (fun k => subsingleton_π₀_tot_U'f_int hZ q e₀ hq hX (k + 1))
    hU 0
  exact rlp_I_tot_magicHom0 hq hcontr (subsingleton_π₀_tot_U'f_int hZ q e₀ hq hX 0)

end Conn

/-! ### Connected Čech stages, any coefficients -/

section Gen

variable (R : Type u) [CommRing R]

/-- `V` of a point vanishes, any coefficients. -/
lemma subsingleton_Vsub_gen (S : Type u) [Subsingleton S] : Subsingleton (Vsub R S) := by
  have key : ∀ c : Vsub R S, (c : S →₀ R) = 0 := by
    intro c
    ext t
    have hc : Affine.aug R (c : S →₀ R) = 0 := (mem_Vsub R _).1 c.2
    have hs : (c : S →₀ R) = Finsupp.single t ((c : S →₀ R) t) := by
      ext t'
      rw [Subsingleton.elim t' t, Finsupp.single_eq_same]
    rw [hs, Affine.aug, Finsupp.sum_single_index rfl] at hc
    exact hc
  exact ⟨fun a b => Subtype.ext ((key a).trans (key b).symm)⟩

lemma isZero_moore_homology_V_stdSimplex_zero_gen (k : ℕ) :
    IsZero ((moore (V R (Δ[0] : SSet.{u}))).homology k) := by
  have h0 : Subsingleton ((Δ[0] : SSet.{u}).obj (op ⦋k⦌)) := by
    refine ⟨fun a b => stdSimplex.objEquiv.injective ?_⟩
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  have : Subsingleton ((V R (Δ[0] : SSet.{u})).obj (op ⦋k⦌)) :=
    subsingleton_Vsub_gen R ((Δ[0] : SSet.{u}).obj (op ⦋k⦌))
  have : Subsingleton ((moore (V R (Δ[0] : SSet.{u}))).X k) :=
    (mooreIncl_injective _ k).subsingleton
  exact ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((moore (V R (Δ[0] : SSet.{u}))).X k))

/-- **A connected nonempty Kan complex has `H_0(V R X) = 0`**, any coefficients. -/
theorem subsingleton_homology_zero_V_of_connected_gen (X : SSet.{u}) [KanComplex X]
    (x₀ : X _⦋0⦌) (h0 : Subsingleton X.π₀) : Subsingleton ((moore (V R X)).homology 0) := by
  let f := stdSimplex.isTerminalObj₀.from X
  have hc : IsConnectedMap 1 f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk x₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hk => absurd hk (by omega)
      surjective_π := fun k x _ => by
        have := subsingleton_π_stdSimplex_zero (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity R 1 f hc
  have hiso := (mooreHomology_Vmap R f (x₀ := x₀) rfl 0).1 (hH.isIso 0 (by omega))
  have hZ := (isZero_moore_homology_V_stdSimplex_zero_gen R 0).of_iso (asIso
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} R)).map
      (Vmap R f)) 0))
  exact subsingleton_of_isZero hZ

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌} {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)

include P in
/-- **The connectivity hypothesis of the principal fibre comparison**, any coefficients. -/
theorem hX_of_principal_gen [Fibration q] [KanComplex E] (hΩ : Subsingleton Ω.π₀)
    (hE : Subsingleton E.π₀) (m : ℕ) :
    Subsingleton ((moore (V R (CechX m (Eov q e₀)).V)).homology 0) := by
  obtain ⟨hK, hC⟩ := cechX_kan_conn P hΩ m (LiftOv.self q e₀) (inferInstance : KanComplex E) hE
  exact @subsingleton_homology_zero_V_of_connected_gen R _ _ hK (CechX m (Eov q e₀)).v₀ hC

end Gen

/-! ### The principal fibration lemma -/

section PFL

variable {F : Type u} [Field F] (hZ : ∀ c : F, ∃ n : ℤ, (n : F) = c)
  {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌} {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌}
  (P : PrincipalAct q e₀ Ω ω₀)

include hZ P in
/-- **The principal fibration lemma over a prime field `ℤ ↠ F`, fibre-inclusion form.** For a
principal Kan fibration `q` (surjective in every degree, connected fibre `Ω`, connected Kan total
space `E`), `Tot C^•(fibInclAct) : Tot C^•Ω ⟶ Tot U'_0` (the fibre over zero of `Tot C^•(q)`) is a
weak equivalence. -/
theorem isWeakEquivalence_tot_fibIncl_int [Fibration q] [KanComplex E]
    (hq : ∀ p, Function.Surjective (q.app p)) (hΩ : Subsingleton Ω.π₀) (hE : Subsingleton E.π₀) :
    SSetW.IsWeakEquivalence (Tot.map (fibInclRes (R := F) P).φ) := by
  obtain ⟨hg1, hm⟩ := principal_fibre_comparison_int hZ q e₀ hq
    (hX_of_principal_gen F P hΩ hE) P
  have w1 := isWeakEquivalence_of_rlp_I _ hg1
  have : IsIso (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ := isIso_subInc_top _
  have wI : SSetW.IsWeakEquivalence
      (Tot.map (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ) :=
    SSetW.isWeakEquivalence_of_isIso _
  have hc : Tot.map (fibInclCechRes (R := F) P).φ ≫
      Tot.map (g1Cech (R := F) P (LiftOv.self q e₀)).φ =
        Tot.map (subIncLin (PtLin.topSubFam (resPt (R := F) Ω ω₀))).φ :=
    (Tot.map_comp _ _).symm.trans (congrArg Tot.map (g1_fibInclCech P))
  have w2 : SSetW.IsWeakEquivalence (Tot.map (fibInclCechRes (R := F) P).φ) :=
    SSetW.IsWeakEquivalence.of_comp_left w1 (hc.symm ▸ wI)
  have wm := isWeakEquivalence_of_rlp_I _ hm
  have hc2 : Tot.map (fibInclCechRes (R := F) P).φ ≫ Tot.map (magicHom0 F q e₀).φ =
      Tot.map (fibInclRes (R := F) P).φ :=
    (Tot.map_comp _ _).symm.trans (congrArg Tot.map (magic_fibInclCech P))
  exact hc2 ▸ w2.comp wm

end PFL

end StableAdams.ArithmeticFractureSquare.ModP
