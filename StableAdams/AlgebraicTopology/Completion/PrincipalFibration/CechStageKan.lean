module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffect
public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicExactSequenceTot
import Mathlib.Algebra.Field.ULift
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.Complete
import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.MagicKernelConnectivity
import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Čech stages of a principal Kan fibration are connected Kan complexes

* `isPullback_FP`: `E ×_B V` is the pullback of `q` along `p`; hence `FPsnd p` is a Kan fibration
  when `q` is (`fibration_FPsnd`) and `E ×_B V` is a Kan complex when `V` is;
* `subsingleton_π₀_tensor`: a product of connected simplicial sets (one nonempty) is connected;
* `subsingleton_homology_zero_V_of_connected`: a connected nonempty Kan complex has vanishing
  reduced rational homology in degree `0`;
* **`cechX_kan_conn`**, **`hX_of_principal`**: for a principal Kan fibration `q` with connected fibre
  `Ω` and connected Kan total space `E`, every Čech stage `CechX m E` is a connected Kan complex, so
  `H_0(V ℚ (CechX m E)) = 0` — the hypothesis `hX` of `principal_fibre_comparison`;
* **`principal_fibre_comparison_kan`**: the principal fibre comparison over `ULift ℚ` for such `q`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra AlgebraicTopology

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

/-- **`E ×_B V` is the pullback.** -/
theorem isPullback_FP {V : SSet.{u}} (p : V ⟶ B) : IsPullback (FPfst (q := q) p) (FPsnd p) q p := by
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨?_, fun x y h => ?_, fun a b hab => ?_⟩
  · ext x
    exact x.2
  · exact Subtype.ext (Prod.ext h.1 h.2)
  · exact ⟨⟨(a, b), hab⟩, rfl, rfl⟩

instance fibration_FPsnd [Fibration q] {V : SSet.{u}} (p : V ⟶ B) : Fibration (FPsnd (q := q) p) :=
  (modelCategoryQuillen.fibration_iff _).2 (MorphismProperty.of_isPullback (isPullback_FP (q := q) p)
    ((modelCategoryQuillen.fibration_iff q).1 inferInstance))

lemma kanComplex_FP [Fibration q] {V : SSet.{u}} (p : V ⟶ B) [KanComplex V] :
    KanComplex (FP q p) := by
  have h1 : Fibration (stdSimplex.isTerminalObj₀.from V) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀.{u}).1 inferInstance
  have : Fibration (FPsnd (q := q) p ≫ stdSimplex.isTerminalObj₀.from V) := inferInstance
  exact (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀.{u}).2 this

/-- **A product of connected simplicial sets is connected.** -/
lemma subsingleton_π₀_tensor {X Y : SSet.{u}} (hX : Subsingleton X.π₀) (hY : Subsingleton Y.π₀) :
    Subsingleton (X ⊗ Y : SSet.{u}).π₀ where
  allEq a b := by
    obtain ⟨⟨x, y⟩, rfl⟩ := π₀.mk_surjective a
    obtain ⟨⟨x', y'⟩, rfl⟩ := π₀.mk_surjective b
    have h1 : (π₀.mk ((x, y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) : (X ⊗ Y : SSet.{u}).π₀) =
        π₀.mk ((x', y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) := by
      have hx := mapπ₀_mk (lift (𝟙 X) (SSet.const y)) x
      have hx' := mapπ₀_mk (lift (𝟙 X) (SSet.const y)) x'
      have hc : ∀ z : X _⦋0⦌, (lift (𝟙 X) (SSet.const y)).app _ z = (z, y) := fun z => by
        refine Prod.ext rfl ?_
        change (SSet.const y : X ⟶ Y).app _ z = y
        rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
        rfl
      rw [hc] at hx hx'
      rw [← hx, ← hx', Subsingleton.elim (π₀.mk x) (π₀.mk x')]
    have h2 : (π₀.mk ((x', y) : (X ⊗ Y : SSet.{u}) _⦋0⦌) : (X ⊗ Y : SSet.{u}).π₀) =
        π₀.mk ((x', y') : (X ⊗ Y : SSet.{u}) _⦋0⦌) := by
      have hy := mapπ₀_mk (lift (SSet.const x') (𝟙 Y)) y
      have hy' := mapπ₀_mk (lift (SSet.const x') (𝟙 Y)) y'
      have hc : ∀ z : Y _⦋0⦌, (lift (SSet.const x') (𝟙 Y)).app _ z = (x', z) := fun z => by
        refine Prod.ext ?_ rfl
        change (SSet.const x' : Y ⟶ X).app _ z = x'
        rw [SSet.const_app, SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]
        rfl
      rw [hc] at hy hy'
      rw [← hy, ← hy', Subsingleton.elim (π₀.mk y) (π₀.mk y')]
    exact h1.trans h2

lemma subsingleton_π₀_of_iso_cech {X Y : SSet.{u}} (e : X ≅ Y) (h : Subsingleton Y.π₀) :
    Subsingleton X.π₀ where
  allEq a b := by
    have hinj : Function.Injective (mapπ₀ e.hom) := fun a b hab => by
      have := congrArg (mapπ₀ e.inv) hab
      rwa [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, e.hom_inv_id, mapπ₀_id_apply,
        mapπ₀_id_apply] at this
    exact hinj (Subsingleton.elim _ _)

/-- **A connected nonempty Kan complex has `H_0(V ℚ X) = 0`.** -/
theorem subsingleton_homology_zero_V_of_connected (X : SSet.{u}) [KanComplex X] (x₀ : X _⦋0⦌)
    (h0 : Subsingleton X.π₀) : Subsingleton ((moore (V Qu.{u} X)).homology 0) := by
  let f := stdSimplex.isTerminalObj₀.from X
  have hc : IsConnectedMap 1 f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk x₀, Subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hk => absurd hk (by omega)
      surjective_π := fun k x _ => by
        have := subsingleton_π_stdSimplex_zero (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity Qu.{u} 1 f hc
  have hiso := (mooreHomology_Vmap Qu.{u} f (x₀ := x₀) rfl 0).1 (hH.isIso 0 (by omega))
  have hZ := (isZero_moore_homology_V_stdSimplex_zero.{u} 0).of_iso (asIso
    (HomologicalComplex.homologyMap ((normalizedMooreComplex (ModuleCat.{u} Qu.{u})).map
      (Vmap Qu.{u} f)) 0))
  exact subsingleton_of_isZero hZ

variable {Ω : SSet.{u}} {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

include P in
/-- **The Čech stages of a principal Kan fibration with connected fibre are connected Kan
complexes.** -/
theorem cechX_kan_conn [Fibration q] (hΩ : Subsingleton Ω.π₀) (k : ℕ) :
    ∀ (L : LiftOv q e₀), KanComplex L.W.V → Subsingleton L.W.V.π₀ →
      KanComplex (CechX k L.W).V ∧ Subsingleton (CechX k L.W).V.π₀ := by
  induction k with
  | zero => intro L hK hC; exact ⟨hK, hC⟩
  | succ k ih =>
    intro L hK hC
    have hK' : KanComplex (FP q L.W.p) := kanComplex_FP L.W.p
    have hC' : Subsingleton (FP q L.W.p).π₀ :=
      subsingleton_π₀_of_iso_cech (shearIso P L) (subsingleton_π₀_tensor hΩ hC)
    exact ih L.fp hK' hC'

include P in
/-- **The hypothesis `hX` of the principal fibre comparison**, for a principal Kan fibration with
connected fibre and connected Kan total space. -/
theorem hX_of_principal [Fibration q] [KanComplex E] (hΩ : Subsingleton Ω.π₀)
    (hE : Subsingleton E.π₀) (m : ℕ) :
    Subsingleton ((moore (V Qu.{u} (CechX m (Eov q e₀)).V)).homology 0) := by
  obtain ⟨hK, hC⟩ := cechX_kan_conn P hΩ m (LiftOv.self q e₀) (inferInstance : KanComplex E) hE
  exact @subsingleton_homology_zero_V_of_connected _ hK (CechX m (Eov q e₀)).v₀ hC

include P in
/-- **The principal fibre comparison over `ℚ`** for a principal Kan fibration `q`, surjective in
every degree, with connected fibre and connected Kan total space. -/
theorem principal_fibre_comparison_kan [Fibration q] [KanComplex E]
    (hq : ∀ p, Function.Surjective (q.app p)) (hΩ : Subsingleton Ω.π₀) (hE : Subsingleton E.π₀) :
    I.rlp (Tot.map (g1Cech (R := Qu.{u}) P (LiftOv.self q e₀)).φ) ∧
      I.rlp (Tot.map (magicHom0 Qu.{u} q e₀).φ) :=
  principal_fibre_comparison (F := Qu.{u}) (fun c => ⟨c.down, rfl⟩) q e₀ hq
    (hX_of_principal P hΩ hE) P

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
