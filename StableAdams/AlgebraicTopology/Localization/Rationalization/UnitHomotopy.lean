module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

open scoped Topology.Homotopy

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

theorem bijective_tens_of_localizationExtension (S : Submonoid ℤ)
    {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (ψ : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S ⊗[ℤ] Additive G ≃+ Additive H)
    (hψ : ∀ a, ψ (1 ⊗ₜ a) = Additive.ofMul (φ (Additive.toMul a))) :
    Function.Bijective (tens S φ) := by
  have hB : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal S (Additive H) := by
    intro s hs
    have h : Function.Bijective (fun a : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S ⊗[ℤ] Additive G ↦ s • a) := by
      exact StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.isLocal_of_module S s hs
    have e : (fun b : Additive H ↦ s • b) =
        ψ ∘ (fun a ↦ s • a) ∘ ψ.symm := by
      funext b
      simp
    rw [e]
    exact ψ.bijective.comp (h.comp ψ.symm.bijective)
  let _ := StableAdams.ArithmeticFractureSquare.LocalizationCalculus.localModule hB
  let f := (MonoidHom.toAdditive φ).toIntLinearMap
  let g := (StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.mu S (B := Additive H)).comp (tens S φ)
  let ψR : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S ⊗[ℤ] Additive G →ₗ[StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R S] Additive H :=
    { toFun := ψ
      map_add' := ψ.map_add
      map_smul' := StableAdams.ArithmeticFractureSquare.LocalizationCalculus.map_smul_of_addMonoidHom S ψ.toAddMonoidHom }
  have heR := StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.ext_unique S f ψR hψ
  have he : g = ψ.toIntLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro z
    have hz := DFunLike.congr_fun heR z
    change g z = ψR z
    rw [hz]
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp [g]
    | tmul r a => rfl
    | add z w hz hw => simp only [map_add, hz, hw]
  have hb : Function.Bijective g := by
    rw [he]
    exact ψ.bijective
  exact (Function.Bijective.of_comp_iff'
    (StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy.bijective_mu S) _).1 hb

theorem bijective_tens_rationalUnit (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (k : ℕ) :
    Function.Bijective (tens SQ (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (aU K) (rfl : aU K (realPt K x) = aU K (realPt K x)))) := by
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨ψ, hψ⟩ := realTensor (R := ℚ) (ratCompletionUnit K) x k (ratPi K x h0 h1 k)
  let A := Additive (HomotopyGroup (Fin (k + 2)) (SSet.toTop.obj K) (realPt K x))
  let Θ : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.R SQ ⊗[ℤ] A ≃ₗ[ℤ] A ⊗[ℤ] ℚ :=
    (TensorProduct.comm ℤ _ _).trans
      (LinearEquiv.lTensor A eQ.toAddEquiv.toIntLinearEquiv)
  refine bijective_tens_of_localizationExtension SQ _ (Θ.toAddEquiv.trans ψ) ?_
  intro a
  change ψ (Θ (1 ⊗ₜ a)) = _
  have he : Θ (1 ⊗ₜ a) = a ⊗ₜ (1 : ℚ) := by
    change (LinearEquiv.lTensor A eQ.toAddEquiv.toIntLinearEquiv)
      ((TensorProduct.comm ℤ _ _) (1 ⊗ₜ a)) = _
    rw [TensorProduct.comm_tmul, LinearEquiv.lTensor_tmul]
    congr 1
    exact map_one eQ
  rw [he]
  exact hψ a

theorem isLocalMul_rationalCompletion (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) (k : ℕ) :
    IsLocalMul SQ (HomotopyGroup (Fin (k + 2)) (SSet.toTop.obj (ratCompletionFunctor.obj K))
      (aU K (realPt K x))) := by
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨-, -, hq⟩ := ratCompletion_simplyConnected_rational K x
    (reducedHomology_vanish_of_simplyConnected K x h0 h1)
  have h := (hq k ((ratCompletionUnit K).app _ x)).of_mulEquiv
    (realPiMulEquiv (ratCompletion K) ((ratCompletionUnit K).app _ x) (k + 1)).symm
  have he := realMap_base (ratCompletionUnit K) (x := x) rfl
  change (aU K) (realPt K x) = _ at he
  rw [he]
  exact fun s hs ↦ h s (ne_of_gt (show (0 : ℤ) < s from hs))

end StableAdams.RankOneFiberDegree
