module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupAction
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.Coproduct
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Additivity of the graded true-group action in the module class

* `piSeq_map_zero`, `isZero_trueGroups_zero`, **`trueGroups_map_zero`**: the true groups kill zero maps of
  symmetric spectra (the zero spectrum is `J`-fibrant, so its true groups are its sequential groups, which vanish);
* `whiskerLeft_zero'`, **`zeroHom`**: the zero map of `K`-modules (`K ◁ 0 = 0` since `K ⊗ 0` is initial);
* **`cofan_sep`**: in a coproduct cofan of a constant family of abelian groups, elements are separated by any
  retractions `g i` with `f j ≫ g i = if j = i then 𝟙 else 0`;
* **`act_add_right`**: `act q a (b + b') = act q a b + act q a b'`, from naturality of the action along the actual
  module maps out of `W = ∐_ℕ M` (injections, retractions with zero components, fold) and the true-group
  direct sum of `U W` (`trueGroupsForgetSigmaIsColimit`); `act_zero_right`: `act q a 0 = 0`.
-/

open CategoryTheory Limits Opposite MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj
open scoped StableAdams.IntervalObjectMappingCone ZeroObject

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ModStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
open StableAdams.SectionedFibrationClassification.CWedge

attribute [local instance] stableModelStructure modModel

theorem piSeq_map_zero (q : ℤ) {A B : SymmetricSpectrum} : (piSeq q).map (0 : A ⟶ B) = 0 :=
  stableHomotopyGroupMap_forget_zero q

theorem isZero_trueGroups_zero (q : ℤ) : IsZero ((trueGroups q).obj (0 : SymmetricSpectrum)) := by
  have hZ : IsZero (0 : SymmetricSpectrum) := isZero_zero _
  have hJ : J.rlp (terminal.from (0 : SymmetricSpectrum)) := by
    have : IsIso (terminal.from (0 : SymmetricSpectrum)) :=
      isIso_of_isTerminal hZ.isTerminal terminalIsTerminal _
    exact MorphismProperty.rlp_of_isIso _ _
  obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega _).1 hJ
  have hi := isIso_piSeq_omegaRepη hK hΩ q
  have hP : IsZero ((piSeq q).obj (0 : SymmetricSpectrum)) := by
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, hZ.eq_zero_of_src (𝟙 _), piSeq_map_zero]
  exact hP.of_iso (asIso ((piSeq q).map (omegaRepη.app (0 : SymmetricSpectrum)))).symm

/-- **The true groups kill zero maps.** -/
theorem trueGroups_map_zero (q : ℤ) {A B : SymmetricSpectrum} : (trueGroups q).map (0 : A ⟶ B) = 0 := by
  rw [show (0 : A ⟶ B) = (0 : A ⟶ 0) ≫ (0 : (0 : SymmetricSpectrum) ⟶ B) from (comp_zero).symm,
    Functor.map_comp, (isZero_trueGroups_zero q).eq_zero_of_tgt ((trueGroups q).map (0 : A ⟶ 0)), zero_comp]

theorem whiskerLeft_zero' (K : SymmetricSpectrum) {X Y : SymmetricSpectrum} : K ◁ (0 : X ⟶ Y) = 0 := by
  have : PreservesColimitsOfShape (Discrete PEmpty.{1}) (tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits.preservesColimitsOfShape
  have hI : IsZero (K ⊗ (0 : SymmetricSpectrum)) :=
    (IsInitial.isInitialObj (tensorLeft K) _ (isZero_zero SymmetricSpectrum).isInitial).isZero
  rw [show (0 : X ⟶ Y) = (0 : X ⟶ 0) ≫ (0 : (0 : SymmetricSpectrum) ⟶ Y) from (comp_zero).symm,
    MonoidalCategory.whiskerLeft_comp, hI.eq_zero_of_tgt (K ◁ (0 : X ⟶ 0)), zero_comp]

variable {K : SymmetricSpectrum} [MonObj K]

/-- The zero map of `K`-modules. -/
def zeroHom (M N : ModK K) : M ⟶ N :=
  ModLim.homMk K 0 (by rw [comp_zero, whiskerLeft_zero', zero_comp])

theorem forget_zeroHom (M N : ModK K) : (fgK K).map (zeroHom M N) = 0 := rfl

theorem trueGroups_zeroHom (q : ℤ) (M N : ModK K) (x : Pi q M) :
    (trueGroups q).map ((fgK K).map (zeroHom M N)) x = 0 := by
  rw [forget_zeroHom, trueGroups_map_zero]
  rfl

/-- **Separation in a coproduct of abelian groups by retractions.** -/
theorem cofan_sep {I : Type} [DecidableEq I] {A P : AddCommGrpCat.{0}} {f : I → (A ⟶ P)}
    (h : IsColimit (Cofan.mk P f)) (g : I → (P ⟶ A))
    (hg : ∀ i j, f j ≫ g i = if j = i then 𝟙 A else 0) {x y : P} (hxy : ∀ i, g i x = g i y) : x = y := by
  let D := AddCommGrpCat.of (DirectSum I fun _ => (A : Type))
  let o : I → (A ⟶ D) := fun i => AddCommGrpCat.ofHom (DirectSum.of (fun _ => (A : Type)) i)
  have hD : IsColimit (Cofan.mk D o) := by
    refine isColimitCofanOfBijective _ _ _ ?_
    have e : (DirectSum.toAddMonoid fun i => (o i).hom) = AddMonoidHom.id _ :=
      DirectSum.addHom_ext fun i a => by simp [o]
    rw [e]
    exact Function.bijective_id
  let m : D ⟶ P := AddCommGrpCat.ofHom (DirectSum.toAddMonoid fun i => (f i).hom)
  have hm : ∀ i, o i ≫ m = f i := fun i => by
    ext a
    change (DirectSum.toAddMonoid fun i => (f i).hom) (DirectSum.of (fun _ => (A : Type)) i a) = (f i).hom a
    exact DirectSum.toAddMonoid_of _ _ _
  have : IsIso m := isIso_of_cofans hD h m hm
  have hsurj := ((ConcreteCategory.isIso_iff_bijective m).1 this).2
  obtain ⟨d, rfl⟩ := hsurj x
  obtain ⟨d', rfl⟩ := hsurj y
  have key : ∀ i (d : DirectSum I fun _ => (A : Type)), g i (m d) = d i := by
    intro i d
    induction d using DirectSum.induction_on with
    | zero => simp
    | of j a =>
      have e1 : m (DirectSum.of (fun _ => (A : Type)) j a) = f j a := DirectSum.toAddMonoid_of _ _ _
      have e2 : g i (f j a) = (f j ≫ g i) a := rfl
      rw [e1, e2, hg i j]
      by_cases hji : j = i
      · subst hji
        simp
      · simp only [hji, ↓reduceIte]
        rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hji)]
        rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, DirectSum.add_apply]
  congr 1
  exact DirectSum.ext fun i => by
    rw [← key, ← key]
    exact hxy i

/-- The action at the zero class vanishes. -/
theorem act_zero_right (q : ℤ) {M : ModK K} (a : Pi q (Mod.regular K)) : act q a (0 : Pi 0 M) = 0 := by
  have h := act_natural_map q (zeroHom M M) a 0
  rw [trueGroups_zeroHom, trueGroups_zeroHom] at h
  exact h

section Wedge

variable (M : ModK K)

/-- The countable wedge of copies of `M`. -/
abbrev wedgeW : ModK K := ∐ fun _ : ℕ => M

/-- The injections. -/
abbrev wι (n : ℕ) : M ⟶ wedgeW M := Sigma.ι (fun _ : ℕ => M) n

/-- The retractions. -/
def wr (n : ℕ) : wedgeW M ⟶ M := Sigma.desc fun m => if m = n then 𝟙 M else zeroHom M M

/-- The fold map. -/
def wfold : wedgeW M ⟶ M := Sigma.desc fun _ => 𝟙 M

theorem wι_wr (m n : ℕ) : wι M m ≫ wr M n = if m = n then 𝟙 M else zeroHom M M := by
  unfold wr; exact Sigma.ι_desc _ _

theorem wι_wfold (m : ℕ) : wι M m ≫ wfold M = 𝟙 M := by
  unfold wfold; exact Sigma.ι_desc _ _

theorem trueGroups_wι_wr (s : ℤ) (m n : ℕ) :
    (trueGroups s).map ((fgK K).map (wι M m)) ≫ (trueGroups s).map ((fgK K).map (wr M n)) =
      if m = n then 𝟙 _ else 0 := by
  rw [← Functor.map_comp, ← Functor.map_comp, wι_wr]
  split_ifs
  · rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  · rw [forget_zeroHom, trueGroups_map_zero]

theorem eval_wι_wr (s : ℤ) (m n : ℕ) (y : Pi s M) :
    (trueGroups s).map ((fgK K).map (wr M n)) ((trueGroups s).map ((fgK K).map (wι M m)) y) =
      if m = n then y else 0 := by
  have := congrArg (fun φ : (trueGroups s).obj ((fgK K).obj M) ⟶ (trueGroups s).obj ((fgK K).obj M) => φ y)
    (trueGroups_wι_wr M s m n)
  refine this.trans ?_
  split_ifs <;> rfl

theorem eval_wι_wfold (s : ℤ) (m : ℕ) (y : Pi s M) :
    (trueGroups s).map ((fgK K).map (wfold M)) ((trueGroups s).map ((fgK K).map (wι M m)) y) = y := by
  have := congrArg (fun φ : (trueGroups s).obj ((fgK K).obj M) ⟶ (trueGroups s).obj ((fgK K).obj M) => φ y)
    (show (trueGroups s).map ((fgK K).map (wι M m)) ≫ (trueGroups s).map ((fgK K).map (wfold M)) = 𝟙 _ by
      rw [← Functor.map_comp, ← Functor.map_comp, wι_wfold, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id])
  exact this

end Wedge

/-- **Additivity of the action in the module class.** -/
theorem act_add_right (q : ℤ) {M : ModK K} (a : Pi q (Mod.regular K)) (b b' : Pi 0 M) :
    act q a (b + b') = act q a b + act q a b' := by
  let T : (s : ℤ) → {X Y : ModK K} → (X ⟶ Y) → Pi s X →+ Pi s Y := fun s _ _ f =>
    ((trueGroups s).map ((fgK K).map f)).hom
  let c : Pi 0 (wedgeW M) := T 0 (wι M 0) b + T 0 (wι M 1) b'
  let z : Pi q (wedgeW M) := T q (wι M 0) (act q a b) + T q (wι M 1) (act q a b')
  have hxz : act q a c = z := by
    refine cofan_sep (trueGroupsForgetSigmaIsColimit K (fun _ : ℕ => M) q)
      (fun n => (trueGroups q).map ((fgK K).map (wr M n))) (fun i j => trueGroups_wι_wr M q j i) fun n => ?_
    have e1 : (trueGroups q).map ((fgK K).map (wr M n)) (act q a c) = act q a (T 0 (wr M n) c) :=
      (act_natural_map q (wr M n) a c).symm
    have e2 : T 0 (wr M n) c = (if 0 = n then b else 0) + (if 1 = n then b' else 0) := by
      change T 0 (wr M n) (T 0 (wι M 0) b + T 0 (wι M 1) b') = _
      rw [map_add]
      exact congrArg₂ (· + ·) (eval_wι_wr M 0 0 n b) (eval_wι_wr M 0 1 n b')
    have e3 : (trueGroups q).map ((fgK K).map (wr M n)) z =
        (if 0 = n then act q a b else 0) + (if 1 = n then act q a b' else 0) := by
      change T q (wr M n) (T q (wι M 0) (act q a b) + T q (wι M 1) (act q a b')) = _
      rw [map_add]
      exact congrArg₂ (· + ·) (eval_wι_wr M q 0 n _) (eval_wι_wr M q 1 n _)
    rw [e1, e2, e3]
    rcases n with _ | _ | n
    · simp
    · simp
    · simp [act_zero_right]
  have hc : T 0 (wfold M) c = b + b' := by
    change T 0 (wfold M) (T 0 (wι M 0) b + T 0 (wι M 1) b') = _
    rw [map_add]
    exact congrArg₂ (· + ·) (eval_wι_wfold M 0 0 b) (eval_wι_wfold M 0 1 b')
  have hz : T q (wfold M) z = act q a b + act q a b' := by
    change T q (wfold M) (T q (wι M 0) (act q a b) + T q (wι M 1) (act q a b')) = _
    rw [map_add]
    exact congrArg₂ (· + ·) (eval_wι_wfold M q 0 _) (eval_wι_wfold M q 1 _)
  rw [← hc, ← hz, ← hxz]
  exact act_natural_map q (wfold M) a c

end StableAdams.ConnectiveComplexKTheory.ModStab
