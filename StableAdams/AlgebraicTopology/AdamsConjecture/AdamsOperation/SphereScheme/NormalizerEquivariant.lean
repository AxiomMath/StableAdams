module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.PowerMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.WreathEquivariant
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.TorusEquivariant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Adams map on the normalizer action `NActPow` of `𝕊^{∧(m+1)}`

* `powAct_coord` (generic): the wreath action `powAct` depends only on the composite coordinates `t ≫ γ_j`;
* **`psi_NActPow`**: the action `NActPow (SAct ℤ) m s : 𝕊^{∧(m+1)}_s ×_ℤ N_{m+1} ⟶ 𝕊^{∧(m+1)}_s` satisfies
  `NActPow ≫ (ψ^k)^{∧(m+1)} = ((ψ^k)^{∧(m+1)} × NPow k) ≫ NActPow`.

The proof works componentwise on `N_{m+1} = ∐_σ T_{m+1}` (`sigmaR_hom_ext`, `NActPow_pt`), using `psi_powAct`, `NιOver_NPow` and `torGL_pow`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SplitSimplicial
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section generic

universe v u

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {G : C} {pG : G ⟶ B} {e : B ⟶ G} {μ : pullback pG pG ⟶ G}
  {he : e ≫ pG = 𝟙 B} {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG}
  (A : SplitAct K e μ he hμ) {s : SimplexCategory} {T : C} {n : ℕ}

/-- **The wreath action depends only on the composite coordinates.** -/
theorem powAct_coord (σ : Equiv.Perm (Fin (n + 1))) {Γ Γ' : Tuple pG n}
    (c : T ⟶ B ⨿ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ) (t' : T ⟶ Γ'.Γ)
    (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ) (h' : c ≫ splitStr ((K.smashPow n).p s) = t' ≫ Γ'.pΓ)
    (hγ : ∀ j, t ≫ Γ.γ j = t' ≫ Γ'.γ j) :
    pullback.lift c t h ≫ A.powAct s σ Γ = pullback.lift c t' h' ≫ A.powAct s σ Γ' := by
  apply split_cases c
  · intro P q b hb
    have hbt : b = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    have hbt' : b = (q ≫ t') ≫ Γ'.pΓ := by
      have := q ≫= h'
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hb rfl, liftEqG hb rfl, A.powAct_base _ _ hbt, A.powAct_base _ _ hbt']
  · intro P q x hx
    have hxt : x ≫ (K.smashPow n).p s = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    have hxt' : x ≫ (K.smashPow n).p s = (q ≫ t') ≫ Γ'.pΓ := by
      have := q ≫= h'
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    conv_lhs => rw [← Category.assoc, comp_pullbackLift]
    conv_rhs => rw [← Category.assoc, comp_pullbackLift]
    rw [liftEqG hx rfl, liftEqG hx rfl, A.powAct_inr _ _ hxt, A.powAct_inr _ _ hxt']
    congr 1
    exact A.powActPt_congr rfl (funext fun j => by rw [Category.assoc, Category.assoc, hγ]) _

end generic

variable (k : ℕ) (hk : 0 < k) (m : ℕ) (s : SimplexCategory)

/-- The smash power of the integral Adams map in degree `s`. -/
abbrev psiP : ZB ⨿ ((sphereSplitS ZB).smashPow m).obj' s ⟶ ZB ⨿ ((sphereSplitS ZB).smashPow m).obj' s :=
  ((smashPowHom (psiHom k hk) m).app s).hom

/-- **The integral Adams map is equivariant for the normalizer action** `NActPow`, along `NPow k`. -/
theorem psi_NActPow :
    NActPow (SAct ZB) m s ≫ psiP k hk m s =
      pullback.map (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1))
        (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) (psiP k hk m s) (NPow ZB (m + 1) k).left
        (𝟙 ZB) (toZB_eq _ _) (toZB_eq _ _) ≫ NActPow (SAct ZB) m s := by
  apply sigmaR_hom_ext
  intro σ
  let c := pullback.fst (splitStr (((sphereSplitS ZB).smashPow m).p s))
    (Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ ≫ NStr ZB (m + 1))
  let t := pullback.snd (splitStr (((sphereSplitS ZB).smashPow m).p s))
    (Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ ≫ NStr ZB (m + 1))
  have hct : c ≫ splitStr (((sphereSplitS ZB).smashPow m).p s) = t ≫ torStr ZB (m + 1) := toZB_eq _ _
  have hpiece : sigmaPieceR (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) σ =
      pullback.lift c (t ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ)
        (toZB_eq _ _) := by
    apply pullback.hom_ext
    · simp only [sigmaPieceR, pullback.lift_fst, Category.comp_id, c]
    · simp only [sigmaPieceR, pullback.lift_snd, t]
  have hN : (Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ ≫
      (NPow ZB (m + 1) k).left) =
      (torPow ZB (m + 1) k).left ≫ Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ :=
    congrArg CommaMorphism.left (NιOver_NPow (B := ZB) k σ)
  -- left side
  have eL : sigmaPieceR (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) σ ≫
      NActPow (SAct ZB) m s ≫ psiP k hk m s =
      pullback.lift (c ≫ psiP k hk m s) t (toZB_eq _ _) ≫
        (SAct ZB).powAct s σ (tupTw (torTuple ZB m) (glPow_str k)) := by
    rw [hpiece, ← Category.assoc, NActPow_pt σ c t hct, Category.assoc]
    exact psi_powAct k hk σ (Γ := torTuple ZB m) c t hct
  -- right side
  have eR : sigmaPieceR (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) σ ≫
      pullback.map (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1))
        (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) (psiP k hk m s) (NPow ZB (m + 1) k).left
        (𝟙 ZB) (toZB_eq _ _) (toZB_eq _ _) ≫ NActPow (SAct ZB) m s =
      pullback.lift (c ≫ psiP k hk m s) (t ≫ (torPow ZB (m + 1) k).left) (toZB_eq _ _) ≫
        (SAct ZB).powAct s σ (torTuple ZB m) := by
    have e1 : sigmaPieceR (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) σ ≫
        pullback.map (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1))
          (splitStr (((sphereSplitS ZB).smashPow m).p s)) (NStr ZB (m + 1)) (psiP k hk m s) (NPow ZB (m + 1) k).left
          (𝟙 ZB) (toZB_eq _ _) (toZB_eq _ _) =
        pullback.lift (c ≫ psiP k hk m s) ((t ≫ (torPow ZB (m + 1) k).left) ≫
          Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens ZB (m + 1) : Scheme.{0})) σ) (toZB_eq _ _) := by
      rw [hpiece]
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hN]
    rw [← Category.assoc, e1]
    exact NActPow_pt σ _ _ (toZB_eq _ _)
  rw [eL, eR]
  exact powAct_coord (SAct ZB) σ _ _ _ _ _ (fun j => by
    change t ≫ (torGL j).left ≫ (glPow k).left = (t ≫ (torPow ZB (m + 1) k).left) ≫ (torGL j).left
    rw [Category.assoc]
    exact congrArg (t ≫ ·) (congrArg CommaMorphism.left (torGL_pow k j)))

end StableAdams.ArithmeticFractureSquare.PointNerve
