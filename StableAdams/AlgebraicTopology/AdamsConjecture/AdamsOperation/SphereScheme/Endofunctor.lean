module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.PowerMapHom
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.NormalizerEquivariant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Adams operation `ψ^k` as an endofunctor of the graded permutative `(S, N)` system

The `(S, N)` system `sphereSN ℤ` (smash powers of `𝕊` with the wreath actions of the normalizers `N_n`) carries
the integral Adams operation: on objects the smash powers of `psiHom k`, on groups `NPow k`.

* `torConcat_pow`, `torOne_pow`, `permPtN_NPow`, **`tGN_NPow`**: the normalizer power commutes with the block
  maps `tGN` and fixes the block-swap points `permPtN`;
* `act_psi`: the object maps are equivariant along `NPow k` for `actPos` (`psi_NActPow`);
* **`psiSNPos`**: the positive-rank map of `posData (sphereSplitS ℤ) (SAct ℤ)`, and
* **`psiSNHom`**: the endofunctor `ψ^k` of `(sphereSN ℤ).toGradedPermCat` (`PosHom.toHom`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SplitSimplicial StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section tor

variable {B : Scheme.{0}} {T : Over B}

lemma torEquiv_concat {i j : ℕ} (t : T ⟶ TorOver B i) (u : T ⟶ TorOver B j) :
    torEquiv T (lift t u ≫ torConcat) = Fin.append (torEquiv T t) (torEquiv T u) := by
  rw [torConcat, torEquiv_comp_symm]
  funext r
  refine Fin.addCases (fun a => ?_) (fun a => ?_) r
  · rw [Fin.append_left, Fin.append_left]
    have := congrFun (torEquiv_comp (lift t u) (fst (TorOver B i) (TorOver B j))) a
    rw [lift_fst] at this
    exact this.symm
  · rw [Fin.append_right, Fin.append_right]
    have := congrFun (torEquiv_comp (lift t u) (snd (TorOver B i) (TorOver B j))) a
    rw [lift_snd] at this
    exact this.symm

/-- Torus concatenation commutes with the torus powers. -/
lemma torConcat_pow {i j : ℕ} (k : ℕ) (t : T ⟶ TorOver B i) (u : T ⟶ TorOver B j) :
    (lift t u ≫ torConcat) ≫ torPow B (i + j) k = lift (t ≫ torPow B i k) (u ≫ torPow B j k) ≫ torConcat := by
  apply (torEquiv T).injective
  rw [torPow_pt, Equiv.apply_symm_apply, torEquiv_concat, torEquiv_concat, torPow_pt, torPow_pt,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  funext r
  refine Fin.addCases (fun a => ?_) (fun a => ?_) r
  · rw [Fin.append_left, Fin.append_left]
  · rw [Fin.append_right, Fin.append_right]

lemma torOne_pow {n : ℕ} (k : ℕ) : (torOne : 𝟙_ (Over B) ⟶ TorOver B n) ≫ torPow B n k = torOne := by
  rw [torPow_pt]
  conv_rhs => rw [torOne]
  congr 1
  funext j
  rw [torOne, Equiv.apply_symm_apply, one_pow]

/-- The normalizer power fixes the permutation points. -/
lemma permPtN_NPow {n : ℕ} (k : ℕ) (π : Equiv.Perm (Fin n)) : NModel.permPtN B π ≫ NPow B n k = NModel.permPtN B π := by
  rw [NModel.permPtN, Category.assoc, NιOver_NPow, ← Category.assoc, torOne_pow]

lemma tGN_comp_gen {i j : ℕ} (σ : Equiv.Perm (Fin i)) (τ : Equiv.Perm (Fin j)) (t : T ⟶ TorOver B i)
    (u : T ⟶ TorOver B j) :
    lift (t ≫ NιOver σ) (u ≫ NιOver τ) ≫ NModel.tGN B i j =
      (lift t u ≫ torConcat) ≫ NιOver (Equiv.Perm.blockSum₂ σ τ) := by
  change lift (t ≫ NιOver σ) (u ≫ NιOver τ) ≫ NBlock =
    (lift t u ≫ torConcat) ≫ NιOver (Equiv.Perm.blockSum₂ σ τ)
  rw [← lift_map, Category.assoc, Category.assoc, tensor_NBlock]

/-- **The normalizer power commutes with the block maps.** -/
theorem tGN_NPow {i j : ℕ} (k : ℕ) (g : T ⟶ NOver B i) (h : T ⟶ NOver B j) :
    (lift g h ≫ NModel.tGN B i j) ≫ NPow B (i + j) k = lift (g ≫ NPow B i k) (h ≫ NPow B j k) ≫ NModel.tGN B i j := by
  refine NModel.N_over_ext g fun σ P q t hq => ?_
  refine NModel.N_over_ext (q ≫ h) fun τ P' q' u hu => ?_
  have hg : (q' ≫ q) ≫ g = (q' ≫ t) ≫ NιOver σ := by rw [Category.assoc, hq, Category.assoc]
  have hh : (q' ≫ q) ≫ h = u ≫ NιOver τ := by rw [Category.assoc, hu]
  have hg' : (q' ≫ q) ≫ g ≫ NPow B i k = ((q' ≫ t) ≫ torPow B i k) ≫ NιOver σ := by
    rw [← Category.assoc, hg, Category.assoc, NιOver_NPow]; simp only [Category.assoc]
  have hh' : (q' ≫ q) ≫ h ≫ NPow B j k = (u ≫ torPow B j k) ≫ NιOver τ := by
    rw [← Category.assoc, hh, Category.assoc, NιOver_NPow]; simp only [Category.assoc]
  have e1 : (q' ≫ q) ≫ (lift g h ≫ NModel.tGN B i j) ≫ NPow B (i + j) k =
      (lift ((q' ≫ t) ≫ torPow B i k) (u ≫ torPow B j k) ≫ torConcat) ≫
        NιOver (Equiv.Perm.blockSum₂ σ τ) := by
    rw [← Category.assoc, ← Category.assoc, comp_lift, hg, hh, tGN_comp_gen, Category.assoc, NιOver_NPow,
      ← Category.assoc, torConcat_pow]
  have e2 : (q' ≫ q) ≫ lift (g ≫ NPow B i k) (h ≫ NPow B j k) ≫ NModel.tGN B i j =
      (lift ((q' ≫ t) ≫ torPow B i k) (u ≫ torPow B j k) ≫ torConcat) ≫
        NιOver (Equiv.Perm.blockSum₂ σ τ) := by
    rw [← Category.assoc, comp_lift, hg', hh', tGN_comp_gen]
  have key := e1.trans e2.symm
  simpa only [Category.assoc] using key

end tor

variable (k : ℕ) (hk : 0 < k)

lemma act_psi (m : ℕ) (s : SimplexCategoryᵒᵖ) {T : Over ZB}
    (x : T ⟶ ((sphereSplitS ZB).smashPow m).toSO.obj s) (g : T ⟶ NOver ZB (m + 1)) :
    (lift x g ≫ (NModel.actPos (SAct ZB) m s).act) ≫ (smashPowHom (psiHom k hk) m).toSO.app s =
      lift (x ≫ (smashPowHom (psiHom k hk) m).toSO.app s) (g ≫ NPow ZB (m + 1) k) ≫
        (NModel.actPos (SAct ZB) m s).act := by
  ext1
  rw [Over.comp_left, NModel.actPos_left, NModel.actPos_left, Category.assoc, Hom.toSO_app_left]
  show _ ≫ NActPow (SAct ZB) m s.unop ≫ _ = _
  erw [psi_NActPow, ← Category.assoc, lift_pbMap_gen]
  rfl

/-- **The integral Adams operation as a positive-rank map of the `(S, N)` data.** -/
def psiSNPos :
    PosPermData.PosHom (NModel.posData (sphereSplitS ZB) (SAct ZB)) (NModel.posData (sphereSplitS ZB) (SAct ZB)) where
  fX i hi := match i, hi with
    | m + 1, _ => (smashPowHom (psiHom k hk) m).toSO
  fG i _ := NPow ZB i k
  fG_one i _ T := NPow_one T k
  fG_mul i _ T g h := NPow_mul T k g h
  pt i hi s := by
    match i, hi with
    | m + 1, _ =>
      ext1
      show coprod.inl ≫ ((smashPowHom (psiHom k hk) m).app s.unop).hom = coprod.inl
      exact SplitHom.base _
  act i hi s _ x g := by
    match i, hi with
    | m + 1, _ => exact act_psi k hk m s x g
  tX i j hi hj s _ x y := by
    match i, j, hi, hj with
    | a + 1, b + 1, _, _ => exact NModel.tXpos_powHom (psiHom k hk) a b s x y
  tG i j _ _ _ g h := tGN_NPow k g h
  sig i j _ _ s _ x y := by
    exact (congrArg (· ≫ NPow ZB (i + j) k) (NModel.comp_sigN (K := sphereSplitS ZB) (lift x y))).trans
      ((Category.assoc _ _ _).trans ((congrArg (toUnit _ ≫ ·) (permPtN_NPow k (blockSwap i j))).trans
        (NModel.comp_sigN (K := sphereSplitS ZB) _).symm))

/-- **The integral Adams operation `ψ^k` as an endofunctor of the graded permutative `(S, N)` system.** -/
def psiSNHom : GradedPermCat.Hom (sphereSN ZB).toGradedPermCat (sphereSN ZB).toGradedPermCat :=
  (psiSNPos k hk).toHom

end StableAdams.ArithmeticFractureSquare.PointNerve
