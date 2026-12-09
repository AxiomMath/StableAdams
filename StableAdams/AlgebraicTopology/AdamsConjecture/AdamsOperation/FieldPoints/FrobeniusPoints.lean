module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.Endofunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.DiagonalNerveMap
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The integral Adams operation `ψ^q` is the Frobenius on the `F̄_q`-points of the actual nerves

For the endofunctor `psiSNHom q` of the `(S, N)` system `PZ = sphereSN ℤ`:

* `psi_X_frob`, `Gpts_NPow`, `normalizerMap_pow_frob`, `psi_G_frob`: on all `F̄_q`-points of the factors `S^{∧i}_s`
  and groups `N_i`, `ψ^q` is precomposition with `Spec(Fr^q)` (`XPts_psi_frob`, `normFieldEquiv_NPow`,
  `Gpts_lab`);
* `psi_HI_frob`, `psi_OIS_frob`, `psi_KI_frob`, `ptsCoord_psi_frob`: the same on the products `H_J`,
  `O_{J,S}`, `K_J` and on the point actions;
* **`psi_rigPts_frob`**: on the `F̄_q`-points of every actual rigid nerve `D_J^S(S, N)`, the map
  `homDiag (psiSNHom q) J S` is precomposition with `Spec(Fr^q)`.
The Γ-level consequence is `psi_frob_rigS`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 8000000

variable {q : ℕ} [Fact q.Prime]

/-- `ψ^q` on `F̄_q`-points of the factors is the Frobenius. -/
theorem psi_X_frob (i : ℕ) (s : SimplexCategoryᵒᵖ) (x : TF (Fqbar q) ⟶ (PZ.X i).obj s) :
    x ≫ ((psiSNHom q (Fact.out : q.Prime).pos).fX i).app s = specOv (frobenius (Fqbar q) q) ≫ x := by
  obtain ⟨v, rfl⟩ := (XPts (Fqbar q) i s).surjective x
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    ext1
    exact XPts_psi_frob m s v

lemma Gpts_NPow {F : Type} [Field F] (k m : ℕ) (x : Normalizer (m + 1) Fˣ) :
    normPtsF F (m + 1) x ≫ NPow ZB (m + 1) k = normPtsF F (m + 1) (normalizerMap (powMonoidHom k) x) := by
  rw [normPtsF, MulEquiv.trans_apply, MulEquiv.trans_apply, normFieldEquiv_NPow]
  congr 1

lemma normalizerMap_pow_frob {n : ℕ} (x : Normalizer n (Fqbar q)ˣ) :
    normalizerMap (powMonoidHom q) x = normalizerMap (Units.map (frobenius (Fqbar q) q).toMonoidHom) x :=
  SemidirectProduct.ext (funext fun j => Units.ext (by simp [frobenius_def])) rfl

/-- `ψ^q` on `F̄_q`-points of the normalizers is the Frobenius. -/
theorem psi_G_frob (i : ℕ) (g : TF (Fqbar q) ⟶ PZ.G i) :
    g ≫ (psiSNHom q (Fact.out : q.Prime).pos).fG i = specOv (frobenius (Fqbar q) q) ≫ g := by
  obtain ⟨x, rfl⟩ := (Gpts (Fqbar q) i).surjective g
  match i with
  | 0 => exact toUnit_unique _ _
  | m + 1 =>
    exact (Gpts_NPow q m x).trans ((congrArg (normPtsF (Fqbar q) (m + 1)) (normalizerMap_pow_frob x)).trans
      (Gpts_lab (frobenius (Fqbar q) q) (m + 1) x))

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

theorem psi_HI_frob (h : TF (Fqbar q) ⟶ PZ.HI J) :
    h ≫ HIhom (psiSNHom q (Fact.out : q.Prime).pos) J = specOv (frobenius (Fqbar q) q) ≫ h :=
  finProd_ext _ fun k => by rw [Category.assoc, HIhom_finπ, ← Category.assoc, psi_G_frob, Category.assoc]

theorem psi_OIS_frob (s : SimplexCategoryᵒᵖ) (o : TF (Fqbar q) ⟶ PZ.OIS J s S) :
    o ≫ OIShom (psiSNHom q (Fact.out : q.Prime).pos) J s S = specOv (frobenius (Fqbar q) q) ≫ o := by
  refine PZ.OIS_ext J (fun k => ?_) ?_
  · rw [Category.assoc, OIShom_xc, ← Category.assoc, psi_X_frob, Category.assoc]
  · rw [Category.assoc, OIShom_cc, ← Category.assoc, psi_HI_frob, Category.assoc]

theorem psi_KI_frob (g : TF (Fqbar q) ⟶ PZ.KI J) :
    g ≫ KIhom (psiSNHom q (Fact.out : q.Prime).pos) J = specOv (frobenius (Fqbar q) q) ≫ g := by
  apply CartesianMonoidalCategory.hom_ext
  · refine finProd_ext _ fun t => ?_
    have h := KIhom_gc (psiSNHom q (Fact.out : q.Prime).pos) (I := J) t
    change (g ≫ KIhom (psiSNHom q (Fact.out : q.Prime).pos) J) ≫ PZ.gc J t =
      (specOv (frobenius (Fqbar q) q) ≫ g) ≫ PZ.gc J t
    rw [Category.assoc, h, ← Category.assoc, psi_G_frob, Category.assoc]
  · change (g ≫ KIhom (psiSNHom q (Fact.out : q.Prime).pos) J) ≫ PZ.hc J =
      (specOv (frobenius (Fqbar q) q) ≫ g) ≫ PZ.hc J
    rw [Category.assoc, KIhom_hc, ← Category.assoc, psi_HI_frob, Category.assoc]

lemma ptsCoord_psi_frob :
    (ptsCoord (homSimpCoord (psiSNHom q (Fact.out : q.Prime).pos) S) (TF (Fqbar q))).ptDiagHom =
      (preCoord (PZ.actSimp J S) (specOv (frobenius (Fqbar q) q))).ptDiagHom := by
  ext s p
  refine Prod.ext (psi_OIS_frob J S s p.1) (funext fun k => ?_)
  change lift _ (p.2 k) ≫ snd _ _ ≫ KIhom (psiSNHom q (Fact.out : q.Prime).pos) J =
    specOv (frobenius (Fqbar q) q) ≫ p.2 k
  rw [lift_snd_assoc]
  exact psi_KI_frob J (p.2 k)

/-- **On the `F̄_q`-points of every actual rigid nerve `D_J^S(S, N)`, the integral `ψ^q` is the Frobenius.** -/
theorem psi_rigPts_frob :
    Functor.whiskerRight (homDiag (psiSNHom q (Fact.out : q.Prime).pos) (I := J) S)
        (coyoneda.obj (op (TF (Fqbar q)))) =
      Functor.whiskerLeft (PZ.rigN J S) (coyoneda.map (specOv (frobenius (Fqbar q) q)).op) := by
  have h := diagPtsIso_diagHom (homSimpCoord (psiSNHom q (Fact.out : q.Prime).pos) (I := J) S) (TF (Fqbar q))
  have h2 := diagPtsIso_pre (PZ.actSimp J S) (specOv (frobenius (Fqbar q) q))
  rw [ptsCoord_psi_frob] at h
  exact (cancel_mono _).1 (h.trans h2.symm)

end StableAdams.ArithmeticFractureSquare.PointNerve
