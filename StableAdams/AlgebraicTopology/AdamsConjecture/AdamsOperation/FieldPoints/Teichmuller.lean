module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.PowerMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.ActionNerve
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.DiskToSphereNerveSquare
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The Teichmüller map commutes with the integral Adams operation on the points of the actual nerves

The Teichmüller character `E.teich : F̄_q^× →* ℂ^×` is a group homomorphism, hence commutes with `(·)^k`:

* `mIota_mLabU`, `normalizerMap_teich_pow`, `teichCoord_psiU`: on the model, `ι ∘ (·)^k = (·)^k ∘ ι`;
* **`teichRigPts_psi`**: on the points of every actual rigid nerve `D_J^S(S, N)`, the Teichmüller map intertwines the
  integral `ψ^k` on `F̄_q`-points with the integral `ψ^k` on `ℂ`-points (`rigPtsIso_psi` for both fields);
* **`teichDiag_psi`**: the same for the May-natural `teichDiag` on the full nerves.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 40000000

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (k : ℕ) (hk : 0 < k)

theorem mIota_mLabU (i : ℕ) (s : SimplexCategoryᵒᵖ) (v : MX (Fqbar q) i s) :
    mIota E i s (mLabU (powMonoidHom k) i s v) = mLabU (powMonoidHom k) i s (mIota E i s v) := by
  change ((sphereModel i).map (AdamsNormSch.discHom (powMonoidHom k)) ≫ (sphereModel i).map (iota E)).app s v =
    ((sphereModel i).map (iota E) ≫ (sphereModel i).map (AdamsNormSch.discHom (powMonoidHom k))).app s v
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  have h : AdamsNormSch.discHom (powMonoidHom k) ≫ iota E = iota E ≫ AdamsNormSch.discHom (powMonoidHom k) :=
    TopCat.ext fun a => map_pow E.teich (show (Fqbar q)ˣ from a) k
  rw [h]

lemma normalizerMap_teich_pow {n : ℕ} (x : Normalizer n (Fqbar q)ˣ) :
    normalizerMap E.teich (normalizerMap (powMonoidHom k) x) =
      normalizerMap (powMonoidHom k) (normalizerMap E.teich x) := by
  refine SemidirectProduct.ext (funext fun j => ?_) rfl
  exact map_pow E.teich _ k

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

lemma teichCoord_psiU :
    (uCoord (powMonoidHom k) J S).ptDiagHom ≫ (teichCoord E J S).ptDiagHom =
      (teichCoord E J S).ptDiagHom ≫ (uCoord (powMonoidHom k) J S).ptDiagHom := by
  ext s p
  refine Prod.ext (Prod.ext (funext fun j => mIota_mLabU E k _ s (p.1.1 j))
    (funext fun j => normalizerMap_teich_pow E k (p.1.2 j))) (funext fun j => ?_)
  exact Prod.ext (funext fun t => normalizerMap_teich_pow E k ((p.2 j).1 t))
    (funext fun t => normalizerMap_teich_pow E k ((p.2 j).2 t))

/-- **The Teichmüller map of rigid nerves intertwines the integral Adams operations on `F̄_q`- and `ℂ`-points.** -/
theorem teichRigPts_psi :
    teichRigPts E J S ≫ Functor.whiskerRight (homDiag (psiSNHom k hk) (I := J) S) (coyoneda.obj (op (TF ℂ))) =
      Functor.whiskerRight (homDiag (psiSNHom k hk) (I := J) S) (coyoneda.obj (op (TF (Fqbar q)))) ≫
        teichRigPts E J S := by
  exact conj_square (rigPtsIso (Fqbar q) J S) (rigPtsIso ℂ J S) (rigPtsIso (Fqbar q) J S) (rigPtsIso ℂ J S)
    (rigPtsIso_psi J S k hk) (rigPtsIso_psi J S k hk) (teichCoord_psiU E k J S)

/-- **On the full nerves, `teichDiag` intertwines the integral Adams operations.** -/
theorem teichDiag_psi :
    teichDiag E J ≫
        Functor.whiskerRight (homDiag (psiSNHom k hk) (I := J) Finset.univ) (coyoneda.obj (op (TF ℂ))) =
      Functor.whiskerRight (homDiag (psiSNHom k hk) (I := J) Finset.univ) (coyoneda.obj (op (TF (Fqbar q)))) ≫
        teichDiag E J := by
  rw [← teichRigPts_univ]
  exact teichRigPts_psi E k hk J Finset.univ

end StableAdams.ArithmeticFractureSquare.PointNerve
