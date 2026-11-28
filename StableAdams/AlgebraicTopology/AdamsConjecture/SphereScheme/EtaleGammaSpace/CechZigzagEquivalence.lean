module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.Functoriality
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.NormalizedRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.NormalizerModelFunctor
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.EtaleGammaSpace.ZeroGrade
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid `z`-equivalence through the singular Čech zigzag

* `etMap_weq_of_comparison`: for any map `φ` of simplicial complex schemes, if the components `α` and
  the raw augmentations `β` of source and target are weak equivalences, and so is the induced map of
  `β`-targets, then `ét_C(φ)` is a weak equivalence. This is two-out-of-three on the **proved**
  naturality squares `setMap_alphaC`, `setMap_betaRaw`; the four comparison hypotheses are exactly the
  external analytic–étale input (Friedlander 8.4/8.5 with the intended completion and its holim
  transport), and the target hypothesis is the analytic input (Sing of the realized `z`, then `C`).
* `etZ_weq_of_comparison`: the same for the actual `homL … (sphereZHom specC) J S`, with the remaining
  step `Map(K, -)` on this map kept as an explicit hypothesis.
* `etZ_weq_all_of_comparison`: the weak equivalence of `etE0L.map (homL …)` for **all** `n, J, S`, from those hypotheses
  for the nonzero gradings only; the zero-grade and rank-zero cases are proved (`etZ_weq_of_isZ`).

No hypothesis here is the conclusion: each is a weak-equivalence statement about a constructed map
other than `etE0L.map (homL …)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomotopicalAlgebra MorphismProperty MonoidalClosed

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

open SimplicialRigidCover

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (Ω : Type) [Field Ω] (C : SSet.{0} ⥤ SSet.{0})

/-- **Two-out-of-three through the singular Čech zigzag.** -/
theorem etMap_weq_of_comparison {Yo Xo : SimplicialObject (Over SpecC)} (φ : Yo ⟶ Xo)
    [∀ n, IsLocallyNoetherian ((Yo ⋙ Over.forget SpecC).obj (Opposite.op n))]
    (hαY : WeakEquivalence (alphaC Ω C Yo)) (hαX : WeakEquivalence (alphaC Ω C Xo))
    (hβY : WeakEquivalence (betaRaw (Ω := Ω) C Yo)) (hβX : WeakEquivalence (betaRaw (Ω := Ω) C Xo))
    (hT : WeakEquivalence (singTargetMap (Ω := Ω) φ C)) :
    WeakEquivalence (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt φ)) := by
  have h1 : WeakEquivalence (setMap (Ω := Ω) φ C ≫ betaRaw (Ω := Ω) C Xo) := by
    rw [setMap_betaRaw]
    infer_instance
  have h2 : WeakEquivalence (setMap (Ω := Ω) φ C) := weakEquivalence_of_postcomp _ (betaRaw (Ω := Ω) C Xo)
  have h3 : WeakEquivalence (alphaC Ω C Yo ≫ StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt φ)) := by
    rw [← setMap_alphaC]
    infer_instance
  exact weakEquivalence_of_precomp (alphaC Ω C Yo) _

namespace EtGamma

open GradedPermCat

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The actual rigid nerves of `(E, N)` and `(S, N)` as simplicial complex schemes. -/
noncomputable abbrev nEN : SimplicialObject (Over SpecC) := (rigL fixedEN goodFactors_EN J S).obj
noncomputable abbrev nSN : SimplicialObject (Over SpecC) := (rigL fixedSN goodFactors_SN J S).obj

instance noethEN_op (m : SimplexCategory) :
    IsLocallyNoetherian ((nEN J S ⋙ Over.forget SpecC).obj (Opposite.op m)) :=
  EtDom.isLocallyNoetherian (toDom.obj (rigL fixedEN goodFactors_EN J S)) (Opposite.op m)

/-- The rigid nerve map of `z`, as a map of simplicial complex schemes. -/
noncomputable abbrev zNerve : nEN J S ⟶ nSN J S := (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S).hom

/-- `Ét_C(homL z) = Map(K, ét_C(rigN z))`. -/
lemma etE0L_map_homL_z :
    (etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S) =
      (ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt (zNerve J S))) := rfl

/-- **The rigid `z`-equivalence**: the étale weak equivalence from the comparison hypotheses, and the
endpoint after `Map(K, -)`. -/
theorem etZ_weq_of_comparison
    (hαY : WeakEquivalence (alphaC Ω C (nEN J S)))
    (hαX : WeakEquivalence (alphaC Ω C (nSN J S)))
    (hβY : WeakEquivalence (betaRaw (Ω := Ω) C (nEN J S)))
    (hβX : WeakEquivalence (betaRaw (Ω := Ω) C (nSN J S)))
    (hT : WeakEquivalence (singTargetMap (Ω := Ω) (zNerve J S) C))
    (hMapK : WeakEquivalence (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt (zNerve J S))) →
      WeakEquivalence ((ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt (zNerve J S))))) :
    WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S)) := by
  rw [etE0L_map_homL_z]
  exact hMapK (etMap_weq_of_comparison Ω C (zNerve J S) hαY hαX hβY hβX hT)

/-- **The weak equivalence of `etE0L.map (homL …)` for all `n, J, S`** from the comparison hypotheses at nonzero gradings; the
zero-grade and rank-zero cases need no hypothesis. -/
theorem etZ_weq_all_of_comparison
    (h : ∀ (n : ℕ) (J : Fin n → ℕ), isZ J = false → ∀ S : Finset (Fin n),
      WeakEquivalence (alphaC Ω C (nEN J S)) ∧ WeakEquivalence (alphaC Ω C (nSN J S)) ∧
      WeakEquivalence (betaRaw (Ω := Ω) C (nEN J S)) ∧
      WeakEquivalence (betaRaw (Ω := Ω) C (nSN J S)) ∧
      WeakEquivalence (singTargetMap (Ω := Ω) (zNerve J S) C) ∧
      (WeakEquivalence (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt (zNerve J S))) →
        WeakEquivalence ((ihom (Kt Ω C)).map (StableAdams.EtaleHomotopyType.etMap (Ω := Ω) C (fgt (zNerve J S)))))) :
    ∀ (n : ℕ) (J : Fin n → ℕ) (S : Finset (Fin n)),
      WeakEquivalence ((etE0L Ω C).map (homL goodFactors_EN goodFactors_SN (sphereZHom specC) J S)) :=
  (etZ_weq_iff_nonzero Ω C).2 fun n J hJ S =>
    have hh := h n J hJ S
    etZ_weq_of_comparison Ω C J S hh.1 hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2.1 hh.2.2.2.2.2

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
