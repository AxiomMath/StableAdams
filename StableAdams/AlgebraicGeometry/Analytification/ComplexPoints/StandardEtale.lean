module

public import StableAdams.Analysis.Complex.Polynomial.SimpleRootLocalHomeomorph
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of a standard étale algebra

For `ℂ`-algebras `R → S` and a standard étale presentation `P : StandardEtalePresentation R S`
(`S ≅ R[X]_g/(f)`, `f` monic, `f'` invertible; Mathlib), with the evaluation topology on
`AffPt = (· →ₐ[ℂ] ℂ)`:

* `stdPt P : AffPt S → AffPt R × ℂ`, `χ ↦ (χ ∘ (R → S), χ(x))`, lands in the root space
  `RootSet (fun ψ => f^ψ) (fun (ψ, t) => g^ψ(t))` (`stdPt_mem`);
* `stdHomeo P : AffPt S ≃ₜ RootSet …` (inverse by the universal property `StandardEtalePair.lift`,
  continuity of the inverse from `s · g(x)^n = p(x)`);
* **`isLocalHomeomorph_comap_standardEtale`**: `AffPt.comap (R → S)` is a local homeomorphism
  (`RootLocal.isLocalHomeomorph_rootFst`; `f'` is a unit at every point, `HasMap.isUnit_derivative_f`).
-/

open Polynomial Topology Set

namespace StableAdams.AlgebraicPermutativeCategories

namespace StdEtalePts

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S] [Algebra R S]
  [IsScalarTower ℂ R S] (P : StandardEtalePresentation R S)

/-- The polynomial family `ψ ↦ f^ψ`. -/
noncomputable def fam (q : R[X]) (ψ : AffPt R) : ℂ[X] := q.map (ψ : R →ₐ[ℂ] ℂ).toRingHom

/-- The open condition `g^ψ(t) ≠ 0`. -/
noncomputable def gfun (p : AffPt R × ℂ) : ℂ := (fam P.g p.1).eval p.2

/-- The restriction to `R`. -/
noncomputable def res (χ : AffPt S) : AffPt R := AffPt.comap (IsScalarTower.toAlgHom ℂ R S) χ

lemma res_apply (χ : AffPt S) (r : R) : res χ r = χ (algebraMap R S r) := rfl

lemma eval_fam_res (χ : AffPt S) (q : R[X]) : (fam q (res χ)).eval (χ P.x) = χ (aeval P.x q) := by
  rw [fam, eval_map, aeval_def, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  rfl

/-- The coordinate map. -/
noncomputable def stdPt (χ : AffPt S) : AffPt R × ℂ := (res χ, χ P.x)

lemma stdPt_mem (χ : AffPt S) : stdPt P χ ∈ RootLocal.RootSet (fam P.f) (gfun P) := by
  refine ⟨?_, ?_⟩
  · change (fam P.f (res χ)).eval (χ P.x) = 0
    rw [eval_fam_res, P.hasMap.1, map_zero]
  · change (fam P.g (res χ)).eval (χ P.x) ≠ 0
    rw [eval_fam_res]
    exact (P.hasMap.2.map χ).ne_zero

/-- **Every element is a polynomial in `x` over `R` divided by a power of `g(x)`**: its value at a point. -/
theorem apply_eq (s : S) : ∃ (p : R[X]) (n : ℕ), ∀ χ : AffPt S,
    χ s = (fam p (res χ)).eval (χ P.x) / (fam P.g (res χ)).eval (χ P.x) ^ n := by
  obtain ⟨p, n, hp⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x s
  refine ⟨p, n, fun χ => ?_⟩
  rw [eval_fam_res, eval_fam_res, ← hp, map_mul, map_pow]
  have hne : χ (aeval P.x P.g) ≠ 0 := (P.hasMap.2.map χ).ne_zero
  field_simp

lemma stdPt_injective : Function.Injective (stdPt P) := by
  intro χ₁ χ₂ he
  have h1 : res χ₁ = res χ₂ := congrArg Prod.fst he
  have h2 : χ₁ P.x = χ₂ P.x := congrArg Prod.snd he
  refine AlgHom.ext fun s => ?_
  obtain ⟨p, n, hs⟩ := apply_eq P s
  rw [hs χ₁, hs χ₂, h1, h2]

theorem continuous_eval_fam (q : R[X]) : Continuous fun p : AffPt R × ℂ => (fam q p.1).eval p.2 := by
  have : (fun p : AffPt R × ℂ => (fam q p.1).eval p.2) =
      fun p => ∑ i ∈ Finset.range (q.natDegree + 1), p.1 (q.coeff i) * p.2 ^ i := by
    funext p
    unfold fam
    rw [eval_eq_sum_range' (n := q.natDegree + 1) (lt_of_le_of_lt (natDegree_map_le) (Nat.lt_succ_self _))]
    simp [coeff_map]
  rw [this]
  exact continuous_finsetSum _ fun i _ =>
    ((AffPt.continuous_apply _).comp continuous_fst).mul (continuous_snd.pow i)

lemma continuous_stdPt : Continuous (stdPt P) :=
  (AffPt.continuous_comap _).prodMk (AffPt.continuous_apply _)

/-- The `R`-algebra structure on `ℂ` given by a point. -/
noncomputable abbrev algOf (ψ : AffPt R) : Algebra R ℂ := ((ψ : R →ₐ[ℂ] ℂ) : R →+* ℂ).toAlgebra

lemma hasMap_root (q : RootLocal.RootSet (fam P.f) (gfun P)) : letI := algOf q.1.1; P.HasMap q.1.2 := by
  letI := algOf q.1.1
  refine ⟨?_, ?_⟩
  · have := q.2.1
    rwa [fam, eval_map] at this
  · have := q.2.2
    rw [gfun, fam, eval_map] at this
    exact isUnit_iff_ne_zero.2 this

/-- The `R`-algebra point over a point of the root space (universal property). -/
noncomputable def ofRootR (q : RootLocal.RootSet (fam P.f) (gfun P)) : letI := algOf q.1.1; S →ₐ[R] ℂ :=
  letI := algOf q.1.1
  (P.lift q.1.2 (hasMap_root P q)).comp P.equivRing.toAlgHom

lemma ofRootR_x (q : RootLocal.RootSet (fam P.f) (gfun P)) : ofRootR P q P.x = q.1.2 := by
  letI := algOf q.1.1
  simp [ofRootR]

lemma ofRootR_alg (q : RootLocal.RootSet (fam P.f) (gfun P)) (r : R) :
    ofRootR P q (algebraMap R S r) = q.1.1 r := by
  letI := algOf q.1.1
  exact (ofRootR P q).commutes r

/-- The point of `S` over a point of the root space. -/
noncomputable def ofRoot (q : RootLocal.RootSet (fam P.f) (gfun P)) : AffPt S where
  toRingHom := letI := algOf q.1.1; (ofRootR P q).toRingHom
  commutes' c := by
    letI := algOf q.1.1
    change ofRootR P q (algebraMap ℂ S c) = c
    rw [IsScalarTower.algebraMap_apply ℂ R S, ofRootR_alg]
    exact (q.1.1 : R →ₐ[ℂ] ℂ).commutes c

lemma stdPt_ofRoot (q : RootLocal.RootSet (fam P.f) (gfun P)) : stdPt P (ofRoot P q) = q.1 :=
  Prod.ext (AlgHom.ext fun r => by
    letI := algOf q.1.1
    change ofRootR P q (algebraMap R S r) = _
    exact ofRootR_alg P q r) (by
    letI := algOf q.1.1
    change ofRootR P q P.x = _
    exact ofRootR_x P q)

/-- **Complex points of a standard étale algebra are the root space.** -/
noncomputable def stdHomeo : AffPt S ≃ₜ RootLocal.RootSet (fam P.f) (gfun P) where
  toFun χ := ⟨stdPt P χ, stdPt_mem P χ⟩
  invFun := ofRoot P
  left_inv χ := stdPt_injective P (stdPt_ofRoot P ⟨_, stdPt_mem P χ⟩)
  right_inv q := Subtype.ext (stdPt_ofRoot P q)
  continuous_toFun := (continuous_stdPt P).subtype_mk _
  continuous_invFun := by
    refine (AffPt.continuous_iff _).2 fun s => ?_
    obtain ⟨p, n, hs⟩ := apply_eq P s
    have hfun : (fun q : RootLocal.RootSet (fam P.f) (gfun P) => ofRoot P q s) =
        fun q => (fam p q.1.1).eval q.1.2 / (fam P.g q.1.1).eval q.1.2 ^ n := by
      funext q
      rw [hs (ofRoot P q)]
      have h := stdPt_ofRoot P q
      rw [show res (ofRoot P q) = q.1.1 from congrArg Prod.fst h,
        show (ofRoot P q) P.x = q.1.2 from congrArg Prod.snd h]
    rw [hfun]
    refine ((continuous_eval_fam p).comp continuous_subtype_val).div
      (((continuous_eval_fam P.g).comp continuous_subtype_val).pow n) fun q => pow_ne_zero _ q.2.2

include P in
/-- **The restriction of complex points along a standard étale algebra is a local homeomorphism.** -/
theorem isLocalHomeomorph_comap_of_presentation :
    IsLocalHomeomorph (AffPt.comap (IsScalarTower.toAlgHom ℂ R S) : AffPt S → AffPt R) := by
  have hroot : IsLocalHomeomorph fun q : RootLocal.RootSet (fam P.f) (gfun P) => q.1.1 := by
    refine RootLocal.isLocalHomeomorph_rootFst (d := P.f.natDegree)
      (fun ψ => P.monic_f.map _) (fun ψ => P.monic_f.natDegree_map _)
      (fun i => by simpa [fam, coeff_map] using AffPt.continuous_apply (P.f.coeff i))
      (continuous_eval_fam P.g) fun q hq => ?_
    let _ := algOf q.1
    have hu := (hasMap_root P ⟨q, hq⟩).isUnit_derivative_f
    rw [fam, derivative_map, eval_map]
    exact hu.ne_zero
  have : (AffPt.comap (IsScalarTower.toAlgHom ℂ R S) : AffPt S → AffPt R) =
      (fun q : RootLocal.RootSet (fam P.f) (gfun P) => q.1.1) ∘ stdHomeo P := rfl
  rw [this]
  exact hroot.comp (stdHomeo P).isLocalHomeomorph

/-- **The restriction of complex points along a standard étale algebra is a local homeomorphism.** -/
theorem isLocalHomeomorph_comap_standardEtale [Algebra.IsStandardEtale R S] :
    IsLocalHomeomorph (AffPt.comap (IsScalarTower.toAlgHom ℂ R S) : AffPt S → AffPt R) :=
  isLocalHomeomorph_comap_of_presentation
    (Algebra.IsStandardEtale.nonempty_standardEtalePresentation (R := R) (S := S)).some

end StdEtalePts

end StableAdams.AlgebraicPermutativeCategories
