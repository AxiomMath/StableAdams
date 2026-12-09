/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.RingTheory.Etale.ComponentRing.EtaleAcyclic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Geometric points of a finite algebra over a strictly henselian local ring

Let `R` be a strictly henselian local ring, `B` a finite `R`-algebra, and `φ : κ(R) →+* Ω` an
embedding of the residue field into an **algebraically closed** field `Ω` (a geometric point over
the closed point of `Spec R`).

* `GeomPt B φ`: ring maps `ψ : B →+* Ω` with `ψ ∘ (R → B) = φ ∘ residue`, i.e. geometric points of
  `Spec B` over the given geometric point of `Spec R`;
* `isMaximal_ker`: their kernels are maximal;
* **`geomPtEquiv : GeomPt B φ ≃ MaximalSpectrum B`**, `ψ ↦ ker ψ`. Surjectivity uses that
  `κ(M)` is algebraic over `κ(R)` and `Ω` is algebraically closed (`IsAlgClosed.lift`);
  injectivity uses that `κ(M)` is purely inseparable over the separably closed `κ(R)`, so a
  `κ(R)`-embedding `κ(M) → Ω` is unique.

`geomPtEquiv` is the ring form of the index set in
`(f_* F)_ȳ ≅ ∏_{x̄ ↦ ȳ} F_x̄` (SGA 4 VIII 5.5). Algebraic closedness of `Ω` is necessary here: for
a separably closed, non-perfect `Ω` a purely inseparable residue extension has no `Ω`-point.
-/

noncomputable section

universe u v

open IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace Constructible

variable {R : Type u} [CommRing R] [IsStrictlyHenselian R]
  (B : Type u) [CommRing B] [Algebra R B] [Module.Finite R B]
  {Ω : Type v} [Field Ω] (φ : ResidueField R →+* Ω)

/-- Geometric points of `Spec B` over the geometric point `φ` of the closed point of `Spec R`. -/
def GeomPt : Type (max u v) :=
  {ψ : B →+* Ω // ψ.comp (algebraMap R B) = φ.comp (residue R)}

variable {B φ}

omit [Module.Finite R B] in
lemma GeomPt.comap_ker (ψ : GeomPt B φ) :
    (RingHom.ker ψ.1).comap (algebraMap R B) = maximalIdeal R := by
  ext r
  rw [Ideal.mem_comap, RingHom.mem_ker, ← RingHom.comp_apply, ψ.2, RingHom.comp_apply,
    map_eq_zero_iff φ φ.injective, residue_eq_zero_iff]

/-- **Kernels of geometric points over the closed point are maximal.** -/
theorem GeomPt.isMaximal_ker (ψ : GeomPt B φ) : (RingHom.ker ψ.1).IsMaximal := by
  have : Algebra.IsIntegral R B := Algebra.IsIntegral.of_finite R B
  have := RingHom.ker_isPrime ψ.1
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) _
    (show (Ideal.comap (algebraMap R B) (RingHom.ker ψ.1)).IsMaximal from
      ψ.comap_ker ▸ maximalIdeal.isMaximal R)

/-- The maximal ideal of a geometric point. -/
def GeomPt.toMax (ψ : GeomPt B φ) : MaximalSpectrum B := ⟨_, ψ.isMaximal_ker⟩

section Residue

variable (M : MaximalSpectrum B)

/-- `κ(M) = B ⧸ M` as a field. -/
abbrev ResM : Type u := B ⧸ M.asIdeal

instance instFieldResM : Field (ResM M) := Ideal.Quotient.field M.asIdeal

omit [IsStrictlyHenselian R] in
include R in
lemma isIntegral_resM : Algebra.IsIntegral R (ResM M) := by
  have : Module.Finite R (ResM M) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R M.asIdeal).toLinearMap
      Ideal.Quotient.mk_surjective
  exact Algebra.IsIntegral.of_finite R _

end Residue

/-- **Every maximal ideal carries a geometric point** (`Ω` algebraically closed). -/
theorem GeomPt.exists_toMax_eq [IsAlgClosed Ω] (M : MaximalSpectrum B) :
    ∃ ψ : GeomPt B φ, ψ.toMax = M := by
  have := isIntegral_resM (R := R) M
  let : Algebra (ResidueField R) Ω := φ.toAlgebra
  have : Algebra.IsAlgebraic (ResidueField R) (ResM M) :=
    have : Module.Finite (ResidueField R) (ResM M) := by
      have : Module.Finite R (ResM M) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ R M.asIdeal).toLinearMap
          Ideal.Quotient.mk_surjective
      infer_instance
    Algebra.IsIntegral.isAlgebraic
  let g : ResM M →ₐ[ResidueField R] Ω := IsAlgClosed.lift
  let ψ : B →+* Ω := g.toRingHom.comp (Ideal.Quotient.mk M.asIdeal)
  have hψ : ψ.comp (algebraMap R B) = φ.comp (residue R) := by
    ext r
    change g (Ideal.Quotient.mk M.asIdeal (algebraMap R B r)) = φ (residue R r)
    have : Ideal.Quotient.mk M.asIdeal (algebraMap R B r) =
        algebraMap (ResidueField R) (ResM M) (residue R r) :=
      (IsScalarTower.algebraMap_apply R (ResidueField R) (ResM M) r)
    rw [this, g.commutes]; rfl
  refine ⟨⟨ψ, hψ⟩, MaximalSpectrum.ext ?_⟩
  change RingHom.ker ψ = M.asIdeal
  rw [RingHom.ker_comp_of_injective _ g.toRingHom.injective, Ideal.mk_ker]

/-- **Geometric points with the same maximal ideal coincide** (`κ(M)/κ(R)` purely
inseparable). -/
theorem GeomPt.toMax_injective : Function.Injective (GeomPt.toMax (B := B) (φ := φ)) := by
  intro ψ ψ' h
  have hk : RingHom.ker ψ.1 = RingHom.ker ψ'.1 := congrArg MaximalSpectrum.asIdeal h
  set M : MaximalSpectrum B := ψ.toMax
  have hM : M.asIdeal = RingHom.ker ψ.1 := rfl
  have := isIntegral_resM (R := R) M
  let : Algebra (ResidueField R) Ω := φ.toAlgebra
  have : Algebra.IsAlgebraic (ResidueField R) (ResM M) :=
    have : Module.Finite (ResidueField R) (ResM M) := by
      have : Module.Finite R (ResM M) :=
        Module.Finite.of_surjective (Ideal.Quotient.mkₐ R M.asIdeal).toLinearMap
          Ideal.Quotient.mk_surjective
      infer_instance
    Algebra.IsIntegral.isAlgebraic
  have : IsSepClosed (ResidueField R) := IsStrictlyHenselian.isSepClosed
  -- both points factor through `κ(M)` as `κ(R)`-algebra maps
  let lift (χ : GeomPt B φ) (hχ : M.asIdeal ≤ RingHom.ker χ.1) : ResM M →ₐ[ResidueField R] Ω :=
    { Ideal.Quotient.lift M.asIdeal χ.1 fun b hb => hχ hb with
      commutes' := fun c => by
        obtain ⟨r, rfl⟩ := residue_surjective c
        have e1 : algebraMap (ResidueField R) (ResM M) (residue R r) =
            Ideal.Quotient.mk M.asIdeal (algebraMap R B r) :=
          (IsScalarTower.algebraMap_apply R (ResidueField R) (ResM M) r).symm
        exact (congrArg (Ideal.Quotient.lift M.asIdeal χ.1 fun b hb => hχ hb) e1).trans
          ((Ideal.Quotient.lift_mk _ _ _).trans (congrFun (congrArg DFunLike.coe χ.2) r)) }
  have e := Subsingleton.elim (lift ψ hM.le) (lift ψ' (hM.trans hk).le)
  apply Subtype.ext
  ext b
  exact congrArg (fun χ : ResM M →ₐ[ResidueField R] Ω => χ (Ideal.Quotient.mk _ b)) e

/-- **Geometric points over the closed point ↔ maximal ideals.** -/
def geomPtEquiv [IsAlgClosed Ω] : GeomPt B φ ≃ MaximalSpectrum B :=
  Equiv.ofBijective GeomPt.toMax
    ⟨GeomPt.toMax_injective, fun M => GeomPt.exists_toMax_eq M⟩

lemma geomPtEquiv_apply [IsAlgClosed Ω] (ψ : GeomPt B φ) :
    (geomPtEquiv ψ).asIdeal = RingHom.ker ψ.1 := rfl

end Constructible

end StableAdams.EtaleHomotopyType
