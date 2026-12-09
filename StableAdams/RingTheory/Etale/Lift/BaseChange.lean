/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.RingTheory.Etale.Lift.StandardEtale

@[expose] public section

/-!
# Base change of a lifted standard étale algebra

Let `A ⟶ Ā` be a ring map, `P̄` a standard étale pair over `Ā` and `P` a standard étale pair over
`A` with `f ↦ f̄` and `g ↦ ḡ^(k+1)` (as produced by `exists_lift`). Then
**`baseChangeEquiv : Ā ⊗[A] P.Ring ≃ₐ[Ā] P̄.Ring`**, with `1 ⊗ X ↦ X`
(`baseChangeEquiv_tmul_X`). Geometrically, `Spec P.Ring ×_{Spec A} Spec Ā ≅ Spec P̄.Ring`: the
lifted étale neighbourhood restricts to the given one over the closed subscheme.
-/

noncomputable section

open Polynomial TensorProduct

namespace StableAdams.EtaleHomotopyType

namespace StandardEtalePair

variable {A Ab : Type*} [CommRing A] [CommRing Ab] [Algebra A Ab]
  {P : _root_.StandardEtalePair A} {Pb : _root_.StandardEtalePair Ab} {k : ℕ}

/-- **Base change of a lifted standard étale algebra.** -/
def baseChangeEquiv (hf : P.f.map (algebraMap A Ab) = Pb.f)
    (hg : P.g.map (algebraMap A Ab) = Pb.g ^ (k + 1)) : Ab ⊗[A] P.Ring ≃ₐ[Ab] Pb.Ring :=
  letI : Algebra A Pb.Ring := ((algebraMap Ab Pb.Ring).comp (algebraMap A Ab)).toAlgebra
  haveI : IsScalarTower A Ab Pb.Ring := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : P.HasMap Pb.X :=
    (hasMap_iff_of_map (algebraMap A Ab) hf hg rfl _).2 Pb.hasMap_X
  have h2 : Pb.HasMap ((1 : Ab) ⊗ₜ[A] P.X) :=
    (hasMap_iff_of_map (algebraMap A Ab) hf hg (IsScalarTower.algebraMap_eq _ _ _) _).1
      (P.hasMap_X.map (Algebra.TensorProduct.includeRight (R := A) (A := Ab) (B := P.Ring)))
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (Algebra.ofId Ab _) (P.lift Pb.X h1)
      (fun _ _ => Commute.all _ _))
    (Pb.lift _ h2)
    (Pb.hom_ext (by simp))
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (P.hom_ext (by simp)))

lemma baseChangeEquiv_tmul_X (hf : P.f.map (algebraMap A Ab) = Pb.f)
    (hg : P.g.map (algebraMap A Ab) = Pb.g ^ (k + 1)) :
    baseChangeEquiv hf hg ((1 : Ab) ⊗ₜ[A] P.X) = Pb.X := by
  simp [baseChangeEquiv]

end StandardEtalePair

end StableAdams.EtaleHomotopyType
