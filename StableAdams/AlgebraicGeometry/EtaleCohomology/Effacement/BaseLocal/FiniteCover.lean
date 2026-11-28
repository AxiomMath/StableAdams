/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.FiniteCoverDegreeOne
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.AffineEtaleCover
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Absolute killing on a finite cover gives base-local killing, in every degree

Let `A` be a `ℂ`-algebra, `B` a finite `A`-algebra, and `c` a class of any degree on `Spec(B)^an` that is killable
(it dies on some étale surjection onto `Spec B`). Then for every prime `𝔭` of `A` there is an étale `A → A'`, with
a prime over `𝔭`, such that `c` already dies on `Spec (A' ⊗_A B)` (`exists_base_etale_kill_of_killable`). The killing
étale surjection may be taken affine (`killable_affine`). It has a section over `Sh(A, \overline{κ(𝔭)}) ⊗_A B`, which descends to a pointed étale neighbourhood.

This extends `exists_base_etale_kill_h1` from degree one to every degree: absolute killing on any scheme finite over a base becomes
étale-local killing on the base.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.ConstCoh

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StrictHenselization StableAdams.EtaleHomotopyType.HigherKilling StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : ℕ} [Fact p.Prime]

/-- **Killable classes on a finite cover die after an étale base change around every prime of the base.** -/
theorem exists_base_etale_kill_of_killable (B : Type) [CommRing B] [Algebra A B] [Module.Finite A B] {n : ℕ}
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj (algOver (A := A) B))) n)
    (hc : Killable p (algOver (A := A) B) n c) (𝔭 : Ideal A) [𝔭.IsPrime] :
    ∃ (A' : Type) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A') (Q : Ideal A') (_ : Q.IsPrime),
      Q.comap (algebraMap A A') = 𝔭 ∧
        Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map (bcHom A' B))) n c = 0 := by
  let Ω := AlgebraicClosure 𝔭.ResidueField
  have : CharZero Ω := charZero_of_injective_ringHom
    (f := (algebraMap A Ω).comp (algebraMap ℂ A)) (RingHom.injective _)
  have : IsAffine (algOver (A := A) B).left := by change IsAffine (Spec _); infer_instance
  obtain ⟨W, g, hWa, het, hsurj, hk⟩ := killable_affine hc
  let q : W.left ⟶ Spec (.of B) := g.left
  have : Etale q := het
  have : Surjective q := hsurj
  obtain ⟨N, s, hs⟩ := exists_stage_section_scheme A Ω B (W := W.left) q
  let s' : algOver (A := A) (N.P.Ring ⊗[A] B) ⟶ W := Over.homMk s (by
    have hw : g.left ≫ (algOver (A := A) B).hom = W.hom := Over.w g
    calc s ≫ W.hom = s ≫ g.left ≫ (algOver (A := A) B).hom := by rw [hw]
      _ = (s ≫ q) ≫ (algOver (A := A) B).hom := (Category.assoc _ _ _).symm
      _ = _ := by rw [hs]; exact Over.w (bcHom N.P.Ring B))
  have hfac : s' ≫ g = bcHom N.P.Ring B := by
    ext1
    rw [Over.comp_left]
    exact hs
  refine ⟨N.P.Ring, inferInstance, inferInstance, inferInstance, RingHom.ker N.φ.toRingHom,
    RingHom.ker_isPrime _, ?_, ?_⟩
  · rw [RingHom.comap_ker]
    change RingHom.ker ((N.φ : N.P.Ring →+* Ω).comp (algebraMap A N.P.Ring)) = 𝔭
    rw [AlgHom.comp_algebraMap, IsScalarTower.algebraMap_eq A 𝔭.ResidueField Ω,
      RingHom.ker_comp_of_injective _ (algebraMap 𝔭.ResidueField Ω).injective,
      Ideal.ker_algebraMap_residueField]
  · rw [← hfac, Functor.map_comp, Functor.map_comp, Hmap_comp_apply, hk, map_zero]

/-- Killability transfers along isomorphisms over `Spec ℂ`. -/
lemma killable_of_iso {Z Z' : Over SpecC} (e : Z' ≅ Z) {n : ℕ}
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z')) n)
    (hc : Killable p Z n (Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map e.inv)) n c)) :
    Killable p Z' n c := by
  obtain ⟨W, g, het, hsurj, hk⟩ := hc
  have : IsIso e.inv.left := (Over.forget _).map_isIso e.inv
  refine ⟨W, g ≫ e.inv, ?_, ?_, ?_⟩
  · rw [Over.comp_left]; have := het; infer_instance
  · rw [Over.comp_left]; have := hsurj; infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Hmap_comp_apply, hk]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
