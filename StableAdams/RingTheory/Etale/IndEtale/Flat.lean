module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
public import StableAdams.RingTheory.Henselian.StrictHenselization.Basic
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Etale.IndEtale.FilteredColimit
import StableAdams.RingTheory.Etale.IndEtale.Domain
import StableAdams.AlgebraicGeometry.Limits.FilteredColimitDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Flatness of ind-étale algebras; the strict henselization is ind-étale

* `flat_of_isIndEtale`: a filtered colimit of étale `A`-algebras (`StableAdams.EtaleHomotopyType.IsIndEtale`)
  is flat (equational criterion: relations descend to a stage and become trivial there).
* `isIndEtale_sh`: `Sh A Ω` is ind-étale over `A` in the colimit form (its own
  standard-étale neighbourhood diagram, with the identity presentation).
* `isDomain_sh`: for a normal domain `A`, `Sh A Ω` is a domain (local, flat, ind-étale).
-/

namespace StableAdams.HenselianJoin

open CategoryTheory CategoryTheory.Limits StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.StrictHenselization
open scoped TensorProduct

universe u

/-- **Filtered colimits of étale algebras are flat.** -/
theorem flat_of_isIndEtale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : StableAdams.EtaleHomotopyType.IsIndEtale A B) : Module.Flat A B := by
  classical
  obtain ⟨J, hJ₁, hJ₂, F, α, e, hαe, hαc, hαB⟩ := h
  let _ := hJ₁
  have := hJ₂
  -- the stage maps to `B`
  let θ : ∀ j, F.obj j →+* B := fun j => (colimit.ι F j ≫ e.hom).hom
  have hθa : ∀ j a, θ j ((α j).hom a) = algebraMap A B a := fun j a => by
    have := congrArg (fun g => g.hom a) (hαB j)
    simp only [CommRingCat.hom_ofHom] at this
    exact this
  have hθmap : ∀ {j k} (g : j ⟶ k) x, θ k ((F.map g).hom x) = θ j x := fun g x => by
    change e.hom.hom ((colimit.ι F _).hom _) = e.hom.hom ((colimit.ι F _).hom _)
    rw [ColimitDescent.ιc_map F g x]
  have hαmap : ∀ {j k} (g : j ⟶ k) a, (F.map g).hom ((α j).hom a) = (α k).hom a := fun g a => by
    have := congrArg (fun φ => φ.hom a) (hαc g)
    exact this
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hfx => ?_
  obtain ⟨j, y, hy⟩ := ColimitDescent.exists_stage_fun F (fun i : Fin l => e.inv.hom (x i))
  have hxy : ∀ i, θ j (y i) = x i := fun i => by
    change e.hom.hom ((colimit.ι F j).hom (y i)) = x i
    rw [show (colimit.ι F j).hom (y i) = e.inv.hom (x i) from hy i, ← CommRingCat.comp_apply,
      e.inv_hom_id]; rfl
  -- the relation at stage `j`
  set z : F.obj j := ∑ i, (α j).hom (f i) * y i
  have hz : θ j z = 0 := by
    simp only [z, map_sum, map_mul, hθa, hxy]
    simpa [Algebra.smul_def] using hfx
  have hz' : ColimitDescent.ιc F j z = ColimitDescent.ιc F j 0 := by
    rw [map_zero]
    have : e.hom.hom (ColimitDescent.ιc F j z) = 0 := hz
    have h2 := congrArg e.inv.hom this
    rw [← CommRingCat.comp_apply, e.hom_inv_id, map_zero] at h2
    exact h2
  obtain ⟨k, g, hg⟩ := ColimitDescent.exists_eq_of_eq F hz'
  letI : Algebra A (F.obj k) := (α k).hom.toAlgebra
  have hk : Algebra.Etale A (F.obj k) := hαe k
  have hkf : Module.Flat A (F.obj k) := @Algebra.Smooth.flat A (F.obj k) _ _ _ inferInstance
  let y' : Fin l → F.obj k := fun i => (F.map g).hom (y i)
  have hrel : ∑ i, f i • y' i = 0 := by
    have := hg
    simp only [z, map_sum, map_mul, hαmap, map_zero] at this
    rw [Finset.sum_congr rfl fun i _ => Algebra.smul_def (f i) (y' i)]
    exact this
  obtain ⟨k', a, w, hyw, ha⟩ := @Module.Flat.isTrivialRelation_of_sum_smul_eq_zero A (F.obj k) _ _ _ hkf _ _ _ _ hrel
  refine ⟨k', a, fun j' => θ k (w j'), fun i => ?_, ha⟩
  rw [← hxy i, ← hθmap g, show (F.map g).hom (y i) = y' i from rfl, hyw i, map_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  congr 1
  exact hθa k (a i j')

/-- Torsion-freeness of flat algebras over a domain. -/
theorem torsionFree_of_flat {R B : Type*} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [Module.Flat R B] (r : R) (hr : r ≠ 0) (b : B) (h : algebraMap R B r * b = 0) : b = 0 := by
  have : r • b = 0 := by rw [Algebra.smul_def, h]
  exact (smul_eq_zero.1 this).resolve_left hr

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω]

/-- **The strict henselization is ind-étale** (colimit form). -/
theorem isIndEtale_sh : StableAdams.EtaleHomotopyType.IsIndEtale A (Sh A Ω) := by
  refine ⟨PtNbhd A Ω, inferInstance, inferInstance, diagram A Ω,
    fun N => CommRingCat.ofHom (algebraMap A N.P.Ring), Iso.refl _, fun N => ?_, fun f => ?_,
    fun N => ?_⟩
  · change (algebraMap A N.P.Ring).Etale
    exact RingHom.etale_algebraMap.2 inferInstance
  · ext a
    exact f.u.commutes a
  · ext a
    exact (algebraMap_eq N a).symm

instance flat_sh : Module.Flat A (Sh A Ω) := flat_of_isIndEtale (isIndEtale_sh A Ω)

/-- The strict henselization of a normal domain is a domain. -/
theorem isDomain_sh [IsDomain A] [IsIntegrallyClosed A] : IsDomain (Sh A Ω) :=
  isDomain_of_isIndEtale (isIndEtale_of_colimit (isIndEtale_sh A Ω))
    (fun e he => by
      rcases IsLocalRing.isUnit_or_isUnit_one_sub_self e with h | h
      · right; exact (IsIdempotentElem.iff_eq_one_of_isUnit h).1 he
      · left
        have := (IsIdempotentElem.iff_eq_one_of_isUnit h).1 he.one_sub
        rw [sub_eq_self] at this; exact this)
    (torsionFree_of_flat (R := A))

end StableAdams.HenselianJoin
