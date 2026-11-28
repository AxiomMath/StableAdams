module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
public import StableAdams.RingTheory.Henselian.Join.TensorProduct.FiniteFamily
import Mathlib.CategoryTheory.Limits.Filtered
import StableAdams.AlgebraicGeometry.Limits.FilteredColimitDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ind-étale algebras: from the filtered-colimit form to the finite-subset form

* `isIndEtale_of_colimit`: the filtered-colimit predicate `StableAdams.EtaleHomotopyType.IsIndEtale`
  implies the finite-subset image predicate `StableAdams.HenselianJoin.IsIndEtale`.
-/

namespace StableAdams.HenselianJoin

open Polynomial CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u

/-- **Bridge**: colimit-form ind-étale ⇒ finite-subset image form. -/
theorem isIndEtale_of_colimit {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : StableAdams.EtaleHomotopyType.IsIndEtale A B) : StableAdams.HenselianJoin.IsIndEtale A B := by
  classical
  obtain ⟨J, hJ₁, hJ₂, F, α, e, hαe, hαc, hαB⟩ := h
  let _ := hJ₁
  have := hJ₂
  intro s
  obtain ⟨j, y, hy⟩ := StableAdams.EtaleHomotopyType.ColimitDescent.exists_stage_fun F
    (fun b : s => e.inv.hom (b : B))
  letI : Algebra A (F.obj j) := (α j).hom.toAlgebra
  have hE : Algebra.Etale A (F.obj j) := hαe j
  let θ : F.obj j →ₐ[A] B :=
    { (colimit.ι F j ≫ e.hom).hom with
      commutes' := fun a => by
        have := congrArg (fun g => g.hom a) (hαB j)
        simp only [CommRingCat.comp_apply, CommRingCat.hom_ofHom] at this
        exact this }
  refine ⟨F.obj j, inferInstance, inferInstance, hE, θ, fun b hb => ⟨y ⟨b, hb⟩, ?_⟩⟩
  change e.hom.hom ((colimit.ι F j).hom (y ⟨b, hb⟩)) = b
  have := hy ⟨b, hb⟩
  change (colimit.ι F j).hom (y ⟨b, hb⟩) = e.inv.hom b at this
  rw [this, ← CommRingCat.comp_apply, e.inv_hom_id]; rfl

end StableAdams.HenselianJoin
