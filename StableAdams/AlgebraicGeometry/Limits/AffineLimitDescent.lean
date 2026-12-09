module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Basic
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.QuasiAffine
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite-stage descent from affine filtered limits

Let `F : J ⥤ CommRingCat` be a filtered diagram with colimit `c`, so that `Spec c.pt` is the
cofiltered limit of the affine schemes `Spec (F j)` (EGA IV 8).

* `exists_stage_of_finitePresentation`: a ring map `S ⟶ c.pt` under `F j`, with `S` finitely
  presented over `F j`, factors through some `F k` (from Mathlib's
  `RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit`, applied to the diagram under `j`).
* `exists_stage_hom_affine`: maps from `Spec c.pt` into an affine scheme locally of finite
  presentation over `Spec (F j)` descend to a finite stage, compatibly.
* **`exists_stage_hom`**: if `Spec c.pt` is étale acyclic, maps from it into ANY scheme `V` locally
  of finite presentation over ANY scheme `Y`, over a map `Spec (F j) ⟶ Y`, descend to a finite stage.
  No affineness, quasi-compactness or separatedness is assumed of `V` or `Y`: the image of the
  quasi-compact source is covered by finitely many affine opens, and acyclicity lifts the map to
  their coproduct.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace FiniteStage

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommRingCat.{u}) {c : Cocone F}
  (hc : IsColimit c)

/-- The structure maps `F j ⟶ F k` as a cone over the diagram under `j`. -/
def α (j : J) : (Functor.const (Under j)).obj (F.obj j) ⟶ Under.forget j ⋙ F where
  app X := F.map X.hom
  naturality X Y f := by
    change 𝟙 _ ≫ F.map Y.hom = F.map X.hom ≫ F.map f.right
    rw [Category.id_comp, ← F.map_comp, Under.w f]

include hc in
/-- **Finitely presented maps into a filtered colimit factor through a stage.** -/
theorem exists_stage_of_finitePresentation (j : J) {S : CommRingCat.{u}} (f : F.obj j ⟶ S)
    (hf : f.hom.FinitePresentation) (g : S ⟶ c.pt) (hg : f ≫ g = c.ι.app j) :
    ∃ (k : J) (h : j ⟶ k) (g' : S ⟶ F.obj k), f ≫ g' = F.map h ∧ g = g' ≫ c.ι.app k := by
  have hc' := (Functor.Final.isColimitWhiskerEquiv (Under.forget j) c).symm hc
  obtain ⟨X, g', h₁, h₂⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit (F.obj j)
    (Under.forget j ⋙ F) (α F j) f (c.whisker (Under.forget j)) hc' hf g (fun X => by
      change f ≫ g = F.map X.hom ≫ c.ι.app X.right
      rw [hg, c.w])
  exact ⟨X.right, X.hom, g', h₁, h₂⟩

include hc in
/-- **Descent of maps into affine schemes of finite presentation.** -/
theorem exists_stage_hom_affine (j : J) {W : Scheme.{u}} [IsAffine W] (w : W ⟶ Spec (F.obj j))
    [LocallyOfFinitePresentation w] (g : Spec c.pt ⟶ W) (hg : g ≫ w = Spec.map (c.ι.app j)) :
    ∃ (k : J) (h : j ⟶ k) (g' : Spec (F.obj k) ⟶ W),
      g' ≫ w = Spec.map (F.map h) ∧ Spec.map (c.ι.app k) ≫ g' = g := by
  let e := W.isoSpec
  let φ : F.obj j ⟶ Γ(W, ⊤) := Spec.preimage (e.inv ≫ w)
  have hφ : Spec.map φ = e.inv ≫ w := Spec.map_preimage _
  have hφfp : φ.hom.FinitePresentation := by
    have : LocallyOfFinitePresentation (Spec.map φ) := by rw [hφ]; infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  let ψ : Γ(W, ⊤) ⟶ c.pt := Spec.preimage (g ≫ e.hom)
  have hψ : Spec.map ψ = g ≫ e.hom := Spec.map_preimage _
  have hcomp : φ ≫ ψ = c.ι.app j := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, hφ, Category.assoc, e.hom_inv_id_assoc, hg]
  obtain ⟨k, h, g', h₁, h₂⟩ := exists_stage_of_finitePresentation F hc j φ hφfp ψ hcomp
  refine ⟨k, h, Spec.map g' ≫ e.inv, ?_, ?_⟩
  · rw [Category.assoc, ← hφ, ← Spec.map_comp, h₁]
  · rw [← Category.assoc, ← Spec.map_comp, ← h₂, hψ, Category.assoc, e.hom_inv_id,
      Category.comp_id]

include hc in
/-- **Finite-stage descent of maps from an acyclic affine limit.** Let `Spec c.pt` be étale
acyclic, `t : Spec (F j) ⟶ Y` any map, and `q : V ⟶ Y` locally of finite presentation (`V`, `Y`
arbitrary). A map `g : Spec c.pt ⟶ V` over `t` comes from a map `Spec (F k) ⟶ V` over `t` at a
finite stage `k`. -/
theorem exists_stage_hom (hT : IsEtaleAcyclic (Spec c.pt)) (j : J) {Y V : Scheme.{u}}
    (t : Spec (F.obj j) ⟶ Y) (q : V ⟶ Y) [LocallyOfFinitePresentation q] (g : Spec c.pt ⟶ V)
    (hg : g ≫ q = Spec.map (c.ι.app j) ≫ t) :
    ∃ (k : J) (h : j ⟶ k) (g' : Spec (F.obj k) ⟶ V),
      g' ≫ q = Spec.map (F.map h) ≫ t ∧ Spec.map (c.ι.app k) ≫ g' = g := by
  let g₁ : Spec c.pt ⟶ pullback q t := pullback.lift g (Spec.map (c.ι.app j)) hg
  obtain ⟨W, _, w, _, g₂, hg₂⟩ := hT.exists_affine_factor g₁
  have : LocallyOfFinitePresentation (w ≫ pullback.snd q t) := inferInstance
  obtain ⟨k, h, g₃, h₁, h₂⟩ := exists_stage_hom_affine F hc j (w ≫ pullback.snd q t) g₂
    (by rw [← Category.assoc, hg₂, pullback.lift_snd])
  refine ⟨k, h, g₃ ≫ w ≫ pullback.fst q t, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc g₃, ← Category.assoc,
      Category.assoc g₃, h₁]
  · rw [← Category.assoc, ← Category.assoc, h₂, hg₂, pullback.lift_fst]

end FiniteStage

end StableAdams.EtaleHomotopyType
