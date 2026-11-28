/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized homotopy groups of filtered colimits of Kan pointed simplicial sets

For a small filtered category `J` and `D : J ⥤ PtSSet` with Kan values, every class of
`π_r |colim D|` comes from a stage (`gen_stage_rep`), and two classes at a stage with equal images
agree at a later stage (`gen_stage_eq`). This is the arbitrary-filtered form of the sequential
`StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.exists_stage_rep`, `exists_stage_eq`: the canonical simplicial theorem
`StableAdams.GammaSpaceHomotopyTheory.KanCx.isColimit_πCocone` (filtered colimits commute with simplicial homotopy groups of Kan
complexes) is transported along the comparison `colim (D ⋙ toSSet) ≅ toSSet (colim D)` and the
natural simplicial–cubical bijection `StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.psi`.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

namespace StableAdams.PLocalPicardGroup.LocalSphere

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.KanCx

variable {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ PtSSet.{0})
  [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))]

instance genKan_comp (j : J) : SSet.KanComplex ((D ⋙ toSSet).obj j) :=
  inferInstanceAs (SSet.KanComplex (toSSet.obj (D.obj j)))

/-- The comparison `colim (D ⋙ toSSet) ⟶ toSSet (colim D)`. -/
abbrev genPost : colimit (D ⋙ toSSet) ⟶ toSSet.obj (colimit D) := colimit.post D toSSet

instance : IsIso (genPost D) := inferInstance

instance genKan_colim : SSet.KanComplex (toSSet.obj (colimit D)) :=
  StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (asIso (genPost D))

omit [IsFiltered J] [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))] in
lemma genHx : ∀ ⦃j k : J⦄ (u : j ⟶ k),
    ((D ⋙ toSSet).map u).app _ (pt0 (D.obj j)) = pt0 (D.obj k) :=
  fun _ _ u => pt0_naturality (D.map u)

omit [∀ j, SSet.KanComplex (toSSet.obj (D.obj j))] in
lemma genPost_xInf :
    (genPost D).app _ (xInf (D ⋙ toSSet) (fun j => pt0 (D.obj j))) = pt0 (colimit D) := by
  unfold xInf
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, colimit.ι_post]
  exact pt0_naturality _

lemma mapπ_genPost_bijective (r : ℕ) :
    Function.Bijective (mapπ (n := r) (genPost D) (genPost_xInf D)) := by
  have hb : ((inv (genPost D)).app _ (pt0 (colimit D))) = xInf (D ⋙ toSSet) (fun j => pt0 (D.obj j)) := by
    rw [← genPost_xInf D, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, IsIso.hom_inv_id]; rfl
  have hl : ∀ c, mapπ (inv (genPost D)) hb (mapπ (n := r) (genPost D) (genPost_xInf D) c) = c := by
    intro c
    rw [mapπ_comp, mapπ_congr r (IsIso.hom_inv_id (genPost D)) _ rfl, mapπ_id]
  refine ⟨fun a b h => ?_, fun a => ?_⟩
  · have := congrArg (mapπ (inv (genPost D)) hb) h
    rwa [hl, hl] at this
  · refine ⟨mapπ (inv (genPost D)) hb a, ?_⟩
    rw [mapπ_comp, mapπ_congr r (IsIso.inv_hom_id (genPost D)) _ rfl, mapπ_id]

lemma mapπ_ι_eq (r : ℕ) (j : J) (c : π (toSSet.obj (D.obj j)) r (pt0 (D.obj j))) :
    mapπ (toSSet.map (colimit.ι D j)) (pt0_naturality _) c =
      mapπ (genPost D) (genPost_xInf D) (mapπ (colimit.ι (D ⋙ toSSet) j)
        (ι_x_eq (D ⋙ toSSet) (fun j => pt0 (D.obj j)) (genHx D) _) c) := by
  rw [mapπ_comp]
  exact mapπ_congr r (colimit.ι_post D toSSet j).symm _ _ c

/-- **Cubical stage representatives** for `π_r |colim D|`, `D` filtered. -/
theorem gen_stage_rep (r : ℕ) (y : hπ r (rp (colimit D))) :
    ∃ (j : J) (z : hπ r (rp (D.obj j))), hπMap r (rmap (colimit.ι D j)) z = y := by
  obtain ⟨a, rfl⟩ := (psi_bijective r (colimit D)).2 y
  obtain ⟨a', rfl⟩ := (mapπ_genPost_bijective D r).2 a
  obtain ⟨j, b, hb'⟩ := Types.jointly_surjective_of_isColimit
    (isColimit_πCocone (D ⋙ toSSet) (fun j => pt0 (D.obj j)) (genHx D) r) a'
  let b0 : π (toSSet.obj (D.obj j)) r (pt0 (D.obj j)) := b
  refine ⟨j, psi r _ b0, ?_⟩
  rw [← psi_natural, mapπ_ι_eq, ← hb']
  rfl

/-- **Cubical later-stage equality** for `π_r |colim D|`, `D` filtered. -/
theorem gen_stage_eq (r : ℕ) {j : J} (z z' : hπ r (rp (D.obj j)))
    (h : hπMap r (rmap (colimit.ι D j)) z = hπMap r (rmap (colimit.ι D j)) z') :
    ∃ (k : J) (u : j ⟶ k), hπMap r (rmap (D.map u)) z = hπMap r (rmap (D.map u)) z' := by
  obtain ⟨b, rfl⟩ := (psi_bijective r (D.obj j)).2 z
  obtain ⟨b', rfl⟩ := (psi_bijective r (D.obj j)).2 z'
  rw [← psi_natural, ← psi_natural] at h
  have h1 := (psi_bijective r _).1 h
  rw [mapπ_ι_eq, mapπ_ι_eq] at h1
  have h2 := (mapπ_genPost_bijective D r).1 h1
  obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimit_πCocone (D ⋙ toSSet) (fun j => pt0 (D.obj j)) (genHx D) r) b b').1 h2
  refine ⟨k, u, ?_⟩
  rw [← psi_natural, ← psi_natural]
  exact congrArg (psi r _) hu

end StableAdams.PLocalPicardGroup.LocalSphere
