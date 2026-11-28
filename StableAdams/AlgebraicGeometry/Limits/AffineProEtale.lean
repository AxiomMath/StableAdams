module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.AffineProEtale
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Morphisms.CechTerm
import StableAdams.AlgebraicGeometry.Limits.FilteredColimitDescent
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Affine pro-étale schemes from scheme-level limits

`isAffineProEtale_of_isLimit`: a cofiltered limit (in `Scheme`) of affine schemes, étale over `Y`
compatibly, with affine limit point, is an affine pro-étale `Y`-scheme in the ring-presented sense of
`IsAffineProEtale`. The ring diagram is `Γ` of the stages. It is filtered, and its colimit is `Γ` of
the limit by Mathlib's `nonempty_isColimit_Γ_mapCocone`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.EtaleHomotopyType

/-- **Affine pro-étale from a cofiltered limit of affine étale schemes.** -/
theorem isAffineProEtale_of_isLimit {I : Type u} [SmallCategory I] [IsCofiltered I]
    {D : I ⥤ Scheme.{u}} [hDa : ∀ i, IsAffine (D.obj i)] {Y : Scheme.{u}}
    (τ : D ⟶ (Functor.const I).obj Y) [hτ : ∀ i, Etale (τ.app i)] {c : Cone D} (hc : IsLimit c)
    [IsAffine c.pt] {T : Scheme.{u}} (e : T ≅ c.pt) {t : T ⟶ Y}
    (ht : ∀ i, e.hom ≫ c.π.app i ≫ τ.app i = t) : IsAffineProEtale t := by
  haveI : ∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f) := fun _ => isAffineHom_of_isAffine _
  let F : Iᵒᵖ ⥤ CommRingCat.{u} := D.op ⋙ Scheme.Γ
  have hΓ : IsColimit (Scheme.Γ.mapCocone c.op) :=
    (nonempty_isColimit_Γ_mapCocone D c hc).some
  let φ : colimit F ≅ Γ(c.pt, ⊤) :=
    (colimit.isColimit F).coconePointUniqueUpToIso hΓ
  have hφ : ∀ j : Iᵒᵖ, colimit.ι F j ≫ φ.hom = (c.π.app j.unop).appTop := fun j =>
    (colimit.isColimit F).comp_coconePointUniqueUpToIso_hom hΓ j
  let τ' : ∀ j : Iᵒᵖ, Spec (F.obj j) ⟶ Y := fun j => (D.obj j.unop).isoSpec.inv ≫ τ.app j.unop
  refine ⟨Iᵒᵖ, inferInstance, inferInstance, F, τ',
    e ≪≫ c.pt.isoSpec ≪≫ asIso (Spec.map φ.hom), fun j => by
      haveI := hτ j.unop
      haveI : IsOpenImmersion (D.obj j.unop).isoSpec.inv := inferInstance
      exact (inferInstance : Etale ((D.obj j.unop).isoSpec.inv ≫ τ.app j.unop)),
      fun {i j} f => ?_, fun j => ?_⟩
  · change Spec.map (D.map f.unop).appTop ≫ (D.obj i.unop).isoSpec.inv ≫ τ.app i.unop =
      (D.obj j.unop).isoSpec.inv ≫ τ.app j.unop
    rw [Scheme.isoSpec_inv_naturality_assoc]
    have := τ.naturality f.unop
    simp only [Functor.const_obj_map] at this
    rw [this]
    exact congrArg ((D.obj j.unop).isoSpec.inv ≫ ·) (Category.comp_id _)
  · change (e.hom ≫ c.pt.isoSpec.hom ≫ Spec.map φ.hom) ≫ Spec.map (colimit.ι F j) ≫
      (D.obj j.unop).isoSpec.inv ≫ τ.app j.unop = t
    rw [Category.assoc, Category.assoc, ← Spec.map_comp_assoc, hφ]
    erw [@Scheme.isoSpec_hom_naturality_assoc c.pt (D.obj j.unop) _ (hDa j.unop) (c.π.app j.unop)]
    exact (congrArg (fun h => e.hom ≫ c.π.app j.unop ≫ h)
      (Iso.hom_inv_id_assoc (D.obj j.unop).isoSpec (τ.app j.unop))).trans (ht j.unop)

/-! ### Restriction to a clopen piece over an affine open -/

section restrict

variable {X : Scheme.{u}}

set_option maxHeartbeats 1000000 in
/-- **Clopen pieces of affine pro-étale schemes over affine opens are affine pro-étale.** -/
theorem isAffineProEtale_restrict [X.IsSeparated] {T : Scheme.{u}} {t : T ⟶ X}
    (ht : IsAffineProEtale t) (C : T.Opens) (hC : IsClosed (C : Set T)) {V : X.Opens}
    (hV : IsAffineOpen V) (g : C.toScheme ⟶ V.toScheme) (hg : g ≫ V.ι = C.ι ≫ t) :
    IsAffineProEtale g := by
  classical
  obtain ⟨J, hJ₁, hJ₂, F, τ, e, hτe, hτc, hte⟩ := ht
  letI := hJ₁
  haveI := hJ₂
  let D : Jᵒᵖ ⥤ Scheme.{u} := F.op ⋙ Scheme.Spec
  let c : Cone D := Scheme.Spec.mapCone (colimit.cocone F).op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec (colimit.isColimit F).op
  -- `t` maps `C` into `V`
  have htCV : ∀ x : T, x ∈ C → t x ∈ V := fun x hx => by
    let x' : C.toScheme := ⟨x, hx⟩
    have h2 : V.ι (g x') = t x := by rw [← Scheme.Hom.comp_apply, hg]; rfl
    rw [← h2]; exact (g x').2
  -- the clopen as a basic open of an idempotent
  let C' : (Spec (colimit F)).Opens := e.inv ⁻¹ᵁ C
  have hC'cl : IsClopen (C' : Set (Spec (colimit F))) :=
    ⟨hC.preimage e.inv.continuous, C'.isOpen⟩
  obtain ⟨ε, hε, hεC⟩ := (PrimeSpectrum.isClopen_iff (R := (colimit F : CommRingCat.{u}))).mp hC'cl
  obtain ⟨j₀, y, hy⟩ := ColimitDescent.exists_stage F ε
  have hyy : ColimitDescent.ιc F j₀ (y * y) = ColimitDescent.ιc F j₀ y := by
    rw [map_mul, hy, hε.eq]
  obtain ⟨j₁, a, ha⟩ := ColimitDescent.exists_eq_of_eq F hyy
  let y₁ := (F.map a).hom y
  have hιy₁ : ColimitDescent.ιc F j₁ y₁ = ε := by rw [ColimitDescent.ιc_map, hy]
  have hy₁idem : y₁ * y₁ = y₁ := by
    change (F.map a).hom y * (F.map a).hom y = (F.map a).hom y
    rw [← map_mul]; exact ha
  haveI : ∀ j, IsAffineHom (τ j) := fun j => isAffineHom_of_isAffine_of_isSeparated (τ j)
  -- the stage open
  let U₁ : (Spec (F.obj j₁)).Opens := PrimeSpectrum.basicOpen y₁ ⊓ τ j₁ ⁻¹ᵁ V
  have hU₁ : IsAffineOpen U₁ := (IsAffineOpen.Spec_basicOpen y₁).inf (hV.preimage (τ j₁))
  have hτι : ∀ j, Spec.map (colimit.ι F j) ≫ τ j = e.inv ≫ t := fun j => by
    rw [← hte j, Iso.inv_hom_id_assoc]
  -- its preimage in the limit is `C'`
  have hpre : Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁ = C' := by
    ext x
    have hb : x ∈ Spec.map (colimit.ι F j₁) ⁻¹ᵁ PrimeSpectrum.basicOpen y₁ ↔ x ∈ C' := by
      change y₁ ∉ (PrimeSpectrum.comap (colimit.ι F j₁).hom x).asIdeal ↔ x ∈ (C' : Set _)
      rw [hεC]
      show ¬ ((colimit.ι F j₁).hom y₁ ∈ x.asIdeal) ↔ ¬ (ε ∈ x.asIdeal)
      rw [← hιy₁]
    constructor
    · rintro ⟨h1, -⟩; exact hb.mp h1
    · intro hx
      refine ⟨hb.mpr hx, ?_⟩
      change (Spec.map (colimit.ι F j₁) ≫ τ j₁) x ∈ V
      rw [hτι]
      exact htCV _ hx
  have hC'a : IsAffineOpen C' := by
    have : C' = PrimeSpectrum.basicOpen ε := TopologicalSpace.Opens.ext hεC
    rw [this]; exact IsAffineOpen.Spec_basicOpen ε
  -- the restricted diagram
  let D' := opensDiagram D (op j₁) U₁
  let c' := opensCone D c (op j₁) U₁
  have hc' : IsLimit c' := isLimitOpensCone D c hc (op j₁) U₁
  haveI hDa : ∀ k : Jᵒᵖ, IsAffine (D.obj k) := fun k => (inferInstance : IsAffine (Spec _))
  haveI hD'a : ∀ k : Over (op j₁), IsAffine (D'.obj k) := fun k =>
    haveI : IsAffineHom (D.map k.hom) := isAffineHom_of_isAffine _
    hU₁.preimage (D.map k.hom)
  haveI : IsAffine c'.pt := by
    change IsAffine (Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁).toScheme
    rw [hpre]; exact hC'a
  have hstage : ∀ k : Over (op j₁),
      Set.range ((D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop) ⊆ Set.range V.ι := by
    intro k
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    have hz : D.map k.hom z.1 ∈ U₁ := z.2
    have hcomp : D.map k.hom ≫ τ j₁ = τ k.left.unop := hτc k.hom.unop
    change (τ k.left.unop) z.1 ∈ V
    rw [← hcomp]
    exact hz.2
  let lf : ∀ k : Over (op j₁), D'.obj k ⟶ V.toScheme := fun k =>
    IsOpenImmersion.lift V.ι ((D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop) (hstage k)
  have hlf : ∀ k, lf k ≫ V.ι = (D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop := fun k =>
    IsOpenImmersion.lift_fac _ _ _
  let τ'' : D' ⟶ (Functor.const _).obj V.toScheme :=
    { app := lf
      naturality := fun k k' f => by
        rw [← cancel_mono V.ι, Category.assoc, hlf, Functor.const_obj_map]
        erw [Category.comp_id, hlf]
        change (D.map f.left).resLE _ _ _ ≫ (D.map k'.hom ⁻¹ᵁ U₁).ι ≫ τ k'.left.unop =
          (D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop
        rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
        congr 1
        exact hτc f.left.unop }
  haveI : ∀ k, Etale (τ''.app k) := fun k => by
    have h1 : Etale ((D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop) := by
      haveI := hτe k.left.unop
      haveI : IsOpenImmersion (D.map k.hom ⁻¹ᵁ U₁).ι := inferInstance
      infer_instance
    have : Etale (lf k ≫ V.ι) := by rw [hlf]; exact h1
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) (lf k) V.ι
      (inferInstance : Etale V.ι) this
  have himg : e.hom ''ᵁ C = Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁ := by
    rw [hpre]
    ext x
    change x ∈ e.hom '' (C : Set T) ↔ e.inv x ∈ C
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; exact hy
    · intro hx
      exact ⟨e.inv x, hx, by rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩
  let e'' : C.toScheme ≅ c'.pt := e.hom.isoImage C ≪≫ (Spec (colimit F)).isoOfEq himg
  have h2 : e''.hom ≫ (Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁).ι = C.ι ≫ e.hom := by
    change (e.hom.isoImage C).hom ≫ ((Spec (colimit F)).isoOfEq himg).hom ≫
      (Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁).ι = C.ι ≫ e.hom
    rw [Scheme.isoOfEq_hom_ι, Scheme.Hom.isoImage_hom_ι]
  refine isAffineProEtale_of_isLimit τ'' hc' e'' fun k => ?_
  have h1 : c'.π.app k ≫ (D.map k.hom ⁻¹ᵁ U₁).ι =
      (Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁).ι ≫ c.π.app k.left :=
    Scheme.Hom.resLE_comp_ι (c.π.app k.left) _
  rw [← cancel_mono V.ι, Category.assoc, Category.assoc]
  change e''.hom ≫ c'.π.app k ≫ lf k ≫ V.ι = g ≫ V.ι
  rw [hlf, hg]
  calc e''.hom ≫ c'.π.app k ≫ (D.map k.hom ⁻¹ᵁ U₁).ι ≫ τ k.left.unop
      = (e''.hom ≫ (c'.π.app k ≫ (D.map k.hom ⁻¹ᵁ U₁).ι)) ≫ τ k.left.unop := by
        rw [Category.assoc]
        exact congrArg (e''.hom ≫ ·) (Category.assoc _ _ _).symm
    _ = ((e''.hom ≫ (Spec.map (colimit.ι F j₁) ⁻¹ᵁ U₁).ι) ≫ c.π.app k.left) ≫ τ k.left.unop := by
        rw [h1]
        exact (Category.assoc _ _ _).trans ((congrArg (e''.hom ≫ ·) (Category.assoc _ _ _)).trans
          (Category.assoc _ _ _).symm)
    _ = C.ι ≫ t := by
        rw [h2, Category.assoc, Category.assoc]
        exact congrArg (C.ι ≫ ·) (hte k.left.unop)

end restrict

end StableAdams.EtaleHomotopyType
