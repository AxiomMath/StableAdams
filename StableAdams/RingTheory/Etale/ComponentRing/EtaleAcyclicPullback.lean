module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.FiberProduct
public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import StableAdams.AlgebraicGeometry.Limits.AffineProEtalePullback
import StableAdams.AlgebraicGeometry.Morphisms.WidePullbackAffine
import StableAdams.RingTheory.Etale.ComponentRing.EtaleAcyclicTensor
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From the algebraic joins theorem (Hübner–Schmidt 6.4) to `HS710` and the Artin splitting

* `exists_indEtale_of_isAffineProEtale`: an affine pro-étale scheme over an affine `Y` is
  `Spec B` for an ind-étale `Γ(Y, ⊤)`-algebra `B`, compatibly with the structure maps.
* `isEtaleAcyclic_pullback_of_HS64`: Hübner–Schmidt 7.10 for two factors at the scheme level. The
  fibre product over `Spec Γ(Y, ⊤)` is `Spec (B₁ ⊗ B₂)` (Mathlib's `pullbackSpecIso`), and the
  ring form `isEtaleAcyclic_tensor_of_HS64` applies.
* **`hs710_of_HS64 : HS64 → HS710`**: induction on the number of factors. It splits off the last
  factor (`wpSuccIso`) and keeps the partial products affine pro-étale
  (`isAffineProEtale_pullback`).
* **`artinCechSplitting_of_finiteAffine_of_HS64`**: the displayed Artin Čech splitting,
  conditional only on `HS64`, with the exact hypotheses of `artinCechSplitting_of_finiteAffine`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace StableAdams.EtaleHomotopyType

/-- **Affine pro-étale schemes over an affine base are spectra of ind-étale algebras.** -/
theorem exists_indEtale_of_isAffineProEtale {Y T : Scheme.{u}} [IsAffine Y] {t : T ⟶ Y}
    (ht : IsAffineProEtale t) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra Γ(Y, ⊤) B) (e : T ≅ Spec (.of B)),
      IsIndEtale Γ(Y, ⊤) B ∧
        e.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(Y, ⊤) B)) = t ≫ Y.isoSpec.hom := by
  obtain ⟨J, hJ₁, hJ₂, F, τ, e, hτe, hτc, hte⟩ := ht
  let := hJ₁
  have := hJ₂
  let α : ∀ j, CommRingCat.of Γ(Y, ⊤) ⟶ F.obj j := fun j => Spec.preimage (τ j ≫ Y.isoSpec.hom)
  have hα : ∀ j, Spec.map (α j) = τ j ≫ Y.isoSpec.hom := fun j => Spec.map_preimage _
  have hαc : ∀ {i j} (f : i ⟶ j), α i ≫ F.map f = α j := fun {i j} f => Spec.map_injective (by
    rw [Spec.map_comp, hα, hα, ← Category.assoc, hτc])
  let j₀ : J := IsFiltered.nonempty.some
  let φ : CommRingCat.of Γ(Y, ⊤) ⟶ colimit F := α j₀ ≫ colimit.ι F j₀
  have hφ : ∀ j, α j ≫ colimit.ι F j = φ := fun j => by
    obtain ⟨k, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs j j₀
    have h1 : α j ≫ colimit.ι F j = α k ≫ colimit.ι F k := by
      rw [← colimit.w F f, ← Category.assoc, hαc f]
    have h2 : φ = α k ≫ colimit.ι F k := by
      change α j₀ ≫ colimit.ι F j₀ = _
      rw [← colimit.w F g, ← Category.assoc, hαc g]
    rw [h1, h2]
  let : Algebra Γ(Y, ⊤) (colimit F : CommRingCat.{u}) := φ.hom.toAlgebra
  have hφ' : CommRingCat.ofHom (algebraMap Γ(Y, ⊤) (colimit F : CommRingCat.{u})) = φ := rfl
  refine ⟨(colimit F : CommRingCat.{u}), inferInstance, inferInstance, e,
    ⟨J, hJ₁, hJ₂, F, α, Iso.refl _, fun j => ?_, hαc, fun j => ?_⟩, ?_⟩
  · have : Etale (τ j) := hτe j
    have : Etale (Spec.map (α j)) := by rw [hα]; infer_instance
    exact HasRingHomProperty.Spec_iff.mp this
  · rw [Iso.refl_hom, Category.comp_id, hφ, hφ']
  · rw [hφ', Spec.map_comp, hα, ← hte j₀]
    simp only [Category.assoc]

/-- **Hübner–Schmidt, Thm. 7.10, two factors, from Thm. 6.4.** -/
theorem isEtaleAcyclic_pullback_of_HS64 (hHS : HS64.{u}) {Y T₁ T₂ : Scheme.{u}} [IsAffine Y]
    {t₁ : T₁ ⟶ Y} {t₂ : T₂ ⟶ Y} (h₁ : IsAffineProEtale t₁) (h₂ : IsAffineProEtale t₂)
    (a₁ : IsEtaleAcyclic T₁) (a₂ : IsEtaleAcyclic T₂) : IsEtaleAcyclic (pullback t₁ t₂) := by
  obtain ⟨B₁, _, _, e₁, i₁, he₁⟩ := exists_indEtale_of_isAffineProEtale h₁
  obtain ⟨B₂, _, _, e₂, i₂, he₂⟩ := exists_indEtale_of_isAffineProEtale h₂
  let g₁ : Spec (.of B₁) ⟶ Spec (.of Γ(Y, ⊤)) := Spec.map (CommRingCat.ofHom (algebraMap _ B₁))
  let g₂ : Spec (.of B₂) ⟶ Spec (.of Γ(Y, ⊤)) := Spec.map (CommRingCat.ofHom (algebraMap _ B₂))
  let ιY : Y ⟶ Spec (.of Γ(Y, ⊤)) := Y.isoSpec.hom
  have : IsIso ιY := inferInstanceAs (IsIso Y.isoSpec.hom)
  let f : pullback t₁ t₂ ⟶ pullback g₁ g₂ :=
    pullback.map t₁ t₂ g₁ g₂ e₁.hom e₂.hom ιY he₁.symm he₂.symm
  have : IsIso f := by dsimp only [f]; infer_instance
  have hR := isEtaleAcyclic_tensor_of_HS64 hHS i₁ i₂ (a₁.of_iso e₁.symm) (a₂.of_iso e₂.symm)
  exact hR.of_iso (asIso f ≪≫ pullbackSpecIso Γ(Y, ⊤) B₁ B₂)

/-- The two-sided induction behind `hs710_of_HS64`: the wide pullback is acyclic, and affine
pro-étale over the base. -/
theorem hs710_aux (hHS : HS64.{u}) (Y : Scheme.{u}) [IsAffine Y] :
    ∀ (n : ℕ) (T : Fin (n + 1) → Scheme.{u}) (t : ∀ i, T i ⟶ Y),
      (∀ i, IsAffineProEtale (t i)) → (∀ i, IsEtaleAcyclic (T i)) →
        IsEtaleAcyclic (widePullback Y T t) ∧ IsAffineProEtale (WidePullback.base t)
  | 0, T, t, hp, ha => by
    refine ⟨(ha 0).of_iso (wpZeroIso T t), ?_⟩
    have : WidePullback.base t = (wpZeroIso T t).hom ≫ t 0 := (WidePullback.π_arrow t 0).symm
    rw [this]
    exact isAffineProEtale_iso_comp (hp 0) _
  | n + 1, T, t, hp, ha => by
    obtain ⟨ha', hp'⟩ := hs710_aux hHS Y n (fun i => T i.castSucc) (fun i => t i.castSucc)
      (fun i => hp _) (fun i => ha _)
    have hpb := isEtaleAcyclic_pullback_of_HS64 hHS hp' (hp (Fin.last _)) ha' (ha _)
    refine ⟨hpb.of_iso (wpSuccIso n T t), ?_⟩
    have hb : WidePullback.base t =
        (wpSuccIso n T t).hom ≫ pullback.fst _ _ ≫ WidePullback.base _ := by
      change _ = pullback.lift _ _ _ ≫ _ ≫ _
      rw [pullback.lift_fst_assoc, WidePullback.lift_base]
    rw [hb]
    exact isAffineProEtale_iso_comp (isAffineProEtale_pullback hp' (hp _)) _

/-- **`HS64 → HS710`**: Hübner–Schmidt deduce Thm. 7.10 from Thm. 6.4 (and Prop. 7.9). -/
theorem hs710_of_HS64 (hHS : HS64.{u}) : HS710.{u} :=
  fun Y _ n T t hp ha => (hs710_aux hHS Y n T t hp ha).1

/-- **The displayed Artin Čech splitting, conditional only on `HS64`.** -/
theorem artinCechSplitting_of_finiteAffine_of_HS64 (hHS : HS64.{u}) {X : Scheme.{u}}
    [CompactSpace X] (hX : ∀ s : Finset X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ x ∈ s, x ∈ U) :
    ArtinCechSplitting X :=
  artinCechSplitting_of_finiteAffine_of_HS710 (hs710_of_HS64 hHS) hX

end StableAdams.EtaleHomotopyType
