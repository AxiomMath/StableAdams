module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Limits and colimits of spectra; latching maps

Limits and colimits of simplicial spectra are computed levelwise. For colimits the structure
map `Σ ∧ colim Eⱼ,ₙ → colim Eⱼ,ₙ₊₁` uses that `Σ ∧ -` preserves colimits; for limits the
structure map `Σ ∧ lim Eⱼ,ₙ → lim Eⱼ,ₙ₊₁` is induced by the universal property.

For `f : E ⟶ F` the latching object `Lₙ(f)` is the pushout of `σᴱₙ : Σ ∧ Eₙ → Eₙ₊₁` and
`Σ ∧ fₙ`, and the latching map `Lₙ(f) → Fₙ₊₁` is induced by `fₙ₊₁` and `σᶠₙ`; strict
cofibrations are the maps with `f₀` and all latching maps monomorphisms.
-/

open CategoryTheory Limits Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Spectrum

open PtSSet

/-- The level-`n` functor `Spectrum ⥤ PtSSet`. -/
@[simps]
def level (n : ℕ) : Spectrum.{u} ⥤ PtSSet.{u} where
  obj E := E.E n
  map f := f.f n

lemma smashMap_id_comp {A B C : PtSSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    smashMap (𝟙 ptCircle) f ≫ smashMap (𝟙 ptCircle) g = smashMap (𝟙 ptCircle) (f ≫ g) :=
  NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl

variable {J : Type*} [Category J]

/-! ### Colimits -/

section Colimits

variable (F : J ⥤ Spectrum.{u}) [HasColimitsOfShape J Pointed.{u}]

/-- `Σ ∧ colim_j Eⱼ,ₙ` is the colimit of `Σ ∧ Eⱼ,ₙ`. -/
noncomputable def smashColimitIsColimit (n : ℕ) :
    IsColimit ((smashLeft ptCircle).mapCocone (colimit.cocone (F ⋙ level n))) :=
  isColimitOfPreserves (smashLeft ptCircle) (colimit.isColimit _)

/-- The cocone `Σ ∧ Eⱼ,ₙ → Eⱼ,ₙ₊₁ → colim Eⱼ,ₙ₊₁`. -/
noncomputable def colimitσCocone (n : ℕ) : Cocone (F ⋙ level n ⋙ smashLeft ptCircle) where
  pt := colimit (F ⋙ level (n + 1))
  ι :=
    { app j := (F.obj j).σ n ≫ colimit.ι (F ⋙ level (n + 1)) j
      naturality j j' g := by
        have h := colimit.w (F ⋙ level (n + 1)) g
        change smashMap (𝟙 ptCircle) ((F.map g).f n) ≫ (F.obj j').σ n ≫
            colimit.ι (F ⋙ level (n + 1)) j' =
          ((F.obj j).σ n ≫ colimit.ι (F ⋙ level (n + 1)) j) ≫ 𝟙 _
        rw [Category.comp_id]; erw [← Category.assoc, ← (F.map g).comm n, Category.assoc]
        exact congrArg ((F.obj j).σ n ≫ ·) h }

/-- The levelwise colimit spectrum. -/
noncomputable def colimitSpectrum : Spectrum.{u} where
  E n := colimit (F ⋙ level n)
  σ n := (smashColimitIsColimit F n).desc (colimitσCocone F n)

lemma colimitSpectrum_E (n : ℕ) : (colimitSpectrum F).E n = colimit (F ⋙ level n) := rfl

lemma colimitSpectrum_ι_σ (n : ℕ) (j : J) :
    smashMap (𝟙 ptCircle) (colimit.ι (F ⋙ level n) j) ≫ (colimitSpectrum F).σ n =
      (F.obj j).σ n ≫ colimit.ι (F ⋙ level (n + 1)) j :=
  (smashColimitIsColimit F n).fac (colimitσCocone F n) j

/-- The levelwise colimit cocone of spectra. -/
noncomputable def colimitCocone : Cocone F where
  pt := colimitSpectrum F
  ι :=
    { app j := ⟨fun n => colimit.ι (F ⋙ level n) j, fun n =>
        (colimitSpectrum_ι_σ F n j).symm⟩
      naturality j j' g := hom_ext fun n => by
        change (F.map g).f n ≫ colimit.ι (F ⋙ level n) j' = colimit.ι (F ⋙ level n) j ≫ 𝟙 _
        rw [Category.comp_id]
        exact colimit.w (F ⋙ level n) g }

/-- The levelwise colimit cocone is a colimit. -/
noncomputable def colimitCoconeIsColimit : IsColimit (colimitCocone F) where
  desc s := ⟨fun n => colimit.desc (F ⋙ level n) ((level n).mapCocone s), fun n => by
    refine (smashColimitIsColimit F n).hom_ext fun j => ?_
    change smashMap (𝟙 ptCircle) (colimit.ι (F ⋙ level n) j) ≫ (colimitSpectrum F).σ n ≫
        colimit.desc (F ⋙ level (n + 1)) ((level (n + 1)).mapCocone s) =
      smashMap (𝟙 ptCircle) (colimit.ι (F ⋙ level n) j) ≫
        smashMap (𝟙 ptCircle) (colimit.desc (F ⋙ level n) ((level n).mapCocone s)) ≫ s.pt.σ n
    erw [← Category.assoc, colimitSpectrum_ι_σ, Category.assoc, colimit.ι_desc,
      ← Category.assoc, smashMap_id_comp, colimit.ι_desc]
    exact (s.ι.app j).comm n⟩
  fac s j := hom_ext fun n => colimit.ι_desc ((level n).mapCocone s) j
  uniq s m hm := hom_ext fun n => colimit.hom_ext fun j =>
    (congrArg (fun t => Hom.f t n) (hm j)).trans (colimit.ι_desc ((level n).mapCocone s) j).symm

instance hasColimit : HasColimit F := ⟨⟨⟨_, colimitCoconeIsColimit F⟩⟩⟩

/-- The level-`n` image of the levelwise colimit cocone is a colimit cocone. -/
noncomputable def levelColimitCoconeIsColimit (n : ℕ) :
    IsColimit ((level n).mapCocone (colimitCocone F)) :=
  colimit.isColimit (F ⋙ level n)

instance level_preservesColimit (n : ℕ) : PreservesColimit F (level n) :=
  preservesColimit_of_preserves_colimit_cocone (colimitCoconeIsColimit F)
    (levelColimitCoconeIsColimit F n)

end Colimits

instance hasColimitsOfShape [HasColimitsOfShape J Pointed.{u}] :
    HasColimitsOfShape J Spectrum.{u} where

instance level_preservesColimitsOfShape [HasColimitsOfShape J Pointed.{u}] (n : ℕ) :
    PreservesColimitsOfShape J (level.{u} n) where
  preservesColimit {K} := level_preservesColimit K n

instance hasColimits : HasColimitsOfSize.{u, u} Spectrum.{u} where

instance hasPushouts : HasPushouts Spectrum.{u} := inferInstance

/-! ### Limits -/

section Limits

variable (F : J ⥤ Spectrum.{u}) [HasLimitsOfShape J PtSSet.{u}]

/-- The cone `Σ ∧ lim Eⱼ,ₙ → Σ ∧ Eⱼ,ₙ → Eⱼ,ₙ₊₁`. -/
noncomputable def limitσCone (n : ℕ) : Cone (F ⋙ level (n + 1)) where
  pt := smash ptCircle (limit (F ⋙ level n))
  π :=
    { app j := smashMap (𝟙 ptCircle) (limit.π (F ⋙ level n) j) ≫ (F.obj j).σ n
      naturality j j' g := by
        have h := limit.w (F ⋙ level n) g
        change 𝟙 _ ≫ smashMap (𝟙 ptCircle) (limit.π (F ⋙ level n) j') ≫ (F.obj j').σ n =
          (smashMap (𝟙 ptCircle) (limit.π (F ⋙ level n) j) ≫ (F.obj j).σ n) ≫
            (F.map g).f (n + 1)
        rw [Category.id_comp]
        erw [Category.assoc, (F.map g).comm n, ← Category.assoc, smashMap_id_comp]
        exact congrArg (fun t => smashMap (𝟙 ptCircle) t ≫ (F.obj j').σ n) h.symm }

/-- The levelwise limit spectrum. -/
noncomputable def limitSpectrum : Spectrum.{u} where
  E n := limit (F ⋙ level n)
  σ n := limit.lift _ (limitσCone F n)

lemma limitSpectrum_E (n : ℕ) : (limitSpectrum F).E n = limit (F ⋙ level n) := rfl

lemma limitSpectrum_σ_π (n : ℕ) (j : J) :
    (limitSpectrum F).σ n ≫ limit.π (F ⋙ level (n + 1)) j =
      smashMap (𝟙 ptCircle) (limit.π (F ⋙ level n) j) ≫ (F.obj j).σ n :=
  limit.lift_π (limitσCone F n) j

/-- The levelwise limit cone of spectra. -/
noncomputable def limitCone : Cone F where
  pt := limitSpectrum F
  π :=
    { app j := ⟨fun n => limit.π (F ⋙ level n) j, fun n => limitSpectrum_σ_π F n j⟩
      naturality j j' g := hom_ext fun n => by
        change 𝟙 _ ≫ limit.π (F ⋙ level n) j' = limit.π (F ⋙ level n) j ≫ (F.map g).f n
        rw [Category.id_comp]
        exact (limit.w (F ⋙ level n) g).symm }

/-- The levelwise limit cone is a limit. -/
noncomputable def limitConeIsLimit : IsLimit (limitCone F) where
  lift s := ⟨fun n => limit.lift (F ⋙ level n) ((level n).mapCone s), fun n => by
    refine limit.hom_ext fun j => ?_
    change s.pt.σ n ≫ limit.lift (F ⋙ level (n + 1)) ((level (n + 1)).mapCone s) ≫
        limit.π (F ⋙ level (n + 1)) j =
      smashMap (𝟙 ptCircle) (limit.lift (F ⋙ level n) ((level n).mapCone s)) ≫
        (limitSpectrum F).σ n ≫ limit.π (F ⋙ level (n + 1)) j
    erw [limit.lift_π, limitSpectrum_σ_π, ← Category.assoc, smashMap_id_comp, limit.lift_π]
    exact (s.π.app j).comm n⟩
  fac s j := hom_ext fun n => limit.lift_π ((level n).mapCone s) j
  uniq s m hm := hom_ext fun n => limit.hom_ext fun j =>
    (congrArg (fun t => Hom.f t n) (hm j)).trans (limit.lift_π ((level n).mapCone s) j).symm

instance hasLimit : HasLimit F := ⟨⟨⟨_, limitConeIsLimit F⟩⟩⟩

/-- The level-`n` image of the levelwise limit cone is a limit cone. -/
noncomputable def levelLimitConeIsLimit (n : ℕ) : IsLimit ((level n).mapCone (limitCone F)) :=
  limit.isLimit (F ⋙ level n)

instance level_preservesLimit (n : ℕ) : PreservesLimit F (level n) :=
  preservesLimit_of_preserves_limit_cone (limitConeIsLimit F) (levelLimitConeIsLimit F n)

end Limits

instance hasLimitsOfShape [HasLimitsOfShape J PtSSet.{u}] : HasLimitsOfShape J Spectrum.{u} where

instance level_preservesLimitsOfShape [HasLimitsOfShape J PtSSet.{u}] (n : ℕ) :
    PreservesLimitsOfShape J (level.{u} n) where
  preservesLimit {K} := level_preservesLimit K n

instance hasLimits : HasLimitsOfSize.{u, u} Spectrum.{u} where

instance hasPullbacks : HasPullbacks Spectrum.{u} := inferInstance

/-! ### Latching maps and strict cofibrations -/

variable {E F : Spectrum.{u}}

/-- The latching object `Lₙ(f) = Eₙ₊₁ ⊔_{Σ ∧ Eₙ} (Σ ∧ Fₙ)`. -/
noncomputable def latchingObj (f : E ⟶ F) (n : ℕ) : PtSSet.{u} :=
  pushout (E.σ n) (smashMap (𝟙 ptCircle) (f.f n))

/-- The latching map `Lₙ(f) → Fₙ₊₁` induced by `fₙ₊₁` and `σᶠₙ`. -/
noncomputable def latchingMap (f : E ⟶ F) (n : ℕ) : latchingObj f n ⟶ F.E (n + 1) :=
  pushout.desc (f.f (n + 1)) (F.σ n) (f.comm n)

@[reassoc (attr := simp)]
lemma inl_latchingMap (f : E ⟶ F) (n : ℕ) :
    pushout.inl _ _ ≫ latchingMap f n = f.f (n + 1) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_latchingMap (f : E ⟶ F) (n : ℕ) :
    pushout.inr _ _ ≫ latchingMap f n = F.σ n :=
  pushout.inr_desc _ _ _

/-- Strict cofibrations: `f₀` and every latching map are monomorphisms. -/
def IsStrictCofibration (f : E ⟶ F) : Prop :=
  Mono (f.f 0) ∧ ∀ n, Mono (latchingMap f n)

lemma isStrictCofibration_id (E : Spectrum.{u}) : IsStrictCofibration (𝟙 E) := by
  refine ⟨inferInstanceAs (Mono (𝟙 _)), fun n => ?_⟩
  have h1 : smashMap (𝟙 ptCircle) ((𝟙 E : E ⟶ E).f n) = 𝟙 _ :=
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl
  have : IsIso (smashMap (𝟙 ptCircle) ((𝟙 E : E ⟶ E).f n)) := by rw [h1]; infer_instance
  have hinl : IsIso (pushout.inl (E.σ n) (smashMap (𝟙 ptCircle) ((𝟙 E : E ⟶ E).f n))) :=
    inferInstance
  have h2 : latchingMap (𝟙 E) n = inv (pushout.inl _ _) :=
    (IsIso.inv_eq_of_hom_inv_id (inl_latchingMap (𝟙 E) n)).symm
  rw [h2]
  exact @IsIso.mono_of_iso _ _ _ _ _ (@IsIso.inv_isIso _ _ _ _ _ hinl)

/-- A strict cofibration is a levelwise monomorphism. -/
theorem IsStrictCofibration.mono_f {f : E ⟶ F} (hf : IsStrictCofibration f) (n : ℕ) :
    Mono (f.f n) := by
  induction n with
  | zero => exact hf.1
  | succ n ih =>
    have h1 : Mono (latchingMap f n) := hf.2 n
    have h2 : Mono (smashMap (𝟙 ptCircle) (f.f n)) := PtSSet.mono_smashMap_id _ _
    have h3 : Mono (pushout.inl (E.σ n) (smashMap (𝟙 ptCircle) (f.f n))) :=
      PtSSet.mono_pushout_inl _ _
    rw [← inl_latchingMap f n]
    exact @mono_comp _ _ _ _ _ _ h3 _ h1

end Spectrum

end StableAdams.GammaSpaceHomotopyTheory
