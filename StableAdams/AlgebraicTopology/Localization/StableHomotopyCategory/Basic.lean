module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.LocalTargetHom
public import StableAdams.AlgebraicTopology.Spectra.StableHomotopyCategory.SphereFamily.Representability
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monoidal `p`-local stable homotopy category

* **`HP p`**: the monoidal localization of cofibrant spectra (genuine smash) at the `p`-local equivalences
  `W_{J_p}` (`WCW_tensor` at `W_{J_p}`), with the monoidal localization functor `obPF p`; this is the
  derived symmetric monoidal homotopy theory of ordinary `p`-local spectra;
* `GP p : HP p ⥤ (W_{J_p}).Localization` and **`localComparison`**: an equivalence with the localization of all
  spectra at `W_{J_p}` (the homotopy category of the central model structure);
* `toP p : H ⥤ HP p`, the localization of the stable homotopy category, with `facP`;
* **`H_rep`**: every map `[A] ⟶ [L]` of `H` into a `J`-fibrant `L` is the class of a point-set map;
* **`toPHom_bijective`**: for `L` cofibrant and `J_p`-fibrant, `H([A], [L]) → HP([A], [L])` is a bijection.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

variable (p : ℕ)

/-- The `p`-local equivalences of cofibrant spectra. -/
abbrev cofLocW : MorphismProperty CofSp := WCW (WJp p)

instance cofLocW_isMonoidal : (cofLocW p).IsMonoidal :=
  MorphismProperty.IsMonoidal.mk' (cofLocW p) (fun f g hf hg ↦ WCW_tensor (WJp p) f g hf hg)

/-- **The monoidal `p`-local stable homotopy category.** -/
abbrev HP := LocalizedMonoidal (cofLocW p).Q (cofLocW p) (Iso.refl ((cofLocW p).Q.obj (𝟙_ CofSp)))

/-- The monoidal localization functor. -/
def obPF : CofSp ⥤ HP p :=
  Localization.Monoidal.toMonoidalCategory (cofLocW p).Q (cofLocW p) (Iso.refl _)

instance obPF_monoidal : (obPF p).Monoidal :=
  inferInstanceAs (Localization.Monoidal.toMonoidalCategory (cofLocW p).Q (cofLocW p) (Iso.refl _)).Monoidal

instance obPF_isLocalization : (obPF p).IsLocalization (cofLocW p) := by
  change (cofLocW p).Q.IsLocalization (cofLocW p)
  infer_instance

/-- The image of a cofibrant spectrum. -/
abbrev obP (X : CofSp) : HP p := (obPF p).obj X

theorem obPF_inverts : (cofLocW p).IsInvertedBy (obPF p) := Localization.inverts (obPF p) (cofLocW p)

/-! ### Comparison with the localization of all spectra -/

/-- The inclusion of cofibrant spectra, localized. -/
abbrev cofInclP : CofSp ⥤ (WJp p).Localization := ObjectProperty.ι IsCof ⋙ (WJp p).Q

theorem cofInclP_inverts : (cofLocW p).IsInvertedBy (cofInclP p) :=
  fun _ _ f hf ↦ Localization.inverts (WJp p).Q (WJp p) f.hom hf

/-- The comparison functor. -/
abbrev GP : HP p ⥤ (WJp p).Localization := Localization.lift (cofInclP p) (cofInclP_inverts p) (obPF p)

abbrev cofReplP : SymmetricSpectrum ⥤ HP p := QcF ⋙ obPF p

theorem cofReplP_inverts : (WJp p).IsInvertedBy (cofReplP p) :=
  fun _ _ f hf ↦ obPF_inverts p (QcF.map f) (QcF_rel (WJp p) f hf)

abbrev GPinv : (WJp p).Localization ⥤ HP p := Localization.lift (cofReplP p) (cofReplP_inverts p) (WJp p).Q

def qCofIsoP : (ObjectProperty.ι IsCof ⋙ QcF) ⋙ obPF p ≅ (𝟭 CofSp) ⋙ obPF p := by
  let t := Functor.whiskerRight qCof (obPF p)
  have : ∀ X : CofSp, IsIso (t.app X) := fun X =>
    obPF_inverts p (qCof.app X) (qCof_mem_general (WJp p) X)
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 this
  exact asIso t

def qInclIsoP : (QcF ⋙ ObjectProperty.ι IsCof) ⋙ (WJp p).Q ≅ (𝟭 SymmetricSpectrum) ⋙ (WJp p).Q := by
  let t := Functor.whiskerRight qIncl (WJp p).Q
  have : ∀ X, IsIso (t.app X) := fun X ↦ Localization.inverts (WJp p).Q (WJp p) (qIncl.app X) (q_W (WJp p) X)
  have : IsIso t := (NatTrans.isIso_iff_isIso_app t).2 this
  exact asIso t

def cofInclReplIsoP : cofInclP p ⋙ GPinv p ≅ obPF p :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (ObjectProperty.ι IsCof) (Localization.fac (cofReplP p) (cofReplP_inverts p) (WJp p).Q) ≪≫
    (Functor.associator _ _ _).symm ≪≫ qCofIsoP p ≪≫ Functor.leftUnitor _

def cofReplInclIsoP : cofReplP p ⋙ GP p ≅ (WJp p).Q :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft QcF (Localization.fac (cofInclP p) (cofInclP_inverts p) (obPF p)) ≪≫
    (Functor.associator _ _ _).symm ≪≫ qInclIsoP p ≪≫ Functor.leftUnitor _

/-- **`HP p` is the homotopy category of `p`-local spectra.** -/
def localComparison : HP p ≌ (WJp p).Localization :=
  Localization.equivalence (obPF p) (cofLocW p) (WJp p).Q (WJp p) (cofInclP p) (GP p) (cofReplP p) (GPinv p)
    (cofInclReplIsoP p) (cofReplInclIsoP p)

theorem localComparison_functor : (localComparison p).functor = GP p := rfl

/-- `GP` is fully faithful. -/
def GPFF : (GP p).FullyFaithful := (localComparison p).fullyFaithfulFunctor

/-- `GP [X] ≅ Lp X`. -/
def facIsoP (X : CofSp) : (GP p).obj (obP p X) ≅ (Lp p).obj X.obj :=
  (Localization.fac (cofInclP p) (cofInclP_inverts p) (obPF p)).app X

theorem facIsoP_natural {A B : CofSp} (f : A ⟶ B) :
    (GP p).map ((obPF p).map f) = (facIsoP p A).hom ≫ (Lp p).map f.hom ≫ (facIsoP p B).inv := by
  have h := (Localization.fac (cofInclP p) (cofInclP_inverts p) (obPF p)).hom.naturality f
  simp only [Functor.comp_map] at h
  exact ((Iso.eq_comp_inv (facIsoP p B)).2 h).trans (Category.assoc _ _ _)

/-! ### From the stable to the `p`-local homotopy category -/

theorem obPF_inverts_stable : (WCW WOmega).IsInvertedBy (obPF p) :=
  fun _ _ f hf => obPF_inverts p f (WOmega_le_WJp p _ hf)

/-- **The `p`-localization of the stable homotopy category.** -/
abbrev toP : H ⥤ HP p := Localization.lift (obPF p) (obPF_inverts_stable p) cofibrantToMonoidalHo

/-- `toP [X] ≅ [X]_p`. -/
def facP : cofibrantToMonoidalHo ⋙ toP p ≅ obPF p :=
  Localization.fac (obPF p) (obPF_inverts_stable p) cofibrantToMonoidalHo

/-- The map on morphisms `H([A], [L]) → HP([A], [L])`. -/
def toPHom {A L : CofSp} (φ : ob A ⟶ ob L) : obP p A ⟶ obP p L :=
  (facP p).inv.app A ≫ (toP p).map φ ≫ (facP p).hom.app L

theorem toPHom_map {A L : CofSp} (f : A ⟶ L) : toPHom p (cofibrantToMonoidalHo.map f) = (obPF p).map f := by
  unfold toPHom
  have h := (facP p).hom.naturality f
  simp only [Functor.comp_map] at h
  rw [h, Iso.inv_hom_id_app_assoc]

theorem toPHom_comp {A B L : CofSp} (φ : ob A ⟶ ob B) (ψ : ob B ⟶ ob L) :
    toPHom p (φ ≫ ψ) = toPHom p φ ≫ toPHom p ψ := by
  unfold toPHom
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

/-! ### Representing maps of `H` by point-set maps -/

theorem facIso_natural_hom {A B : CofSp} (f : A ⟶ B) :
    G.map (cofibrantToMonoidalHo.map f) = (facIso A).hom ≫ LS.map f.hom ≫ (facIso B).inv := by
  have h := facIso_inv_natural (A := A) (B := B) f.hom
  have hf : cofHom f.hom = f := (ObjectProperty.fullyFaithfulι IsCof).preimage_map f
  rw [hf] at h
  exact (Iso.inv_comp_eq _).1 h

/-- **Every map of `H` into a `J`-fibrant spectrum is the class of a point-set map.** -/
theorem H_rep {A L : CofSp} (hL : J.rlp (terminal.from L.obj)) (φ : ob A ⟶ ob L) :
    ∃ g : A.obj ⟶ L.obj, φ = cofibrantToMonoidalHo.map (cofHom g) := by
  obtain ⟨g, hg⟩ := Ls_map_surjective A.property hL ((facIso A).inv ≫ G.map φ ≫ (facIso L).hom)
  refine ⟨g, GFF.map_injective ?_⟩
  have hcg : (cofHom g : A ⟶ L).hom = g := (ObjectProperty.fullyFaithfulι IsCof).map_preimage g
  rw [facIso_natural_hom, hcg]
  change _ = _ ≫ Ls.map g ≫ _
  rw [hg]
  simp

/-- Every map of `HP` into a `J_p`-fibrant spectrum is the class of a point-set map. -/
theorem HP_rep {A L : CofSp} (hL : (Jp p).rlp (terminal.from L.obj)) (ψ : obP p A ⟶ obP p L) :
    ∃ g : A.obj ⟶ L.obj, ψ = (obPF p).map (cofHom g) := by
  obtain ⟨g, hg⟩ := Lp_map_surjective (p := p) A.property hL ((facIsoP p A).inv ≫ (GP p).map ψ ≫ (facIsoP p L).hom)
  refine ⟨g, (GPFF p).map_injective ?_⟩
  have hcg : (cofHom g : A ⟶ L).hom = g := (ObjectProperty.fullyFaithfulι IsCof).map_preimage g
  rw [facIsoP_natural, hcg, hg]
  simp

/-- **Maps of `H` into a `p`-local spectrum are maps of the `p`-local homotopy category.** -/
theorem toPHom_bijective {A L : CofSp} (hL : (Jp p).rlp (terminal.from L.obj)) :
    Function.Bijective (toPHom p : (ob A ⟶ ob L) → (obP p A ⟶ obP p L)) := by
  have hLJ : J.rlp (terminal.from L.obj) := MorphismProperty.antitone_rlp (J_le_Jp' p) _ hL
  refine ⟨fun φ₁ φ₂ h => ?_, fun ψ => ?_⟩
  · obtain ⟨g₁, rfl⟩ := H_rep hLJ φ₁
    obtain ⟨g₂, rfl⟩ := H_rep hLJ φ₂
    rw [toPHom_map, toPHom_map] at h
    have h2 := congrArg (GP p).map h
    have hc₁ : (cofHom g₁ : A ⟶ L).hom = g₁ := (ObjectProperty.fullyFaithfulι IsCof).map_preimage g₁
    have hc₂ : (cofHom g₂ : A ⟶ L).hom = g₂ := (ObjectProperty.fullyFaithfulι IsCof).map_preimage g₂
    rw [facIsoP_natural, facIsoP_natural, cancel_epi, cancel_mono, hc₁, hc₂] at h2
    have h3 := stable_eq_of_central_eq A.property hL h2
    apply GFF.map_injective
    rw [facIso_natural_hom, facIso_natural_hom, hc₁, hc₂]
    change _ ≫ Ls.map g₁ ≫ _ = _ ≫ Ls.map g₂ ≫ _
    rw [h3]
  · obtain ⟨g, rfl⟩ := HP_rep p hL ψ
    exact ⟨_, toPHom_map p _⟩

end StableAdams.PLocalPicardGroup.InvertibleSpectra
