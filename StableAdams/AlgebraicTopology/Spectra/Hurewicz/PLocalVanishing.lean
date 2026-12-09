module

public import StableAdams.AlgebraicTopology.Localization.StableHomotopyCategory.HomotopyLowerBound
import Mathlib.Algebra.Category.Grp.Zero
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.PLocalStableHomotopyGroup
import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereShift
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.SphereRepresentative
import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.WhiteheadDetection
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.Colimit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupActionAdditive
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-local vanishing, and wedges of cells

* **`PV p q Z`**: the `p`-local vanishing `π^{seq}_q(L_p Z) = 0`; it is invariant under `p`-local equivalences
  (`PV_iff_of_WJp`, `WJp_iff_isIso_piSeq_Lc`), equivalent to the vanishing of `π_q^{(p)} Z`
  (`PV_iff_lpi`) and, for `p`-local `Z` (**`IsPLoc`**), of `π_q Z` (`PV_iff_true`); it passes to small filtered
  colimits (**`PV_colimit`**, `isColimit_piSeq_Lc_colimit`);
* **`GoodT i Z`**: `Z` cofibrant with `π_i Z = 0`; closed under binary coproducts (**`coprod_good`**: the actual
  cofiber sequence `X ⟶ X ⨿ Y ⟶ Y`, `LesTarget.sym_target`, `cofiberAugmentation_weak`) and finite
  coproducts (**`fin_good`**, **`finset_good`**);
* **`sigma_cof`**: coproducts of cofibrant spectra are cofibrant; **`sigma_true_subsingleton`**: an arbitrary
  coproduct of cofibrant spectra with vanishing `π_i`, all of whose finite subcoproducts and itself are `p`-local,
  has vanishing `π_i` (filtered union of finite subcoproducts);
* `tensor_sph_subsingleton`: `π_i(M ⊗ sph m) = 0` when `π_{i-m} M = 0` (explicit shift `shiftE`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.RatHur StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.ConnectiveComplexKTheory.ModStab CellSusp
open Limits.CoproductsFromFiniteFiltered

/-! ### Sphere cells after tensoring -/

/-- `π_i(M ⊗ sph m) = 0` when `π_{i-m} M = 0`. -/
theorem tensor_sph_subsingleton (M : CofSp) {i m : ℤ} (h : Subsingleton ((trueGroups (i - m)).obj M.obj)) :
    Subsingleton ((trueGroups i).obj (M.obj ⊗ sph m)) := by
  have h0 : Subsingleton (piH (i - m) (ob M)) := (Φ0 (i - m) M).toEquiv.subsingleton_congr.2 h
  have h1 : Subsingleton (piH (i - m) (ob M ⊗ hoD.S 0)) :=
    (pE (i - m) (ρ_ (ob M) : ob M ⊗ 𝟙_ H ≅ ob M)).toEquiv.subsingleton_congr.2 h0
  have h2 : Subsingleton (piH i (ob M ⊗ hoD.S m)) := (shiftE (ob M) m i).toEquiv.subsingleton_congr.2 h1
  have h3 : Subsingleton (piH i (ob M ⊗ ob (Fs m))) :=
    (pE i (whiskerLeftIso (ob M) (sphIso m))).toEquiv.subsingleton_congr.1 h2
  have h4 : Subsingleton (piH i (ob (M ⊗ Fs m))) := (pE i (μI M (Fs m))).toEquiv.subsingleton_congr.1 h3
  exact (Φ0 i (M ⊗ Fs m)).toEquiv.subsingleton_congr.1 h4

/-! ### `p`-local vanishing -/

variable (p : ℕ)

/-- **`p`-local vanishing** `π^{seq}_q(L_p Z) = 0`. -/
def PV (q : ℤ) (Z : SymmetricSpectrum) : Prop := Subsingleton ((piSeq q).obj (Lc p Z))

/-- `p`-locality of `Z`: its `ω`-representative is `J_p`-fibrant. -/
abbrev IsPLoc (Z : SymmetricSpectrum) : Prop := (Jp p).rlp (terminal.from (omegaRep.obj Z))

theorem PV_iff_of_WJp {Z Z' : SymmetricSpectrum} (f : Z ⟶ Z') (hf : WJp p f) (q : ℤ) : PV p q Z ↔ PV p q Z' := by
  have hb : Function.Bijective ((piSeq q).map ((LcFun p).map f)) :=
    (ConcreteCategory.isIso_iff_bijective _).1 ((StableAdams.PLocalPicardGroup.LocalSphere.WJp_iff_isIso_piSeq_Lc p f).1 hf q)
  exact ⟨fun h => subsingleton_of_bijective _ hb h, fun h => subsingleton_of_bijective_inv _ hb h⟩

theorem PV_iff_of_iso {Z Z' : SymmetricSpectrum} (e : Z ≅ Z') (q : ℤ) : PV p q Z ↔ PV p q Z' :=
  PV_iff_of_WJp p e.hom (MorphismProperty.of_isIso (WJp p) e.hom) q

theorem PV_iff_true (q : ℤ) {Z : SymmetricSpectrum} (hZ : IsPLoc p Z) :
    PV p q Z ↔ Subsingleton ((trueGroups q).obj Z) := by
  have hb := tgLc_bijective p q hZ
  exact ⟨fun h => subsingleton_of_bijective_inv _ hb h, fun h => subsingleton_of_bijective _ hb h⟩

theorem PV_iff_lpi (q : ℤ) (Z : SymmetricSpectrum) : PV p q Z ↔ Subsingleton (lpi p q Z) :=
  (lcSeqIso p q Z).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.trans (lpi_subsingleton_iff p q Z).symm

theorem PV_of_isZero (q : ℤ) {Z : SymmetricSpectrum} (hZ : IsZero Z) : PV p q Z :=
  (PV_iff_lpi p q Z).2 (lpi_zero p q hZ)

/-- **`p`-local vanishing passes to small filtered colimits.** -/
theorem PV_colimit {K : Type} [SmallCategory K] [IsFiltered K] (D : K ⥤ SymmetricSpectrum) (q : ℤ)
    (h : ∀ k, PV p q (D.obj k)) : PV p q (colimit D) := by
  have hc' := StableAdams.PLocalPicardGroup.FilteredStable.isColimit_piSeq_Lc_colimit p D q
  have hz : ∀ z : (piSeq q).obj (Lc p (colimit D)), z = 0 := by
    intro z
    obtain ⟨k, z', hz'⟩ := Concrete.isColimit_exists_rep (D ⋙ LcFun p ⋙ piSeq q) hc' z
    rw [← hz', @Subsingleton.elim _ (h k) z' 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem IsPLoc.of_iso {Z Z' : SymmetricSpectrum} (e : Z ≅ Z') (h : IsPLoc p Z) : IsPLoc p Z' := by
  have e' : CategoryTheory.Arrow.mk (terminal.from (omegaRep.obj Z)) ≅
      CategoryTheory.Arrow.mk (terminal.from (omegaRep.obj Z')) :=
    CategoryTheory.Arrow.isoMk (omegaRep.mapIso e) (Iso.refl _) (terminal.hom_ext _ _)
  exact (MorphismProperty.arrow_mk_iso_iff ((Jp p).rlp) e').1 h

/-! ### Cofibrant spectra with vanishing `π_i`, and coproducts -/

/-- `Z` is cofibrant with `π_i Z = 0`. -/
def GoodT (i : ℤ) (Z : SymmetricSpectrum) : Prop := IsCof Z ∧ Subsingleton ((trueGroups i).obj Z)

theorem GoodT.of_iso {i : ℤ} {Z Z' : SymmetricSpectrum} (e : Z ≅ Z') (h : GoodT i Z) : GoodT i Z' :=
  ⟨isCof_of_iso e h.1, ((trueGroups i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.1 h.2⟩

theorem true_subsingleton_of_isZero (i : ℤ) {Z : SymmetricSpectrum} (hZ : IsZero Z) :
    Subsingleton ((trueGroups i).obj Z) := by
  have h0 : Subsingleton ((trueGroups i).obj (0 : SymmetricSpectrum)) :=
    AddCommGrpCat.isZero_iff_subsingleton.1 (isZero_trueGroups_zero i)
  exact ((trueGroups i).mapIso (hZ.iso (isZero_zero _))).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 h0

theorem GoodT.of_isZero (i : ℤ) {Z : SymmetricSpectrum} (hZ : IsZero Z) : GoodT i Z := by
  refine ⟨?_, true_subsingleton_of_isZero i hZ⟩
  haveI : IsIso (initial.to Z) := isIso_of_isInitial initialIsInitial hZ.isInitial _
  exact MorphismProperty.llp_of_isIso _ _

theorem coprod_inl_cof {X Y : SymmetricSpectrum} (hY : IsCof Y) : genI.rlp.llp (coprod.inl : X ⟶ X ⨿ Y) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasBinaryCoproduct' X Y) hY

theorem coprod_cof {X Y : SymmetricSpectrum} (hX : IsCof X) (hY : IsCof Y) : IsCof (X ⨿ Y) := by
  change genI.rlp.llp (initial.to _)
  rw [show initial.to (X ⨿ Y) = initial.to X ≫ coprod.inl from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hX (coprod_inl_cof hY)

/-- The quotient of `X ⟶ X ⨿ Y` is `Y`. -/
theorem coprod_quot_square (X Y : SymmetricSpectrum) :
    IsPushout (coprod.inl : X ⟶ X ⨿ Y) (0 : X ⟶ (0 : SymmetricSpectrum)) (coprod.desc 0 (𝟙 Y))
      (0 : (0 : SymmetricSpectrum) ⟶ Y) :=
  IsPushout.of_isColimit (c := PushoutCocone.mk (coprod.desc 0 (𝟙 Y)) (0 : (0 : SymmetricSpectrum) ⟶ Y)
      (by simp))
    (PushoutCocone.IsColimit.mk _ (fun s => coprod.inr ≫ s.inl)
      (fun s => by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc, zero_comp, PushoutCocone.condition, zero_comp]
        · rw [coprod.inr_desc_assoc, Category.id_comp])
      (fun s => (isZero_zero _).eq_of_src _ _)
      (fun s m h1 _ => by rw [← h1, ← Category.assoc, coprod.inr_desc, Category.id_comp]))

/-- **Binary coproducts preserve `GoodT`.** -/
theorem coprod_good {i : ℤ} {X Y : SymmetricSpectrum} (hX : GoodT i X) (hY : GoodT i Y) : GoodT i (X ⨿ Y) := by
  have hXY := coprod_cof hX.1 hY.1
  refine ⟨hXY, ?_⟩
  have hinl := coprod_inl_cof (X := X) hY.1
  have ex := LesTarget.sym_target hX.1 hXY (coprod.inl : X ⟶ X ⨿ Y) i
  -- the cone of `inl` has vanishing `π_i`
  have hq : cofA (coprod.inl : X ⟶ X ⨿ Y) ≅ Y :=
    (IsPushout.of_hasPushout (coprod.inl : X ⟶ X ⨿ Y) (0 : X ⟶ (0 : SymmetricSpectrum))).isoIsPushout _ _
      (coprod_quot_square X Y)
  have h1 : Subsingleton ((trueGroups i).obj (cofA (coprod.inl : X ⟶ X ⨿ Y))) :=
    ((trueGroups i).mapIso hq).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 hY.2
  have h2 : Subsingleton ((trueGroups i).obj
      (attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) (coprod.inl : X ⟶ X ⨿ Y))) :=
    subsingleton_of_bijective_inv _ (Hom.trueGroups_bij _ (cofiberAugmentation_weak _ hX.1 hXY hinl) i) h1
  have hz : ∀ z : (trueGroups i).obj (X ⨿ Y), z = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := (ex z).1 (Subsingleton.elim _ _)
    rw [@Subsingleton.elim _ hX.2 x 0, map_zero]
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

/-- **Finite coproducts preserve `GoodT`.** -/
theorem fin_good (i : ℤ) : ∀ (n : ℕ) (f : Fin n → SymmetricSpectrum) (c : Cofan f) (_ : IsColimit c),
    (∀ j, GoodT i (f j)) → GoodT i c.pt
  | 0, f, c, hc, _ => by
    have hI : IsInitial c.pt := IsInitial.ofUniqueHom
      (fun Y => hc.desc (Cofan.mk Y (fun j => Fin.elim0 j)))
      (fun Y g => hc.hom_ext (fun ⟨j⟩ => Fin.elim0 j))
    exact GoodT.of_isZero i (IsZero.of_iso (isZero_zero _) (hI.uniqueUpToIso HasZeroObject.zeroIsInitial))
  | n + 1, f, c, hc, hf => by
    have t₁ := coproductIsCoproduct (fun j : Fin n => f j.succ)
    have t₂ := coprodIsCoprod (f 0) (∐ fun j : Fin n => f j.succ)
    have ht := extendCofanIsColimit f t₁ t₂
    have hg : GoodT i (f 0 ⨿ ∐ fun j : Fin n => f j.succ) :=
      coprod_good (hf 0) (fin_good i n _ _ t₁ fun j => hf j.succ)
    exact GoodT.of_iso (ht.coconePointUniqueUpToIso hc) hg

/-- **Coproducts over a finite set preserve `GoodT`.** -/
theorem finset_good (i : ℤ) {ι : Type} (g : ι → SymmetricSpectrum) (hg : ∀ j, GoodT i (g j))
    (s : Finset (Discrete ι)) : GoodT i (∐ fun x : s => g x.1.as) := by
  let e := s.equivFin
  have h := fin_good i s.card (fun j => g (e.symm j).1.as) _ (coproductIsCoproduct _) (fun j => hg _)
  exact GoodT.of_iso (Sigma.whiskerEquiv e.symm (fun j => Iso.refl _)) h

/-- **Coproducts of cofibrant spectra are cofibrant.** -/
theorem sigma_cof {ι : Type} (g : ι → SymmetricSpectrum) (hg : ∀ j, IsCof (g j)) : IsCof (∐ g) := by
  let φ : Discrete.functor (fun _ : ι => ⊥_ SymmetricSpectrum) ⟶ Discrete.functor g :=
    Discrete.natTrans fun j => initial.to (g j.as)
  have h1 : genI.rlp.llp (colimMap φ) := MorphismProperty.colimMap _ (fun j => hg j.as)
  have hI : IsInitial (colimit (Discrete.functor fun _ : ι => ⊥_ SymmetricSpectrum)) :=
    IsInitial.ofUniqueHom (fun Y => colimit.desc _ (Cocone.mk Y (Discrete.natTrans fun j => initial.to Y)))
      (fun Y f => colimit.hom_ext fun j => initial.hom_ext _ _)
  haveI : IsIso (initial.to (colimit (Discrete.functor fun _ : ι => ⊥_ SymmetricSpectrum))) :=
    isIso_of_isInitial initialIsInitial hI _
  change genI.rlp.llp (initial.to _)
  rw [show initial.to (∐ g) = initial.to _ ≫ colimMap φ from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ (MorphismProperty.llp_of_isIso _ _) h1

/-- **Arbitrary coproducts**: vanishing `π_i` passes to the coproduct when the finite subcoproducts and the
coproduct are `p`-local. -/
theorem sigma_true_subsingleton (i : ℤ) {ι : Type} (g : ι → SymmetricSpectrum) (hg : ∀ j, GoodT i (g j))
    (hloc : ∀ s : Finset (Discrete ι), IsPLoc p (∐ fun x : s => g x.1.as)) (hloc' : IsPLoc p (∐ g)) :
    Subsingleton ((trueGroups i).obj (∐ g)) := by
  let D := liftToFinsetObj (Discrete.functor g)
  have hc := isColimitFiniteSubproductsCocone g
  have hs : ∀ s, PV p i (D.obj s) := fun s => (PV_iff_true p i (hloc s)).2 (finset_good i g hg s).2
  have hcol := PV_colimit p D i hs
  have e : colimit D ≅ ∐ g := (colimit.isColimit D).coconePointUniqueUpToIso hc
  exact (PV_iff_true p i hloc').1 ((PV_iff_of_iso p e i).1 hcol)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
