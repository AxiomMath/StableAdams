module

public import StableAdams.AlgebraicTopology.SimplicialSet.BoundaryHornPushout
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.CategoryTheory.Monoidal.IntervalObject.ConeMap
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.CofiberAugmentation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ForgetModuleCofiberSequence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ModelStructure.LeftBousfieldLocalization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCone.HomotopyInvariance
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The cells of the generating cofibrations are spheres

For `G = F_n ∘ (-)₊ : SSet ⥤ SymmetricSpectrum` and the boundary inclusions `∂Δ[m] ⟶ Δ[m]` (the generating
cofibrations `arrI (n, m)` of the projective model), let `C_m = G Δ[m] ⊔_{G ∂Δ[m]} 0` be the actual cell
quotient.

* `quotB_iso`: collapsing the horn, `G ∂Δ[m+1] / G Λ[m+1, 0] ≅ C_m` (pushout pasting with
  `CellSquare.horn_face_isPushout`);
* `quotC_weak`: `G Δ[m+1] / G Λ[m+1, 0]` is stably contractible (a cobase change of a generating level trivial
  cofibration `arrJ0`);
* **`cellStep`**: `[C_{m+1}] ≅ L ⊗ [C_m]` in the monoidal stable homotopy category `H`, through the actual cone of the
  cofibration `C'_m ⟶ G Δ[m+1] / G Λ[m+1,0]` (`cofiberAugmentation_weak`, `attachedMap_weak`,
  `isIso_attachedCollapse_zero`, `suspH`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra Simplicial
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSusp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.MonoidalStableHomotopyCategory StableAdams.IntervalObjectMappingCone
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSquare

variable (n : ℕ)

/-- `G = F_n ∘ (-)₊`. -/
def G : SSet.{0} ⥤ SymmetricSpectrum := plus ⋙ freeSpectrum n

theorem G_map_eq {K L : SSet.{0}} (f : K ⟶ L) : (G n).map f = (freeSpectrum n).map (plus.map f) := rfl

instance G_preservesColimits : PreservesColimitsOfSize.{0, 0} (G n) :=
  (Inj.plusAdj.comp (freeSpectrumAdj n) : G n ⊣ _).leftAdjoint_preservesColimits

/-- The quotient `Y / X` of a map `h : X ⟶ Y`. -/
abbrev cofA {X Y : SymmetricSpectrum} (h : X ⟶ Y) : SymmetricSpectrum := pushout h (0 : X ⟶ (0 : SymmetricSpectrum))

theorem inr_cof {X Y : SymmetricSpectrum} (h : X ⟶ Y) (hh : genI.rlp.llp h) :
    genI.rlp.llp (pushout.inr h (0 : X ⟶ (0 : SymmetricSpectrum))) :=
  MorphismProperty.of_isPushout (IsPushout.of_hasPushout h (0 : X ⟶ (0 : SymmetricSpectrum))).flip hh

theorem cofA_cof {X Y : SymmetricSpectrum} (h : X ⟶ Y) (hh : genI.rlp.llp h) : IsCof (cofA h) := by
  change genI.rlp.llp (initial.to _)
  rw [show initial.to (cofA h) = initial.to (0 : SymmetricSpectrum) ≫ pushout.inr h 0 from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ zero_cof (inr_cof h hh)

/-! ### The cells and the horn quotients -/

variable (m : ℕ)

/-- The generating cofibration `G ∂Δ[m] ⟶ G Δ[m]`. -/
abbrev aM : (G n).obj (∂Δ[m] : SSet.{0}) ⟶ (G n).obj Δ[m] := (G n).map ∂Δ[m].ι

/-- **The cell** `C_m = G Δ[m] / G ∂Δ[m]`. -/
abbrev cellM : SymmetricSpectrum := cofA (aM n m)

/-- The horn inclusion into the boundary, after `G`. -/
abbrev bM : (G n).obj (Λ[m + 1, 0] : SSet.{0}) ⟶ (G n).obj (∂Δ[m + 1] : SSet.{0}) := (G n).map (hornToBdry m)

/-- The pushout square `G ∂Δ[m] ⟶ G Λ`, `G Δ[m] ⟶ G ∂Δ[m+1]`. -/
theorem G_square : IsPushout ((G n).map (faceToHorn m)) (aM n m) (bM n m) ((G n).map (SSet.boundary.ι (0 : Fin (m + 2)))) :=
  (horn_face_isPushout m).map (G n)

/-- `G ∂Δ[m+1] / G Λ ≅ C_m`. -/
def quotB_iso : cofA (bM n m) ≅ cellM n m :=
  have st : IsPushout ((G n).map (faceToHorn m) ≫ (0 : (G n).obj (Λ[m + 1, 0] : SSet.{0}) ⟶ 0)) (aM n m)
      (pushout.inr (bM n m) 0) ((G n).map (SSet.boundary.ι (0 : Fin (m + 2))) ≫ pushout.inl (bM n m) 0) :=
    (G_square n m).paste_horiz (IsPushout.of_hasPushout (bM n m) 0).flip
  have st' : IsPushout (0 : (G n).obj (∂Δ[m] : SSet.{0}) ⟶ 0) (aM n m)
      (pushout.inr (bM n m) 0) ((G n).map (SSet.boundary.ι (0 : Fin (m + 2))) ≫ pushout.inl (bM n m) 0) := by
    rwa [comp_zero] at st
  st'.isoIsPushout _ _ (IsPushout.of_hasPushout (aM n m) 0).flip

/-! ### The horn quotient is contractible -/

/-- `G Λ[m+1, 0] ⟶ G Δ[m+1]`, a generating level trivial cofibration. -/
abbrev cM : (G n).obj (Λ[m + 1, 0] : SSet.{0}) ⟶ (G n).obj Δ[m + 1] := (G n).map Λ[m + 1, 0].ι

theorem bM_aM : bM n m ≫ aM n (m + 1) = cM n m := by
  rw [← Functor.map_comp, hornToBdry_ι]

theorem cM_genJ0 : genJ0 (cM n m) := by
  change genJ0 (arrJ0 (n, ⟨m, 0⟩))
  exact MorphismProperty.ofHoms.mk _

theorem aM_genI (k : ℕ) : genI.rlp.llp (aM n k) := by
  have : genI (aM n k) := by change genI (arrI (n, k)); exact MorphismProperty.ofHoms.mk _
  exact MorphismProperty.le_llp_rlp _ _ this

theorem genJ0_llp_le : genJ0.rlp.llp ≤ genI.rlp.llp := by
  have h1 := (StableAdams.SmashingLocalization.identity_left_localizations 0).2.2.2.2.1
  have h2 := (StableAdams.SmashingLocalization.identity_left_localizations 0).1.1
  letI := ProjLevel.projLevelModel
  rw [← h1, ← h2]
  exact fun _ _ f hf => hf.1

theorem cM_llp : genJ0.rlp.llp (cM n m) := MorphismProperty.le_llp_rlp _ _ (cM_genJ0 n m)

/-- **The horn quotient is stably contractible.** -/
theorem quotC_weak : WOmega (0 : cofA (cM n m) ⟶ (0 : SymmetricSpectrum)) := by
  have h1 : genJ0.rlp.llp (pushout.inr (cM n m) (0 : _ ⟶ (0 : SymmetricSpectrum))) :=
    MorphismProperty.of_isPushout (IsPushout.of_hasPushout (cM n m) (0 : _ ⟶ (0 : SymmetricSpectrum))).flip
      (cM_llp n m)
  have h2 : WOmega (pushout.inr (cM n m) (0 : _ ⟶ (0 : SymmetricSpectrum))) :=
    levelW_le_WOmega _ (ProjLevel.genJ0_cof_levelW _ h1)
  refine WOmega.of_precomp _ _ h2 ?_
  rw [show pushout.inr (cM n m) 0 ≫ (0 : cofA (cM n m) ⟶ 0) = 𝟙 _ from (isZero_zero _).eq_of_src _ _]
  exact WOmega.id_mem _

/-! ### The cofibration `C'_m ⟶ G Δ[m+1] / G Λ` -/

/-- The map of quotients induced by `G ∂Δ[m+1] ⟶ G Δ[m+1]`. -/
def kM : cofA (bM n m) ⟶ cofA (cM n m) :=
  pushout.desc (aM n (m + 1) ≫ pushout.inl (cM n m) 0) (pushout.inr (cM n m) 0) (by
    rw [← Category.assoc, bM_aM, pushout.condition, zero_comp])

theorem kM_square : IsPushout (aM n (m + 1)) (pushout.inl (bM n m) 0) (pushout.inl (cM n m) 0) (kM n m) := by
  have s : IsPushout (bM n m ≫ aM n (m + 1)) (0 : _ ⟶ (0 : SymmetricSpectrum)) (pushout.inl (cM n m) 0)
      (pushout.inr (bM n m) 0 ≫ kM n m) := by
    rw [bM_aM, kM, pushout.inr_desc]
    exact IsPushout.of_hasPushout _ _
  exact s.of_left (pushout.inl_desc _ _ _).symm (IsPushout.of_hasPushout _ _)

theorem kM_cof : genI.rlp.llp (kM n m) :=
  MorphismProperty.of_isPushout (kM_square n m).flip (aM_genI n (m + 1))

/-- `cofA kM ≅ C_{m+1}`. -/
def quotK_iso : cofA (kM n m) ≅ cellM n (m + 1) :=
  have st : IsPushout (aM n (m + 1)) (pushout.inl (bM n m) 0 ≫ (0 : cofA (bM n m) ⟶ (0 : SymmetricSpectrum)))
      (pushout.inl (cM n m) 0 ≫ pushout.inl (kM n m) 0) (pushout.inr (kM n m) 0) :=
    (kM_square n m).paste_vert (IsPushout.of_hasPushout (kM n m) 0)
  have st' : IsPushout (aM n (m + 1)) (0 : _ ⟶ (0 : SymmetricSpectrum))
      (pushout.inl (cM n m) 0 ≫ pushout.inl (kM n m) 0) (pushout.inr (kM n m) 0) := by
    rwa [comp_zero] at st
  st'.isoIsPushout _ _ (IsPushout.of_hasPushout (aM n (m + 1)) 0)

theorem isCof_of_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) (hX : IsCof X) : IsCof Y := by
  change genI.rlp.llp (initial.to Y)
  rw [show initial.to Y = initial.to X ≫ e.hom from initial.hom_ext _ _]
  exact genI.rlp.llp.comp_mem _ _ hX (MorphismProperty.llp_of_isIso _ _)

theorem cell_cof (k : ℕ) : IsCof (cellM n k) := cofA_cof (aM n k) (aM_genI n k)

theorem quotB_cof : IsCof (cofA (bM n m)) := isCof_of_iso (quotB_iso n m).symm (cell_cof n m)

theorem quotC_cof : IsCof (cofA (cM n m)) := cofA_cof _ (genJ0_llp_le _ (cM_llp n m))

/-! ### The suspension step in `H` -/

/-- The cell as a cofibrant spectrum. -/
abbrev cellC (k : ℕ) : CofSp := ⟨cellM n k, cell_cof n k⟩

abbrev QbC : CofSp := ⟨cofA (bM n m), quotB_cof n m⟩

/-- **`[C_{m+1}] ≅ L ⊗ [C_m]` in `H`.** -/
def cellStep : ob (cellC n (m + 1)) ≅ hoD.L ⊗ ob (cellC n m) :=
  let Qb := cofA (bM n m)
  let Qc := cofA (cM n m)
  let hQb := quotB_cof n m
  let hQc := quotC_cof n m
  let I0 := intervalSpectrum
  let e0 := intervalEnd 0
  let e1 := intervalEnd 1
  -- the cone of `kM` and its quotient
  let A1 : CofSp := ⟨attachedCone I0 e0 e1 (kM n m), attached_cof _ hQb hQc⟩
  let A2 : CofSp := ⟨cofA (kM n m), cofA_cof _ (kM_cof n m)⟩
  let A3 : CofSp := ⟨attachedCone I0 e0 e1 (0 : Qb ⟶ (0 : SymmetricSpectrum)), attached_cof _ hQb zero_cof⟩
  have hw : kM n m ≫ (0 : Qc ⟶ (0 : SymmetricSpectrum)) = 𝟙 Qb ≫ (0 : Qb ⟶ (0 : SymmetricSpectrum)) := by simp
  haveI : IsIso (attachedCollapse I0 e0 e1 (0 : Qb ⟶ (0 : SymmetricSpectrum))) :=
    StableAdams.PLocalPicardGroup.CoefficientModuleCofiber.isIso_attachedCollapse_zero I0 e0 e1 Qb
  cofibrantToMonoidalHo.mapIso (cofIso (X := cellC n (m + 1)) (Y := A2) (quotK_iso n m).symm) ≪≫
    (isoOfW (X := A1) (Y := A2) (cofiberAugmentation (kM n m))
      (cofiberAugmentation_weak _ hQb hQc (kM_cof n m))).symm ≪≫
    isoOfW (X := A1) (Y := A3) (attachedMap I0 e0 e1 (kM n m) (0 : Qb ⟶ (0 : SymmetricSpectrum)) (𝟙 Qb) 0 hw)
      (attachedMap_weak _ _ _ _ hw hQb hQc hQb zero_cof (WOmega.id_mem _) (quotC_weak n m)) ≪≫
    cofibrantToMonoidalHo.mapIso (cofIso (X := A3) (Y := CofBdry.SA (QbC n m))
      (asIso (attachedCollapse I0 e0 e1 (0 : Qb ⟶ (0 : SymmetricSpectrum))))) ≪≫
    CofBdry.suspH (QbC n m) ≪≫
    whiskerLeftIso hoD.L (cofibrantToMonoidalHo.mapIso (cofIso (X := QbC n m) (Y := cellC n m) (quotB_iso n m)))

/-! ### The zero-dimensional cell -/

def bdry0_initial : IsInitial (∂Δ[0] : SSet.{0}) :=
  (SSet.Subcomplex.isInitialBot (X := Δ[0])).ofIso (eqToIso (by rw [SSet.boundary_zero]))

def G_bdry0_initial : IsInitial ((G n).obj (∂Δ[0] : SSet.{0})) := (bdry0_initial).isInitialObj (G n) _

theorem cell0_square : IsPushout (aM n 0) (0 : _ ⟶ (0 : SymmetricSpectrum)) (𝟙 _) (0 : (0 : SymmetricSpectrum) ⟶ _) :=
  IsPushout.of_isColimit (c := PushoutCocone.mk (𝟙 _) 0 ((G_bdry0_initial n).hom_ext _ _))
    (PushoutCocone.IsColimit.mk _ (fun s => s.inl) (fun s => Category.id_comp _)
      (fun s => (isZero_zero _).eq_of_src _ _) (fun s m h1 _ => by simpa using h1))

/-- `C_0 ≅ G Δ[0]`. -/
def cell0Iso : cellM n 0 ≅ (G n).obj Δ[0] :=
  (IsPushout.of_hasPushout (aM n 0) (0 : _ ⟶ (0 : SymmetricSpectrum))).isoIsPushout _ _ (cell0_square n)

/-- `[C_0] ≅ [F_n S⁰]`. -/
def cell0H : ob (cellC n 0) ≅ ob (Fc n (𝟙_ PointedSSet.{0})) :=
  cofibrantToMonoidalHo.mapIso (cofIso (X := cellC n 0) (Y := Fc n (𝟙_ PointedSSet.{0}))
    (cell0Iso n ≪≫ (freeSpectrum n).mapIso uPlusIso.symm))

/-- `S(-n) ≅ [F_n S⁰]`. -/
def sNeg (k : ℕ) : hoD.S (-(k : ℤ)) ≅ ob (Fc k (𝟙_ PointedSSet.{0})) :=
  match k with
  | 0 => eqToIso (congrArg hoD.S (by simp)) ≪≫ posIso 0
  | k + 1 => eqToIso (congrArg hoD.S (by rfl : -(((k + 1 : ℕ) : ℤ)) = Int.negSucc k)) ≪≫ negIso (k + 1)

/-- **The cells are spheres**: `[C_m] ≅ S(m - n)` in `H`, for the cell `G Δ[m] / G ∂Δ[m]` of every generating
cofibration `arrI (n, m)`. -/
def cellSph (m : ℕ) : ob (cellC n m) ≅ hoD.S ((m : ℤ) - n) :=
  match m with
  | 0 => cell0H n ≪≫ (sNeg n).symm ≪≫ eqToIso (congrArg hoD.S (by simp))
  | m + 1 => cellStep n m ≪≫ whiskerLeftIso hoD.L (cellSph m) ≪≫
      (hoD.θh ((m : ℤ) - n) (((m + 1 : ℕ) : ℤ) - n) (by push_cast; ring)).symm

end StableAdams.PLocalPicardGroup.InvertibleSpectra.CellSusp
