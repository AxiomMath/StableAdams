module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.PLocalVanishing
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.StableEquivalence
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
public import StableAdams.AlgebraicTopology.Spectra.Homology.FundamentalClassStableGroup
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.PuppeExactAtCone
public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.StableHomotopyGroupEquiv
public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.SphereRepresentative
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceIffSmash
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# One step of the killing construction

For a cofibrant `M` and a map `w : W ⟶ P` of cofibrant spectra with actual mapping cone `C(w)`:

* **`cone_tensor_base_injective`**: if `π_i(M ⊗ W) = 0`, then `π_i(M ⊗ P) ⟶ π_i(M ⊗ C(w))` is injective;
* **`cone_tensor_subsingleton`**: if `π_q(M ◁ w)` is onto and `π_{q-1}(M ⊗ W) = 0`, then `π_q(M ⊗ C(w)) = 0`
  (true-group Puppe exactness `sym_target`, `sym_cone`, the cone–tensor identification `attIso`, and
  `suspTrueEquiv`);
* **`tensor_wedge_subsingleton`**: `π_i(M ⊗ ⋁_ι sph m) = 0` when `π_{i-m} M = 0` and `M ⊗ -` lands in `p`-local
  spectra on cofibrant inputs;
* **`Stage`**, **`Stage.next`**: for a cofibrant `J_p`-fibrant `P`, the actual wedge
  `Stage.w : ⋁_{x ∈ π_m P} sph m ⟶ P` of chosen sphere representatives, its cone and the `J_p`-fibrant
  replacement `P' = Q_{J_p} C(w)`, again cofibrant and `J_p`-fibrant; **`Stage.next_conn`**: if `π_q P = 0`
  for `q < m`, then `π_q P' = 0` for `q ≤ m`.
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
open StableAdams.ConnectiveComplexKTheory.ModStab CellSusp StableAdams.PLocalPicardGroup.FilteredStable

abbrev cA {A B : SymmetricSpectrum} (h : A ⟶ B) : SymmetricSpectrum :=
  attachedCone intervalSpectrum (intervalEnd 0) (intervalEnd 1) h

abbrev bA {A B : SymmetricSpectrum} (h : A ⟶ B) : B ⟶ cA h :=
  attachedBase intervalSpectrum (intervalEnd 0) (intervalEnd 1) h

/-! ### The cone lemmas -/

section Cone

variable {M : SymmetricSpectrum} (hM : IsCof M) {W P : SymmetricSpectrum} (hW : IsCof W) (hP : IsCof P)
  (w : W ⟶ P)

include hM hW hP in
theorem cone_tensor_base_injective (i : ℤ) (h0 : Subsingleton ((trueGroups i).obj (M ⊗ W))) :
    Function.Injective ((trueGroups i).map (M ◁ bA w)) := by
  have ex := LesTarget.sym_target (tensor_cof hM hW) (tensor_cof hM hP) (M ◁ w) i
  have hb : Function.Injective ((trueGroups i).map (bA (M ◁ w))) := by
    refine (injective_iff_map_eq_zero ((trueGroups i).map (bA (M ◁ w))).hom).2 fun x hx => ?_
    obtain ⟨z, rfl⟩ := (ex x).1 hx
    rw [@Subsingleton.elim _ h0 z 0, map_zero]
  have hiso : Function.Injective ((trueGroups i).map (TensorCone.attIso M w).hom) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1
  have e : M ◁ bA w = bA (M ◁ w) ≫ (TensorCone.attIso M w).hom := (TensorCone.attIso_base M w).symm
  intro x y hxy
  rw [e, Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hxy
  exact hb (hiso hxy)

include hM hW hP in
theorem cone_tensor_subsingleton (q : ℤ) (hs : Function.Surjective ((trueGroups q).map (M ◁ w)))
    (h1 : Subsingleton ((trueGroups (q - 1)).obj (M ⊗ W))) :
    Subsingleton ((trueGroups q).obj (M ⊗ cA w)) := by
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
  have h1' : Subsingleton ((trueGroups n).obj (M ⊗ W)) := by simpa using h1
  have hMW := tensor_cof hM hW
  have hMP := tensor_cof hM hP
  have hS : Subsingleton ((trueGroups (n + 1)).obj (SA ⟨M ⊗ W, hMW⟩).obj) :=
    (suspTrueEquiv n ⟨M ⊗ W, hMW⟩).toEquiv.subsingleton_congr.2 h1'
  have ex1 := LesTarget.sym_target hMW hMP (M ◁ w) (n + 1)
  have ex2 := LesCone.sym_cone hMW hMP (M ◁ w) (n + 1)
  have hz : ∀ x : (trueGroups (n + 1)).obj (cA (M ◁ w)), x = 0 := by
    intro x
    have hc : (trueGroups (n + 1)).map
        (attachedCollapse intervalSpectrum (intervalEnd 0) (intervalEnd 1) (M ◁ w)) x = 0 :=
      @Subsingleton.elim _ hS _ _
    obtain ⟨y, rfl⟩ := (ex2 x).1 hc
    obtain ⟨z, rfl⟩ := hs y
    exact (ex1 _).2 ⟨z, rfl⟩
  have hsub : Subsingleton ((trueGroups (n + 1)).obj (cA (M ◁ w))) := ⟨fun x y => (hz x).trans (hz y).symm⟩
  exact ((trueGroups (n + 1)).mapIso (TensorCone.attIso M w)).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.1
    hsub

end Cone

/-! ### Wedges after tensoring -/

variable (p : ℕ)

theorem sph_cof (m : ℤ) : IsCof (sph m) := (Fs m).property

theorem wedge_cof (ι : Type) (m : ℤ) : IsCof (∐ fun _ : ι => sph m) := sigma_cof _ fun _ => sph_cof m

/-- **`π_i(M ⊗ ⋁_ι sph m) = 0` when `π_{i-m} M = 0`.** -/
theorem tensor_wedge_subsingleton (M : CofSp) (hML : ∀ Y : SymmetricSpectrum, IsCof Y → IsPLoc p (M.obj ⊗ Y))
    (ι : Type) {i m : ℤ} (h : Subsingleton ((trueGroups (i - m)).obj M.obj)) :
    Subsingleton ((trueGroups i).obj (M.obj ⊗ ∐ fun _ : ι => sph m)) := by
  let g : ι → SymmetricSpectrum := fun _ => M.obj ⊗ sph m
  have hg : ∀ j, GoodT i (g j) := fun _ => ⟨tensor_cof M.property (sph_cof m), tensor_sph_subsingleton M h⟩
  have hloc : ∀ s : Finset (Discrete ι), IsPLoc p (∐ fun x : s => g x.1.as) := fun s =>
    IsPLoc.of_iso p (PreservesCoproduct.iso (tensorLeft M.obj) (fun _ : s => sph m))
      (hML _ (sigma_cof _ fun _ => sph_cof m))
  let e := PreservesCoproduct.iso (tensorLeft M.obj) (fun _ : ι => sph m)
  have hloc' : IsPLoc p (∐ g) := IsPLoc.of_iso p e (hML _ (wedge_cof ι m))
  have hs := sigma_true_subsingleton p i g hg hloc hloc'
  exact ((trueGroups i).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 hs

/-! ### `p`-local sphere tensors -/

theorem Rp_tensor_loc (Y : SymmetricSpectrum) (hY : IsCof Y) : IsPLoc p (Rp p ⊗ Y) := smash_omega_local p hY

/-- `π_q(Rp ⊗ P) ≅ π_q P` for a cofibrant `J_p`-fibrant `P` (the actual unit `P ⟶ S_(p) ⊗ P`). -/
theorem unitX_WOmega {P : SymmetricSpectrum} (hP : IsCof P) (hPf : (Jp p).rlp (terminal.from P)) :
    WOmega (unitX p P) :=
  WOmega_of_WJp_of_local p _ (unitX_WJp p hP) (omegaRep_local_of_rlp_Jp p hPf) (smash_omega_local p hP)

theorem unitX_natural {X Y : SymmetricSpectrum} (f : X ⟶ Y) : f ≫ unitX p Y = unitX p X ≫ Rp p ◁ f := by
  unfold unitX
  rw [← Category.assoc, leftUnitor_inv_naturality, Category.assoc, Category.assoc, whisker_exchange]

theorem uJp_cof (X : SymmetricSpectrum) : genI.rlp.llp ((u (arrJpAll p)).app X) :=
  (llp_rlp_genJp_le_cof_inf_WJp p _ (by have h := u_llp (arrJpAll p) X; rw [ofHoms_arrJpAll] at h; exact h)).1

/-! ### The killing step -/

/-- The data of a stage: cofibrant and `J_p`-fibrant. -/
structure Stage where
  obj : SymmetricSpectrum
  cof : IsCof obj
  fib : (Jp p).rlp (terminal.from obj)

variable {p}

theorem Stage.fibJ (P : Stage p) : J.rlp (terminal.from P.obj) :=
  MorphismProperty.antitone_rlp (J_le_Jp' p) _ P.fib

/-- The chosen sphere representative of a class. -/
def Stage.rep (P : Stage p) (m : ℤ) (x : (trueGroups m).obj P.obj) : sph m ⟶ P.obj :=
  Classical.choose (exists_sph_rep ⟨P.obj, P.cof⟩ P.fibJ m x)

theorem Stage.rep_spec (P : Stage p) (m : ℤ) (x : (trueGroups m).obj P.obj) :
    (trueGroups m).map (P.rep m x) (fundT m) = x :=
  Classical.choose_spec (exists_sph_rep ⟨P.obj, P.cof⟩ P.fibJ m x)

/-- The wedge of all classes of `π_m P`. -/
abbrev Stage.W (P : Stage p) (m : ℤ) : SymmetricSpectrum := ∐ fun _ : (trueGroups m).obj P.obj => sph m

/-- **The actual wedge map** `⋁_{x ∈ π_m P} sph m ⟶ P`. -/
def Stage.w (P : Stage p) (m : ℤ) : P.W m ⟶ P.obj := Sigma.desc (P.rep m)

/-- **The next stage** `Q_{J_p} C(w)`. -/
def Stage.next (P : Stage p) (m : ℤ) : Stage p where
  obj := (Q (arrJpAll p)).obj (cA (P.w m))
  cof := by
    change genI.rlp.llp (initial.to _)
    rw [show initial.to ((Q (arrJpAll p)).obj (cA (P.w m))) =
      initial.to (cA (P.w m)) ≫ (u (arrJpAll p)).app _ from initial.hom_ext _ _]
    exact genI.rlp.llp.comp_mem _ _ (attached_cof _ (wedge_cof _ m) P.cof) (uJp_cof p _)
  fib := QJp_rlp p _

/-- The stage map `P ⟶ C(w) ⟶ Q_{J_p} C(w)`. -/
def Stage.toNext (P : Stage p) (m : ℤ) : P.obj ⟶ (P.next m).obj :=
  bA (P.w m) ≫ (u (arrJpAll p)).app _

/-- **The wedge is onto `π_m`** after tensoring with `S_(p)`. -/
theorem Stage.w_surjective (P : Stage p) (m : ℤ) : Function.Surjective ((trueGroups m).map (Rp p ◁ P.w m)) := by
  intro y
  have hb := Hom.trueGroups_bij _ (unitX_WOmega p P.cof P.fib) m
  obtain ⟨x, rfl⟩ := hb.2 y
  have e : Sigma.ι (fun _ => sph m) x ≫ unitX p (P.W m) ≫ Rp p ◁ P.w m = P.rep m x ≫ unitX p P.obj := by
    rw [← unitX_natural, ← Category.assoc, Stage.w, Sigma.ι_desc]
  refine ⟨(trueGroups m).map (unitX p (P.W m)) ((trueGroups m).map (Sigma.ι (fun _ => sph m) x) (fundT m)), ?_⟩
  rw [Hom.tg_comp, Hom.tg_comp, e, ← Hom.tg_comp, Stage.rep_spec]

/-- **The killing step**: the next stage has vanishing `π_q` for `q ≤ m`. -/
theorem Stage.next_conn (P : Stage p) (m : ℤ) (hP : ∀ q < m, Subsingleton ((trueGroups q).obj P.obj)) :
    ∀ q ≤ m, Subsingleton ((trueGroups q).obj (P.next m).obj) := by
  intro q hq
  have hCcof : IsCof (cA (P.w m)) := attached_cof _ (wedge_cof _ m) P.cof
  -- `π_q(Rp ⊗ P) ≅ π_q P`
  have hRP : ∀ q < m, Subsingleton ((trueGroups q).obj (Rp p ⊗ P.obj)) := fun q hq =>
    subsingleton_of_bijective _ (Hom.trueGroups_bij _ (unitX_WOmega p P.cof P.fib) q) (hP q hq)
  have hs : Function.Surjective ((trueGroups q).map (Rp p ◁ P.w m)) := by
    rcases lt_or_eq_of_le hq with hlt | heq
    · intro y
      exact ⟨0, @Subsingleton.elim _ (hRP q hlt) _ _⟩
    · rw [heq]; exact P.w_surjective m
  have h1 : Subsingleton ((trueGroups (q - 1)).obj (Rp p ⊗ P.W m)) :=
    tensor_wedge_subsingleton p (RpC p) (Rp_tensor_loc p) _
      (Rp_trueGroups_subsingleton p (q - 1 - m) (by omega))
  have hC : Subsingleton ((trueGroups q).obj (Rp p ⊗ cA (P.w m))) :=
    cone_tensor_subsingleton (Rp_cof p) (wedge_cof _ m) P.cof (P.w m) q hs h1
  -- `p`-local vanishing of the cone, then of the replacement
  have hw : WOmega (Rp p ◁ cofRepπ.app (cA (P.w m))) := whiskerLeft_WOmega_of_cof' (Rp_cof p) _ (q_WOmega _)
  have hl : Subsingleton (lpi p q (cA (P.w m))) :=
    subsingleton_of_bijective_inv _ (Hom.trueGroups_bij _ hw q) hC
  have hPV : PV p q (cA (P.w m)) := (PV_iff_lpi p q _).2 hl
  have hPV' : PV p q (P.next m).obj := (PV_iff_of_WJp p _ (uJp_WJp p _) q).1 hPV
  exact (PV_iff_true p q (omegaRep_local_of_rlp_Jp p (P.next m).fib)).1 hPV'

end StableAdams.PLocalPicardGroup.InvertibleSpectra
