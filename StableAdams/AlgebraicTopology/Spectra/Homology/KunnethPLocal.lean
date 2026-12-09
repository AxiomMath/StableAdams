module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.HomotopyCategory.Monoidal
public import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.Boundary
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.ZModFibrant
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mod-`p` homology inverts `p`-local equivalences; finite `p`-local cell spectra

For a prime `p` (including `p = 2`) and `k = ZMod p`:

* **`HAk_cof_local`**: for every cofibrant `X`, `QHk ⊗ X` has a `J_p`-fibrant `ω`-representative (from
  `modPCoefficient_jpFibrant`, `local_iff_unitX_WOmega` and the hexagon `unitX (A ⊗ B) = unitX A ▷ B ≫ α`);
* **`hmapA_bijective_of_WJp`**: **mod-`p` homology inverts every `p`-local equivalence** (`WJp p`), through
  `WOmega_of_WJp_of_local` — the covariant `Hk` invariance;
* **`kunJ_bijective_iff_of_WJp`**: the Künneth map and its product are `WJp`-invariant in both variables;
* **`IsLocFiniteCell p`**: finite `p`-local cells — canonical spheres, actual cell attachments, and `p`-local
  equivalences in either direction;
* **`IsLocFiniteRetract p X`**: `ℓ(QX)` is a retract in the actual `p`-local homotopy category
  `StableAdams.SmashingLocalization.HoMon.HoC (WJp p)` (actual `ell`) of `ℓ(QE)` for a finite local cell `E`.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-! ### Mod-`p` homology inverts `p`-local equivalences -/

theorem unitX_tensor (A B : SymmetricSpectrum) : unitX p (A ⊗ B) = unitX p A ▷ B ≫ (α_ (StableAdams.SmashingLocalization.Rp p) A B).hom := by
  unfold unitX
  rw [comp_whiskerRight, Category.assoc, associator_naturality_left, ← Category.assoc, leftUnitor_inv_whiskerRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem HAk_local : (Jp p).rlp (terminal.from (omegaRep.obj (HA k))) :=
  omegaRep_local_of_rlp_Jp p (StableAdams.EilenbergMacLaneRingSpectrum.modPCoefficient_jpFibrant p)

theorem QHAk_local : (Jp p).rlp (terminal.from (omegaRep.obj (cofRep.obj (HA k)))) :=
  (rlp_genJp_terminal_iff_of_levelW p (omegaRep.map (cofRepπ.app (HA k)))
    (levelW_omegaRep_map _ (q_WOmega _)) (omegaRep_levelKan _) (omegaRep_levelKan _)).2 (HAk_local p)

theorem unitX_QHAk : WOmega (unitX p (cofRep.obj (HA k))) :=
  (local_iff_unitX_WOmega p (cofRep_cofibrant _)).1 (QHAk_local p)

/-- **`QHk ⊗ X` is `p`-local for every cofibrant `X`.** -/
theorem HAk_cof_local {X : SymmetricSpectrum} (hX : genI.rlp.llp (initial.to X)) :
    (Jp p).rlp (terminal.from (omegaRep.obj (cofRep.obj (HA k) ⊗ X))) := by
  refine (local_iff_unitX_WOmega p (tensor_cof (cofRep_cofibrant _) hX)).2 ?_
  rw [unitX_tensor]
  exact WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof' hX _ (unitX_QHAk p)) (WOmega.of_iso _)

omit [Fact p.Prime] in
theorem cofRep_map_WJp' {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WJp p f) : WJp p (cofRep.map f) := by
  have h1 : WJp p (cofRep.map f ≫ cofRepπ.app Y) := by
    rw [cofRepπ.naturality f]
    exact (WJp p).comp_mem _ _ (WOmega_le_WJp p _ (q_WOmega X)) hf
  exact (WJp p).of_postcomp _ _ (WOmega_le_WJp p _ (q_WOmega Y)) h1

theorem QHAk_whisker_WOmega {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WJp p f) :
    WOmega (cofRep.obj (HA k) ◁ cofRep.map f) :=
  WOmega_of_WJp_of_local p _
    (whiskerLeft_WJp_of_cof p (cofRep_cofibrant _) _ (cofRep_cofibrant X) (cofRep_cofibrant Y) (cofRep_map_WJp' p f hf))
    (HAk_cof_local p (cofRep_cofibrant X)) (HAk_cof_local p (cofRep_cofibrant Y))

/-- **Mod-`p` homology inverts `p`-local equivalences**: for every `f ∈ WJp p` and every `n`, `H_n(f; 𝔽_p)` is
bijective. -/
theorem hmapA_bijective_of_WJp (n : ℤ) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WJp p f) :
    Function.Bijective (hmapA k n f) := by
  have hq : ∀ Z : SymmetricSpectrum, Function.Bijective
      ((trueGroups n).map (cofRepπ.app (HA k) ▷ cofRep.obj Z)) := fun Z =>
    Hom.trueGroups_bij _ (whiskerRight_WOmega_of_cof' (cofRep_cofibrant Z) _ (q_WOmega _)) n
  have hw := Hom.trueGroups_bij _ (QHAk_whisker_WOmega p f hf) n
  have sq : ∀ z, (trueGroups n).map (HA k ◁ cofRep.map f) ((trueGroups n).map (cofRepπ.app (HA k) ▷ cofRep.obj X) z) =
      (trueGroups n).map (cofRepπ.app (HA k) ▷ cofRep.obj Y)
        ((trueGroups n).map (cofRep.obj (HA k) ◁ cofRep.map f) z) := fun z =>
    Hom.tg_sq n _ _ _ _ (whisker_exchange _ _).symm z
  have e : (hmapA k n f : H k n X → H k n Y) = fun x =>
      (trueGroups n).map (cofRepπ.app (HA k) ▷ cofRep.obj Y) ((trueGroups n).map (cofRep.obj (HA k) ◁ cofRep.map f)
        ((Equiv.ofBijective _ (hq X)).symm x)) := by
    funext x
    rw [← sq]
    exact (congrArg _ ((Equiv.ofBijective _ (hq X)).apply_symm_apply x)).symm
  rw [e]
  exact (hq Y).comp (hw.comp (Equiv.ofBijective _ (hq X)).symm.bijective)

omit [Fact p.Prime] in
theorem tensorHom_WJp {X Y X' Y' : SymmetricSpectrum} (f : X ⟶ Y) (g : X' ⟶ Y') (hf : WJp p f) (hg : WJp p g) :
    WJp p (cofRep.map f ⊗ₘ cofRep.map g) := by
  rw [MonoidalCategory.tensorHom_def]
  exact (WJp p).comp_mem _ _
    (whiskerRight_WJp_of_cof p (cofRep_cofibrant X') _ (cofRep_cofibrant X) (cofRep_cofibrant Y)
      (cofRep_map_WJp' p f hf))
    (whiskerLeft_WJp_of_cof p (cofRep_cofibrant Y) _ (cofRep_cofibrant X') (cofRep_cofibrant Y')
      (cofRep_map_WJp' p g hg))

theorem tmapJ_bijective_of_WJp (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F') (hf : WJp p f)
    (hg : WJp p g) : Function.Bijective (tmapJ k n f g) := by
  have hc : ∀ j, Function.Bijective (TensorProduct.map (hmapA k (n - j) f) (hmapA k j g)) := fun j =>
    (TensorProduct.congr (LinearEquiv.ofBijective _ (hmapA_bijective_of_WJp p (n - j) f hf))
      (LinearEquiv.ofBijective _ (hmapA_bijective_of_WJp p j g hg))).bijective
  exact ⟨(DirectSum.lmap_injective _).2 fun j => (hc j).1, (DirectSum.lmap_surjective _).2 fun j => (hc j).2⟩

/-- **The Künneth map and its product are invariant under `p`-local equivalences in both variables.** -/
theorem kunJ_bijective_iff_of_WJp (n : ℤ) {E E' F F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F')
    (hf : WJp p f) (hg : WJp p g) :
    Function.Bijective (kunJ k n E F) ↔ Function.Bijective (kunJ k n E' F') :=
  bij_iff_of_square _ _ _ _ (tmapJ_bijective_of_WJp p n f g hf hg)
    (hmapA_bijective_of_WJp p n _ (tensorHom_WJp p f g hf hg))
    (fun x => LinearMap.congr_fun (kunJ_natural k n f g) x)

/-! ### Finite local cells -/

/-- **Finite `p`-local cell spectra**: canonical spheres, actual cell attachments along maps from canonical spheres,
and `p`-local equivalences (`WJp p`) in either direction. -/
inductive IsLocFiniteCell (p : ℕ) : SymmetricSpectrum → Prop
  | sphere (q : ℤ) : IsLocFiniteCell p (sph q)
  | attach {E : SymmetricSpectrum} (q : ℤ) (f : sph q ⟶ E) : IsLocFiniteCell p E → IsLocFiniteCell p (qcof f)
  | weq {E E' : SymmetricSpectrum} (w : E ⟶ E') : WJp p w → IsLocFiniteCell p E → IsLocFiniteCell p E'
  | weqInv {E E' : SymmetricSpectrum} (w : E' ⟶ E) : WJp p w → IsLocFiniteCell p E → IsLocFiniteCell p E'

/-! ### Finite local cell retracts -/

open HoMon

/-- The cofibrant replacement as an object of `SpC`. -/
abbrev cofObj (X : SymmetricSpectrum) : SpC := ⟨cofRep.obj X, cofRep_cofibrant X⟩

/-- **Finite local cell retracts**: `ℓ(QX)` is a retract in `HoC (WJp p)` of `ℓ(QE)` for a finite local cell `E`. -/
def IsLocFiniteRetract (p : ℕ) (X : SymmetricSpectrum) : Prop :=
  ∃ E : SymmetricSpectrum, IsLocFiniteCell p E ∧
    ∃ (i : (ell (WJp p)).obj (cofObj X) ⟶ (ell (WJp p)).obj (cofObj E))
      (r : (ell (WJp p)).obj (cofObj E) ⟶ (ell (WJp p)).obj (cofObj X)), i ≫ r = 𝟙 _

theorem isIso_ofHom_of_bijective {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (l : M →ₗ[k] N) (h : Function.Bijective l) : IsIso (ModuleCat.ofHom l) :=
  (ConcreteCategory.isIso_iff_bijective _).2 h

variable (F : SymmetricSpectrum) (n : ℤ)

end StableAdams.ConnectiveComplexKTheory.FieldKun
