module

public import StableAdams.AlgebraicTopology.Spectra.FiniteCell.CellComplexHomology
public import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethSmashSequence
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.FiveLemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Spectra.Homology.LongExactSequence.BoundaryNaturality
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FirstFactorScalar
import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethTensorSequence
import StableAdams.AlgebraicTopology.Spectra.Homology.TensorRankOne
import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethPLocal
import StableAdams.AlgebraicTopology.Spectra.Homology.KunnethSphere
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The field Künneth theorem on the cell model, and the mod-`p` homology line of invertible spectra

For a prime `p` (including `p = 2`), `k = ZMod p` and `fieldKunMap p n X F`:

* **`rho_hmapA`**, **`hEF_G`**, **`tmapH_G`**: the `H`-level maps of a point-set map are the actual induced maps;
* **`kunJ_zero_bijective`**: Künneth for a zero spectrum (`hom_isZero_of_weak`);
* **`kunJ_cellTarget_bijective`**: **the cell-target step** — for `j : E ⟶ E'` with `[Q(C j)] ≅ S q`, Künneth for
  `E` gives Künneth for `E'`, by the five lemma on the shifted window
  `H(C)_{b+2} →∂ H(E)_{b+1} →j H(E')_{b+1} →ψ H(C)_{b+1} →∂ H(E)_b` of the same long exact sequences
  (`srcLes_*`, `efLes_*`), with `ψ = [qE']⁻¹ ≫ [incl j]` and the boundary squares `kunJ_bdry_square`;
* **`kunJ_locCellCx_bijective`**: by induction on `StableAdams.PLocalPicardGroup.InvertibleSpectra.IsLocCellCx`;
* **`fieldKunMap_locCellRetract_bijective`**: for `IsLocCellRetract` (an `H`-presented retraction
  composing to the actual central unit `locUnitH`), through `H`-naturality and the `WJp` invariance of the unit;
* **`hHP`**, **`hEquivP`**, **`invTargetP`**: mod-`p` homology on the actual `HP p` (lift along `obPF p`), and the
  tensor-inverse comparison `H_n(QX ⊗ QY) ≃ₗ H_n(𝕊)` from `e : obP(QcF X) ⊗ obP(QcF Y) ≅ 𝟙` through the actual
  `μ` and `ε` of `obPF p`;
* **`homologyLine_HP`**: **for `e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)` there is a unique `d : ℤ` with
  `H_d(X; 𝔽_p) ≃ₗ 𝔽_p`, all other `H_i(X; 𝔽_p) = 0`, `H_{-d}(Y; 𝔽_p) ≃ₗ 𝔽_p` and all other `H_j(Y; 𝔽_p) = 0`**,
  from `invertible_isLocCellRetract` and the Künneth theorem above.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra TensorProduct MonObj
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.FieldKun

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct
open StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry
open StableAdams.SmashingLocalization StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.IntervalObjectMappingCone
open StableAdams.PLocalPicardGroup.InvertibleSpectra (IsLocCellCx IsLocCellRetract locUnitH obP obPF HP cofLocW
  invertible_isLocCellRetract zero_homology_subsingleton qsphIso unitHomology_subsingleton)

attribute [local instance] stableModelStructure

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

variable (p : ℕ) [Fact p.Prime]

local notation "k" => ZMod p

/-! ### `H`-level maps of point-set maps -/

set_option backward.isDefEq.respectTransparency true in
omit [Fact p.Prime] in
theorem cofHom_whisker_hom {X Y : SymmetricSpectrum} (g : X ⟶ Y) (F : SymmetricSpectrum) :
    (Hom.Kq (HA k) ◁ (Hom.qmap g ▷ Hom.Kq F)).hom = cofRep.obj (HA k) ◁ (cofRep.map g ▷ cofRep.obj F) :=
  rfl

omit [Fact p.Prime] in
theorem mu_square {X Y : SymmetricSpectrum} (g : X ⟶ Y) (F : SymmetricSpectrum) :
    (ob (Hom.Kq (HA k)) ◁ (μI (Hom.Kq X) (Hom.Kq F)).hom ≫ (μI (Hom.Kq (HA k)) (Hom.EFc X F)).hom) ≫
        cofibrantToMonoidalHo.map (Hom.Kq (HA k) ◁ (Hom.qmap g ▷ Hom.Kq F)) =
      ob (Hom.Kq (HA k)) ◁ (G g ▷ ob (Hom.Kq F)) ≫
        (ob (Hom.Kq (HA k)) ◁ (μI (Hom.Kq Y) (Hom.Kq F)).hom ≫ (μI (Hom.Kq (HA k)) (Hom.EFc Y F)).hom) := by
  have h2 := Hom.μI_natural (𝟙 (Hom.Kq (HA k))) (Hom.qmap g ▷ Hom.Kq F)
  have h1 := Hom.μI_natural (Hom.qmap g) (𝟙 (Hom.Kq F))
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_tensorHom, MonoidalCategory.id_tensorHom] at h2
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h1
  rw [Category.assoc, ← h2, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← h1,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- **`ρ` is natural for point-set maps in the first variable.** -/
theorem rho_hmapA' (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (g : X ⟶ Y)
    (z : H k n (Hom.EF X F)) :
    rhoE k n Y F (hmapA k n (cofRep.map g ▷ cofRep.obj F) z) =
      pmap n (ob (Hom.Kq (HA k)) ◁ (G g ▷ ob (Hom.Kq F))) (rhoE k n X F z) := by
  unfold rhoE
  rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_eq, clsTE_apply]
  set w := (clsTE k n X F).symm (Hom.wq (HA k) n X F z) with hw'
  have hw : Hom.clsT (HA k) n X F w = Hom.wq (HA k) n X F z := by
    rw [← clsTE_apply, hw', AddEquiv.apply_symm_apply]
  rw [Hom.wq_apply, hmapA_eq]
  change (trueGroups n).map (HA k ◁ cofRepπ.app (Hom.EF Y F))
    ((trueGroups n).map (HA k ◁ cofRep.map (cofRep.map g ▷ cofRep.obj F)) z) = _
  rw [Hom.q_whisker, ← Hom.wq_apply, ← hw]
  unfold Hom.clsT
  have sq : cofRepπ.app (HA k) ▷ Hom.EF X F ≫ HA k ◁ (cofRep.map g ▷ cofRep.obj F) =
      (Hom.Kq (HA k) ◁ (Hom.qmap g ▷ Hom.Kq F)).hom ≫ cofRepπ.app (HA k) ▷ Hom.EF Y F :=
    (whisker_exchange _ _).symm.trans (congrArg (· ≫ _) (cofHom_whisker_hom p g F).symm)
  refine (Hom.tg_sq n _ _ _ _ sq _).trans (congrArg _ ?_)
  refine (Φ0_natural n _ _).symm.trans (congrArg _ ?_)
  rw [← pmap_comp, ← pmap_comp, mu_square]

theorem rho_hmapA (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (g : X ⟶ Y) (z : H k n (Hom.EF X F)) :
    rhoE k n Y F (hmapA k n (cofRep.map g ⊗ₘ cofRep.map (𝟙 F)) z) =
      pmap n (ob (Hom.Kq (HA k)) ◁ (G g ▷ ob (Hom.Kq F))) (rhoE k n X F z) := by
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.tensorHom_id]
  exact rho_hmapA' p n F g z

theorem hEF_G (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (g : X ⟶ Y) (z : H k n (Hom.EF X F)) :
    hEF p n F (G g) z = hmapA k n (cofRep.map g ⊗ₘ cofRep.map (𝟙 F)) z :=
  hEF_ext p n F _ _ _ (rho_hmapA p n F g z)

theorem tmapH_G (n : ℤ) {X Y : SymmetricSpectrum} (F : SymmetricSpectrum) (g : X ⟶ Y)
    (t : DirectSum ℤ fun j => H k (n - j) X ⊗[k] H k j F) : tmapH p n F (G g) t = tmapJ k n g (𝟙 F) t := by
  have e : tmapH p n F (G g) = tmapJ k n g (𝟙 F) := by
    refine DirectSum.linearMap_ext k fun j => TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.comp_apply, tmapH, tmapJ, DirectSum.lmap_lof, LinearMap.rTensor_tmul,
      TensorProduct.map_tmul]
    rw [hH_qmap, hmapA_id]
  exact LinearMap.congr_fun e t

/-! ### Bijectivity along `H`-isomorphisms -/

/-- Exactness of a pair is preserved when the middle term is reparametrized by an `H`-isomorphism. -/
theorem exact_of_middle_iso {A B B' C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B'] [AddCommGroup C]
    (f : A → B) (g : B → C) (f' : A → B') (g' : B' → C) (e : B' → B) (ei : B → B') (_h1 : ∀ b, e (ei b) = b)
    (h2 : ∀ b, ei (e b) = b) (hf : ∀ a, f a = e (f' a)) (hg : ∀ b, g' b = g (e b)) (h : Function.Exact f g) :
    Function.Exact f' g' := by
  intro b
  rw [hg, h (e b)]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by have := congrArg ei ha; rwa [hf, h2, h2] at this⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, hf a⟩

/-! ### The zero spectrum -/

omit [Fact p.Prime] in
theorem EF_zero_WOmega {E : SymmetricSpectrum} (hE : IsZero E) (F : SymmetricSpectrum) :
    WOmega (0 : Hom.EF E F ⟶ (0 : SymmetricSpectrum)) := by
  have hz : IsZero ((0 : SymmetricSpectrum) ⊗ cofRep.obj F) :=
    (TensorCone.tensor_zero_isZero (cofRep.obj F)).of_iso (β_ _ _)
  have h1 : WOmega (cofRepπ.app E ≫ hE.isoZero.hom) :=
    WOmega.comp_mem _ _ (q_WOmega E) (WOmega.of_iso _)
  have h2 : WOmega ((cofRepπ.app E ≫ hE.isoZero.hom) ▷ cofRep.obj F ≫ hz.isoZero.hom) :=
    WOmega.comp_mem _ _ (whiskerRight_WOmega_of_cof' (cofRep_cofibrant F) _ h1) (WOmega.of_iso _)
  rwa [(isZero_zero SymmetricSpectrum).eq_of_tgt ((cofRepπ.app E ≫ hE.isoZero.hom) ▷ cofRep.obj F ≫ hz.isoZero.hom) 0]
    at h2

/-- **Künneth for a zero spectrum.** -/
theorem kunJ_zero_bijective {E : SymmetricSpectrum} (hE : IsZero E) (F : SymmetricSpectrum) (n : ℤ) :
    Function.Bijective (kunJ k n E F) := by
  have hT : Subsingleton (H k n (Hom.EF E F)) :=
    AddCommGrpCat.isZero_iff_subsingleton.1
      (hom_isZero_of_weak (HA k) n (tensor_cof (cofRep_cofibrant E) (cofRep_cofibrant F)) (EF_zero_WOmega hE F))
  have hS : Subsingleton (DirectSum ℤ fun j => H k (n - j) E ⊗[k] H k j F) := by
    have : ∀ j, Subsingleton (H k (n - j) E ⊗[k] H k j F) := fun j => by
      have := zero_homology_subsingleton k (n - j) hE
      exact tensor_subsingleton_left
    refine ⟨fun a b => ?_⟩
    have h0 : ∀ c : DirectSum ℤ fun j => H k (n - j) E ⊗[k] H k j F, c = 0 := fun c => by
      induction c using DirectSum.induction_on with
      | zero => rfl
      | of i t => rw [Subsingleton.elim t 0, map_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h0 a, h0 b]
  exact ⟨fun a b _ => Subsingleton.elim a b, fun z => ⟨0, Subsingleton.elim _ _⟩⟩

/-! ### The cell-target step -/

section CellStep

variable {E E' : SymmetricSpectrum} (j : E ⟶ E') (F : SymmetricSpectrum)

/-- `[Q(QX)] ≅ [QX]` along `Q(q_X)`. -/
def uP (X : SymmetricSpectrum) : ob (Hom.Kq (cofRep.obj X)) ≅ ob (Hom.Kq X) :=
  isoOfW (X := Hom.Kq (cofRep.obj X)) (Y := Hom.Kq X) (cofRep.map (cofRepπ.app X))
    (cofRep_map_WOmega _ (q_WOmega X))

omit [Fact p.Prime] in
theorem uP_hom (X : SymmetricSpectrum) : (uP X).hom = G (cofRepπ.app X) := rfl

omit [Fact p.Prime] in
theorem G_comp {X Y Z : SymmetricSpectrum} (a : X ⟶ Y) (b : Y ⟶ Z) : G a ≫ G b = G (a ≫ b) := by
  simp only [G, Hom.qmap, ← Functor.map_comp, Hom.cofHom_comp]

omit [Fact p.Prime] in
theorem sqP : G (cofRep.map j) ≫ (uP E').hom = (uP E).hom ≫ G j := by
  rw [uP_hom, uP_hom, G_comp, G_comp, cofRepπ.naturality, Functor.id_map]

omit [Fact p.Prime] in
theorem sqP_inv : (uP E).inv ≫ G (cofRep.map j) = G j ≫ (uP E').inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← sqP, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- `ψ : [QE'] ⟶ [Q(C j)]`, the inclusion of `E'` into the cofiber in `H`. -/
abbrev psi : ob (Hom.Kq E') ⟶ ob (Hom.Kq (qcof j)) := (uP E').inv ≫ G (incl j)

theorem srcLes_mid (m : ℤ) : Function.Exact (tmapH p m F (G j)) (tmapH p m F (psi j)) := by
  refine exact_of_middle_iso (fun a => tmapH p m F (G (cofRep.map j)) (tmapH p m F (uP E).inv a))
    (tmapH p m F (G (incl j))) (tmapH p m F (G j)) (tmapH p m F (psi j)) (tmapH p m F (uP E').inv) (tmapH p m F (uP E').hom)
    (fun b => by rw [← tmapH_comp, Iso.hom_inv_id, tmapH_id]) (fun b => by rw [← tmapH_comp, Iso.inv_hom_id, tmapH_id])
    (fun a => by beta_reduce; rw [← tmapH_comp, ← tmapH_comp, sqP_inv]) (fun b => by rw [psi, tmapH_comp]) ?_
  have T := srcLes_target p j F m
  intro y
  rw [T y]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨tmapH p m F (uP E).hom a, by beta_reduce; rw [← tmapH_comp, ← tmapH_comp, Iso.hom_inv_id_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

theorem srcLes_right (b : ℤ) : Function.Exact (tmapH p (b + 1) F (psi j)) (tbdry p b F (δH j)) := by
  have T := srcLes_cone p j F b
  intro y
  have e : tmapH p (b + 1) F (psi j) = (tmapH p (b + 1) F (G (incl j))).comp (tmapH p (b + 1) F (uP E').inv) := by
    exact LinearMap.ext fun t => by rw [LinearMap.comp_apply, ← tmapH_comp]
  rw [e, T y]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨tmapH p (b + 1) F (uP E').hom a, by
      rw [LinearMap.comp_apply, ← tmapH_comp, ← tmapH_comp, Iso.hom_inv_id_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

theorem efLes_mid (m : ℤ) : Function.Exact (hEF p m F (G j)) (hEF p m F (psi j)) := by
  refine exact_of_middle_iso (fun a => hEF p m F (G (cofRep.map j)) (hEF p m F (uP E).inv a))
    (hEF p m F (G (incl j))) (hEF p m F (G j)) (hEF p m F (psi j)) (hEF p m F (uP E').inv) (hEF p m F (uP E').hom)
    (fun b => by rw [← hEF_comp, Iso.hom_inv_id, hEF_id]) (fun b => by rw [← hEF_comp, Iso.inv_hom_id, hEF_id])
    (fun a => by beta_reduce; rw [← hEF_comp, ← hEF_comp, sqP_inv]) (fun b => by rw [psi, hEF_comp]) ?_
  have T := efLes_target p j F m
  intro y
  rw [T y]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨hEF p m F (uP E).hom a, by beta_reduce; rw [← hEF_comp, ← hEF_comp, Iso.hom_inv_id_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, rfl⟩

theorem efLes_right (b : ℤ) : Function.Exact (hEF p (b + 1) F (psi j)) (Dbdry p b F (δH j)) := by
  have T := efLes_cone p j F b
  intro y
  have e : ∀ t, hEF p (b + 1) F (psi j) t = hEF p (b + 1) F (G (incl j)) (hEF p (b + 1) F (uP E').inv t) := by
    intro t; rw [psi, hEF_comp]
  rw [T y]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨hEF p (b + 1) F (uP E').hom a, by rw [e, ← hEF_comp, ← hEF_comp, Iso.hom_inv_id_assoc]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (e a).symm⟩

theorem hd1 (b : ℤ) : (Dbdry p (b + 1) F (δH j)).comp (kunJ k (b + 1 + 1) (qcof j) F).toAddMonoidHom =
    (kunJ k (b + 1) E F).toAddMonoidHom.comp (tbdry p (b + 1) F (δH j)).toAddMonoidHom :=
  AddMonoidHom.ext fun t => (kunJ_bdry_square p (b + 1) F (δH j) t).symm

theorem hd2 (b : ℤ) : (hEF p (b + 1) F (G j)).toAddMonoidHom.comp (kunJ k (b + 1) E F).toAddMonoidHom =
    (kunJ k (b + 1) E' F).toAddMonoidHom.comp (tmapH p (b + 1) F (G j)).toAddMonoidHom :=
  AddMonoidHom.ext fun t => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
      LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe]
    exact (kunJ_hH_natural p (b + 1) F _ t).symm

theorem hd3 (b : ℤ) : (hEF p (b + 1) F (psi j)).toAddMonoidHom.comp (kunJ k (b + 1) E' F).toAddMonoidHom =
    (kunJ k (b + 1) (qcof j) F).toAddMonoidHom.comp (tmapH p (b + 1) F (psi j)).toAddMonoidHom :=
  AddMonoidHom.ext fun t => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe,
      LinearMap.toAddMonoidHom_coe, LinearMap.toAddMonoidHom_coe]
    exact (kunJ_hH_natural p (b + 1) F _ t).symm

theorem hd4 (b : ℤ) : (Dbdry p b F (δH j)).comp (kunJ k (b + 1) (qcof j) F).toAddMonoidHom =
    (kunJ k b E F).toAddMonoidHom.comp (tbdry p b F (δH j)).toAddMonoidHom :=
  AddMonoidHom.ext fun t => (kunJ_bdry_square p b F (δH j) t).symm

theorem kunJ_cellTarget_step (b : ℤ) (i1 : Function.Surjective (kunJ k (b + 1 + 1) (qcof j) F))
    (i2 : Function.Bijective (kunJ k (b + 1) E F)) (i4 : Function.Bijective (kunJ k (b + 1) (qcof j) F))
    (i5 : Function.Injective (kunJ k b E F)) : Function.Bijective (kunJ k (b + 1) E' F) :=
  AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (tbdry p (b + 1) F (δH j)).toAddMonoidHom (tmapH p (b + 1) F (G j)).toAddMonoidHom
    (tmapH p (b + 1) F (psi j)).toAddMonoidHom (tbdry p b F (δH j)).toAddMonoidHom
    (Dbdry p (b + 1) F (δH j)) (hEF p (b + 1) F (G j)).toAddMonoidHom
    (hEF p (b + 1) F (psi j)).toAddMonoidHom (Dbdry p b F (δH j))
    (kunJ k (b + 1 + 1) (qcof j) F).toAddMonoidHom (kunJ k (b + 1) E F).toAddMonoidHom
    (kunJ k (b + 1) E' F).toAddMonoidHom (kunJ k (b + 1) (qcof j) F).toAddMonoidHom (kunJ k b E F).toAddMonoidHom
    (hd1 p j F b) (hd2 p j F b) (hd3 p j F b) (hd4 p j F b)
    (srcLes_source p j F (b + 1)) (srcLes_mid p j F (b + 1)) (srcLes_right p j F b)
    (efLes_source p j F (b + 1)) (efLes_mid p j F (b + 1)) (efLes_right p j F b) i1 i2 i4 i5

/-- **The cell-target step**: Künneth for `E` and a sphere cofiber `[Q(C j)] ≅ S q` give Künneth for `E'`. -/
theorem kunJ_cellTarget_bijective (q : ℤ) (he : ob (Hom.Kq (qcof j)) ≅ hoD.S q)
    (hE : ∀ n, Function.Bijective (kunJ k n E F)) : ∀ n, Function.Bijective (kunJ k n E' F) := by
  have hC : ∀ n, Function.Bijective (kunJ k n (qcof j) F) := fun n =>
    (kunJ_bijective_iff_of_iso p n F (he ≪≫ (qsphIso q).symm)).2 (kunJ_sph_bijective p q F n)
  intro n
  obtain ⟨b, rfl⟩ : ∃ b, n = b + 1 := ⟨n - 1, by omega⟩
  exact kunJ_cellTarget_step p j F b (hC _).2 (hE _) (hC _) (hE b).1

end CellStep

/-! ### The cell model -/

/-- **The field Künneth map for finite cell spectra in cofiber-sequence form.** -/
theorem kunJ_locCellCx_bijective {E : SymmetricSpectrum} (h : IsLocCellCx p E) (F : SymmetricSpectrum) :
    ∀ n, Function.Bijective (kunJ k n E F) := by
  induction h with
  | zero hE => exact kunJ_zero_bijective p hE F
  | @cell E E' j q he _ ih =>
    obtain ⟨e⟩ := he
    exact kunJ_cellTarget_bijective p j F q e ih
  | @weq E E' w hw _ ih =>
    exact fun n => (kunJ_bijective_iff_of_WJp p n w (𝟙 F) hw (WJp.id p F)).1 (ih n)
  | @weqInv E E' w hw _ ih =>
    exact fun n => (kunJ_bijective_iff_of_WJp p n w (𝟙 F) hw (WJp.id p F)).2 (ih n)

/-- **Retract transfer along an `H`-presented retraction composing to the actual central unit.** -/
theorem kunJ_bijective_of_locRetract (n : ℤ) {X L : SymmetricSpectrum} (F : SymmetricSpectrum)
    (i : ob (Hom.Kq X) ⟶ ob (Hom.Kq L)) (r : ob (Hom.Kq L) ⟶ ob (Hom.Kq (Lc p X))) (hir : i ≫ r = locUnitH p X)
    (hL : Function.Bijective (kunJ k n L F)) : Function.Bijective (kunJ k n X F) := by
  have hT : Function.Bijective (tmapH p n F (i ≫ r)) := by
    have e : (tmapH p n F (i ≫ r) : _ → _) = tmapJ k n (centralUnit p X) (𝟙 F) := by
      funext t; rw [hir]; exact tmapH_G p n F _ t
    rw [e]; exact tmapJ_bijective_of_WJp p n _ _ (centralUnit_WJp p X) (WJp.id p F)
  have hH' : Function.Bijective (hEF p n F (i ≫ r)) := by
    have e : (hEF p n F (i ≫ r) : _ → _) = hmapA k n (cofRep.map (centralUnit p X) ⊗ₘ cofRep.map (𝟙 F)) := by
      funext z; rw [hir]; exact hEF_G p n F _ z
    rw [e]; exact hmapA_bijective_of_WJp p n _ (tensorHom_WJp p _ _ (centralUnit_WJp p X) (WJp.id p F))
  refine ⟨fun a b hab => hT.1 ?_, fun z => ?_⟩
  · have h1 : kunJ k n L F (tmapH p n F i a) = kunJ k n L F (tmapH p n F i b) := by
      rw [kunJ_hH_natural, kunJ_hH_natural, hab]
    have := congrArg (tmapH p n F r) (hL.1 h1)
    rwa [← tmapH_comp, ← tmapH_comp] at this
  · obtain ⟨w, hw⟩ := hL.2 (hEF p n F i z)
    obtain ⟨a, ha⟩ := hT.2 (tmapH p n F r w)
    refine ⟨a, hH'.1 ?_⟩
    rw [← kunJ_hH_natural, ha, kunJ_hH_natural, hw, ← hEF_comp]

/-- **The field Künneth map for `IsLocCellRetract`.** -/
theorem kunJ_locCellRetract_bijective {X : SymmetricSpectrum} (h : IsLocCellRetract p X) (F : SymmetricSpectrum)
    (n : ℤ) : Function.Bijective (kunJ k n X F) := by
  obtain ⟨E, hE, i, r, hir⟩ := h
  have hL : Function.Bijective (kunJ k n (Lc p E) F) :=
    (kunJ_bijective_iff_of_WJp p n (centralUnit p E) (𝟙 F) (centralUnit_WJp p E) (WJp.id p F)).1
      (kunJ_locCellCx_bijective p hE F n)
  exact kunJ_bijective_of_locRetract p n F i r hir hL

/-- **The mod-`p` field Künneth map is bijective in every integer degree for every `X` satisfying
`IsLocCellRetract p X` and every spectrum `F`.** -/
theorem fieldKunMap_locCellRetract_bijective {X : SymmetricSpectrum} (h : IsLocCellRetract p X)
    (F : SymmetricSpectrum) (n : ℤ) : Function.Bijective (fieldKunMap p n X F) :=
  (kunF_bijective_iff_kunJ k n X F).2 (kunJ_locCellRetract_bijective p h F n)

/-! ### Mod-`p` homology on `HP p` -/

/-- Mod-`p` homology on `CofSp`. -/
def hHC (n : ℤ) : CofSp ⥤ ModuleCat k where
  obj X := ModuleCat.of k (H k n X.obj)
  map f := ModuleCat.ofHom (hmapA k n f.hom)
  map_id X := by
    ext1; ext x; exact hmapA_id k n X.obj x
  map_comp f g := by
    ext1; ext x; exact hmapA_comp k n f.hom g.hom x

omit [Fact p.Prime] in
theorem cofLocW_hom {X Y : CofSp} {f : X ⟶ Y} (h : cofLocW p f) : WJp p f.hom := h

theorem hHC_inverts (n : ℤ) : (cofLocW p).IsInvertedBy (hHC p n) := fun X Y f hf => by
  show IsIso (ModuleCat.ofHom (hmapA k n f.hom))
  exact isIso_ofHom_of_bijective p _ (hmapA_bijective_of_WJp p n f.hom (cofLocW_hom p hf))

/-- **Mod-`p` homology on the actual `p`-local homotopy category `HP p`.** -/
def hHP (n : ℤ) : HP p ⥤ ModuleCat k := Localization.lift (hHC p n) (hHC_inverts p n) (obPF p)

instance (n : ℤ) : Localization.Lifting (obPF p) (cofLocW p) (hHC p n) (hHP p n) :=
  Localization.liftingLift _ _ _

/-- An isomorphism `obP A ≅ obP B` in `HP p` induces `H_n(A; k) ≃ₗ H_n(B; k)`. -/
def hEquivP (n : ℤ) {A B : CofSp} (e : obP p A ≅ obP p B) : H k n A.obj ≃ₗ[k] H k n B.obj :=
  (((Localization.Lifting.iso (obPF p) (cofLocW p) (hHC p n) (hHP p n)).app A).symm ≪≫ (hHP p n).mapIso e ≪≫
    (Localization.Lifting.iso (obPF p) (cofLocW p) (hHC p n) (hHP p n)).app B).toLinearEquiv

/-- **The tensor-inverse comparison in `HP p`**: `e : obP(QcF X) ⊗ obP(QcF Y) ≅ 𝟙` gives
`H_n(QX ⊗ QY; k) ≃ₗ H_n(𝕊; k)`, through the actual `μ` and `ε` of the monoidal functor `obPF p`. -/
def invTargetP (n : ℤ) {X Y : SymmetricSpectrum} (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)) :
    H k n (Hom.EF X Y) ≃ₗ[k] H k n (𝟙_ SymmetricSpectrum) :=
  hEquivP p n (A := QcF.obj X ⊗ QcF.obj Y) (B := 𝟙_ CofSp)
    ((Functor.Monoidal.μIso (obPF p) (QcF.obj X) (QcF.obj Y)).symm ≪≫ e ≪≫ Functor.Monoidal.εIso (obPF p))

/-! ### The homology line in `HP p` -/

section LineP

variable {X Y : SymmetricSpectrum} (e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p))

include e

/-- The Künneth source in total degree `n` is `H_n(𝕊; k)`, by `fieldKunMap`. -/
def srcEquivP (n : ℤ) : (DirectSum ℤ fun i => H k i X ⊗[k] H k (n - i) Y) ≃ₗ[k] H k n (𝟙_ SymmetricSpectrum) :=
  (LinearEquiv.ofBijective (fieldKunMap p n X Y)
    (fieldKunMap_locCellRetract_bijective p (invertible_isLocCellRetract p e).1 Y n)).trans (invTargetP p n e)

theorem summandP_subsingleton (n : ℤ) (hn : n ≠ 0) (i : ℤ) : Subsingleton (H k i X ⊗[k] H k (n - i) Y) := by
  have h0 := unitHomology_subsingleton k n hn
  have hs : Subsingleton (DirectSum ℤ fun i => H k i X ⊗[k] H k (n - i) Y) :=
    (srcEquivP p e n).toEquiv.subsingleton
  exact ⟨fun a b => DirectSum.of_injective (β := fun i => H k i X ⊗[k] H k (n - i) Y) i (Subsingleton.elim _ _)⟩

theorem srcP0_equiv : Nonempty ((DirectSum ℤ fun i => H k i X ⊗[k] H k (0 - i) Y) ≃ₗ[k] k) :=
  ⟨(srcEquivP p e 0).trans (unitL p)⟩

theorem existsP_nontrivial_summand : ∃ d : ℤ, ¬ Subsingleton (H k d X ⊗[k] H k (0 - d) Y) := by
  by_contra hall
  push Not at hall
  have hs : Subsingleton (DirectSum ℤ fun i => H k i X ⊗[k] H k (0 - i) Y) :=
    ⟨fun a b => (dsum_eq_single (R := k) 0 (fun i _ => hall i) a).trans
      (((congrArg _ (Subsingleton.elim _ _))).trans (dsum_eq_single (R := k) 0 (fun i _ => hall i) b).symm)⟩
  obtain ⟨f⟩ := srcP0_equiv p e
  have : Subsingleton k := f.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

theorem XP_vanish {d : ℤ} (hd : ¬ Subsingleton (H k d X ⊗[k] H k (0 - d) Y)) (i : ℤ) (hi : i ≠ d) :
    Subsingleton (H k i X) := by
  have hs := summandP_subsingleton p e (i - d) (by omega) i
  rw [tensor_subsingleton_iff] at hs
  rcases hs with h | h
  · exact h
  · exact absurd (castH_subsingleton p (by omega : i - d - i = -d) Y) (nontrivial_parts p hd).2

theorem YP_vanish {d : ℤ} (hd : ¬ Subsingleton (H k d X ⊗[k] H k (0 - d) Y)) (j : ℤ) (hj : j ≠ -d) :
    Subsingleton (H k j Y) := by
  have hs := summandP_subsingleton p e (d + j) (by omega) d
  rw [tensor_subsingleton_iff] at hs
  rcases hs with h | h
  · exact absurd h (nontrivial_parts p hd).1
  · exact castH_subsingleton p (by omega : d + j - d = j) Y

theorem summandP_equiv {d : ℤ} (hd : ¬ Subsingleton (H k d X ⊗[k] H k (0 - d) Y)) :
    Nonempty (H k d X ⊗[k] H k (0 - d) Y ≃ₗ[k] k) := by
  obtain ⟨f⟩ := srcP0_equiv p e
  have hsub : ∀ i, i ≠ d → Subsingleton (H k i X ⊗[k] H k (0 - i) Y) := fun i hi => by
    have := XP_vanish p e hd i hi
    exact tensor_subsingleton_left
  exact ⟨(LinearEquiv.ofBijective _ (lof_bijective_of_single (R := k) d hsub)).trans f⟩

/-- **The mod-`p` homology line of an invertible `p`-local spectrum**: for a tensor inverse
`e : obP p (QcF.obj X) ⊗ obP p (QcF.obj Y) ≅ 𝟙_ (HP p)` there is a unique `d : ℤ` with `H_d(X; 𝔽_p) ≃ₗ 𝔽_p` and every
other `H_i(X; 𝔽_p)` zero, and then `H_{-d}(Y; 𝔽_p) ≃ₗ 𝔽_p` and every other `H_j(Y; 𝔽_p)` zero. -/
theorem homologyLine_HP :
    ∃! d : ℤ, Nonempty (H k d X ≃ₗ[k] k) ∧ (∀ i, i ≠ d → Subsingleton (H k i X)) ∧
      Nonempty (H k (-d) Y ≃ₗ[k] k) ∧ (∀ j, j ≠ -d → Subsingleton (H k j Y)) := by
  obtain ⟨d, hd⟩ := existsP_nontrivial_summand p e
  obtain ⟨hXd, hYd⟩ := tensor_equiv_field (summandP_equiv p e hd)
  obtain ⟨g⟩ := hYd
  refine ⟨d, ⟨hXd, XP_vanish p e hd, ⟨(castH k (by omega : 0 - d = -d) Y).symm.trans g⟩, YP_vanish p e hd⟩, ?_⟩
  rintro d' ⟨⟨f'⟩, -, -, -⟩
  by_contra hne
  have := XP_vanish p e hd d' hne
  have : Subsingleton k := f'.symm.toEquiv.subsingleton
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

end LineP

end StableAdams.ConnectiveComplexKTheory.FieldKun
