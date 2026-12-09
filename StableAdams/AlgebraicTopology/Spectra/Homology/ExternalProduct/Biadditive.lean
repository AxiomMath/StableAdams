module

public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomotopyGroups
public import StableAdams.AlgebraicTopology.Spectra.Coproduct.Cofibrant
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Module.HomotopyGroupActionAdditive
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Biadditivity of the external product

* **`eh_add`** (generic, Eckmann–Hilton through a wedge): an operation `T` on true groups, natural for every
  morphism of `H` along a functor `F`, is additive at `X` as soon as `X` has wedge data `W` (injections, retractions
  with zero off-diagonal components, fold) whose retractions separate `π_k (F W)`;
* `Φ0 A : π_q [A] ≃+ π_q^{true} A` for cofibrant `A` (`Localization.fac`), **`Φ0_natural`**.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open scoped StableAdams.IntervalObjectMappingCone ZeroObject

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

attribute [local instance] StableAdams.ConnectiveComplexKTheory.SymStab.stableModelStructure

/-- **Eckmann–Hilton through a wedge.** -/
theorem eh_add (i k : ℤ) (F : H ⥤ H) (T : ∀ Z : H, piH i Z → piH k (F.obj Z))
    (hT : ∀ {Z Z' : H} (f : Z ⟶ Z') (x : piH i Z), T Z' (pmap i f x) = pmap k (F.map f) (T Z x))
    {X W : H} (ι0 ι1 : X ⟶ W) (r : ℕ → (W ⟶ X)) (z : X ⟶ X) (fold' : W ⟶ X)
    (hz : ∀ x, pmap i z x = 0) (hFz : ∀ y, pmap k (F.map z) y = 0)
    (h0 : ∀ n, ι0 ≫ r n = if 0 = n then 𝟙 X else z) (h1 : ∀ n, ι1 ≫ r n = if 1 = n then 𝟙 X else z)
    (hf0 : ι0 ≫ fold' = 𝟙 X) (hf1 : ι1 ≫ fold' = 𝟙 X)
    (sep : ∀ a b : piH k (F.obj W), (∀ n, pmap k (F.map (r n)) a = pmap k (F.map (r n)) b) → a = b)
    (x x' : piH i X) : T X (x + x') = T X x + T X x' := by
  have pid : ∀ (q : ℤ) (Y : H) (y : piH q Y), pmap q (𝟙 Y) y = y := pmap_id
  have hTz : ∀ x, T X (pmap i z x) = 0 := fun x => by rw [hT, hFz]
  let c : piH i W := pmap i ι0 x + pmap i ι1 x'
  let zz : piH k (F.obj W) := pmap k (F.map ι0) (T X x) + pmap k (F.map ι1) (T X x')
  have key : T W c = zz := by
    apply sep
    intro n
    rw [← hT, map_add, map_add, ← pmap_comp, ← pmap_comp, ← pmap_comp, ← pmap_comp, ← F.map_comp, ← F.map_comp,
      h0, h1]
    rcases n with _ | _ | n
    · simp [pid, hz, hFz, F.map_id]
    · simp [pid, hz, hFz, F.map_id]
    · simp [hz, hFz]
      rw [← hz 0, hTz]
  have hc : pmap i fold' c = x + x' := by
    simp only [c, map_add, ← pmap_comp, hf0, hf1, pid]
  have hzz : pmap k (F.map fold') zz = T X x + T X x' := by
    simp only [zz, map_add, ← pmap_comp, ← F.map_comp, hf0, hf1, F.map_id, pid]
  rw [← hc, hT, key, hzz]

/-- `π_q [A] ≃+ π_q^{true} A`. -/
def Φ0 (q : ℤ) (A : CofSp) : piH q (ob A) ≃+ ((trueGroups q).obj A.obj : Type) :=
  ((trueGroupsLoc q).mapIso (facIso A)).addCommGroupIsoToAddEquiv

theorem Φ0_natural (q : ℤ) {A B : CofSp} (f : A ⟶ B) (z : piH q (ob A)) :
    Φ0 q B (pmap q (cofibrantToMonoidalHo.map f) z) = (trueGroups q).map f.hom (Φ0 q A z) := by
  have h := (Localization.fac cofInclusionToHo cofInclusionToHo_inverts cofibrantToMonoidalHo).hom.naturality f
  have h2 := congrArg (fun φ => ((trueGroupsLoc q).map φ).hom z) h
  simp only [Functor.comp_map, Functor.map_comp, AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp,
    Function.comp_apply] at h2
  change ((trueGroupsLoc q).map (facIso B).hom).hom (pmap q _ z) = _
  refine h2.trans ?_
  change ((trueGroupsLoc q).map (LS.map f.hom)).hom _ = _
  rw [trueGroupsLoc_map_Q]
  rfl

/-! ### Point-set wedges -/

section Wedge

variable (X0 : CofSp)

/-- The countable wedge of copies of `X0`. -/
abbrev W0 : CofSp := StableAdams.SectionedFibrationClassification.CWedge.Model.cofSigma (fun _ : ℕ => X0)

/-- The injections. -/
abbrev inj (m : ℕ) : X0 ⟶ W0 X0 := StableAdams.SectionedFibrationClassification.CWedge.Model.cofSigmaι (fun _ : ℕ => X0) m

/-- The retractions. -/
def ret (n : ℕ) : W0 X0 ⟶ X0 := cofHom (Sigma.desc fun m => if m = n then 𝟙 X0.obj else 0)

/-- The fold map. -/
def fld : W0 X0 ⟶ X0 := cofHom (Sigma.desc fun _ => 𝟙 X0.obj)

/-- The zero map. -/
def zc : X0 ⟶ X0 := cofHom 0

theorem inj_ret (m n : ℕ) : inj X0 m ≫ ret X0 n = if m = n then 𝟙 X0 else zc X0 := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  change Sigma.ι (fun _ : ℕ => X0.obj) m ≫ Sigma.desc _ = _
  rw [Sigma.ι_desc]
  split_ifs <;> rfl

theorem inj_fld (m : ℕ) : inj X0 m ≫ fld X0 = 𝟙 X0 := by
  apply (ObjectProperty.fullyFaithfulι IsCof).map_injective
  change Sigma.ι (fun _ : ℕ => X0.obj) m ≫ Sigma.desc _ = _
  rw [Sigma.ι_desc]
  rfl

end Wedge

theorem map_ite {A B : CofSp} (p : Prop) [Decidable p] (f g : A ⟶ B) :
    cofibrantToMonoidalHo.map (if p then f else g) =
      if p then cofibrantToMonoidalHo.map f else cofibrantToMonoidalHo.map g := by
  split_ifs <;> rfl

theorem pmap_injective (q : ℤ) {Y Y' : H} (e : Y ≅ Y') : Function.Injective (pmap q e.hom) := fun a b h => by
  have := congrArg (pmap q e.inv) h
  rwa [← pmap_comp, ← pmap_comp, e.hom_inv_id, pmap_id, pmap_id] at this

theorem pmap_zero_of {q : ℤ} {A B : CofSp} (f : A ⟶ B) (hf : f.hom = 0) (z : piH q (ob A)) :
    pmap q (cofibrantToMonoidalHo.map f) z = 0 := by
  apply (Φ0 q B).injective
  rw [Φ0_natural, hf, trueGroups_map_zero, map_zero]
  rfl

theorem zero_whiskerRight' {A B : SymmetricSpectrum} (C : SymmetricSpectrum) : (0 : A ⟶ B) ▷ C = 0 := by
  have h := BraidedCategory.braiding_naturality_left (0 : A ⟶ B) C
  rw [whiskerLeft_zero', comp_zero] at h
  rw [← cancel_mono (β_ B C).hom, zero_comp]
  exact h

/-! ### Separation of the true groups of a wedge smashed with a spectrum -/

/-- The point-set retractions `∐ X ⟶ X`. -/
abbrev dret (X : SymmetricSpectrum) (n : ℕ) : (∐ fun _ : ℕ => X) ⟶ X :=
  Sigma.desc fun m => if m = n then 𝟙 X else 0

theorem sep_right (k : ℤ) (X Y : SymmetricSpectrum) (u v : ((trueGroups k).obj ((∐ fun _ : ℕ => X) ⊗ Y) : Type))
    (h : ∀ n, (trueGroups k).map (dret X n ▷ Y) u = (trueGroups k).map (dret X n ▷ Y) v) : u = v := by
  let e := asIso (sigmaComparison (tensorRight Y) (fun _ : ℕ => X))
  have hι : ∀ j, Sigma.ι (fun _ : ℕ => X ⊗ Y) j ≫ e.hom = Sigma.ι (fun _ : ℕ => X) j ▷ Y :=
    fun j => ι_comp_sigmaComparison (tensorRight Y) (fun _ : ℕ => X) j
  have hinj : Function.Injective ((trueGroups k).map e.inv) := fun a b hab => by
    have := congrArg ((trueGroups k).map e.hom) hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id] at this
  apply hinj
  refine cofan_sep (trueGroupsSigmaIsColimit (fun _ : ℕ => X ⊗ Y) k)
    (fun n => (trueGroups k).map (e.hom ≫ dret X n ▷ Y)) (fun i j => ?_) (fun n => ?_)
  · rw [← Functor.map_comp, reassoc_of% (hι j), ← comp_whiskerRight, Sigma.ι_desc]
    split_ifs
    · rw [id_whiskerRight, CategoryTheory.Functor.map_id]
    · rw [zero_whiskerRight', trueGroups_map_zero]
  · change ((trueGroups k).map e.inv ≫ (trueGroups k).map (e.hom ≫ _)) u =
      ((trueGroups k).map e.inv ≫ (trueGroups k).map (e.hom ≫ _)) v
    rw [← Functor.map_comp, Iso.inv_hom_id_assoc]
    exact h n

theorem sep_left (k : ℤ) (X Y : SymmetricSpectrum) (u v : ((trueGroups k).obj (X ⊗ (∐ fun _ : ℕ => Y)) : Type))
    (h : ∀ n, (trueGroups k).map (X ◁ dret Y n) u = (trueGroups k).map (X ◁ dret Y n) v) : u = v := by
  let e := asIso (sigmaComparison (tensorLeft X) (fun _ : ℕ => Y))
  have hι : ∀ j, Sigma.ι (fun _ : ℕ => X ⊗ Y) j ≫ e.hom = X ◁ Sigma.ι (fun _ : ℕ => Y) j :=
    fun j => ι_comp_sigmaComparison (tensorLeft X) (fun _ : ℕ => Y) j
  have hinj : Function.Injective ((trueGroups k).map e.inv) := fun a b hab => by
    have := congrArg ((trueGroups k).map e.hom) hab
    rwa [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp, e.inv_hom_id,
      CategoryTheory.Functor.map_id] at this
  apply hinj
  refine cofan_sep (trueGroupsSigmaIsColimit (fun _ : ℕ => X ⊗ Y) k)
    (fun n => (trueGroups k).map (e.hom ≫ X ◁ dret Y n)) (fun i j => ?_) (fun n => ?_)
  · rw [← Functor.map_comp, reassoc_of% (hι j), ← MonoidalCategory.whiskerLeft_comp, Sigma.ι_desc]
    split_ifs
    · rw [MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
    · rw [whiskerLeft_zero', trueGroups_map_zero]
  · change ((trueGroups k).map e.inv ≫ (trueGroups k).map (e.hom ≫ _)) u =
      ((trueGroups k).map e.inv ≫ (trueGroups k).map (e.hom ≫ _)) v
    rw [← Functor.map_comp, Iso.inv_hom_id_assoc]
    exact h n

/-! ### Separation in `H` and biadditivity -/

theorem pmap_μ_right (q : ℤ) {A A' : CofSp} (B : CofSp) (f : A ⟶ A') (a : piH q (ob A ⊗ ob B)) :
    pmap q (μI A' B).hom (pmap q (cofibrantToMonoidalHo.map f ▷ ob B) a) =
      pmap q (cofibrantToMonoidalHo.map (f ▷ B)) (pmap q (μI A B).hom a) := by
  rw [← pmap_comp, ← pmap_comp]
  congr 2
  exact Functor.LaxMonoidal.μ_natural_left cofibrantToMonoidalHo f B

theorem pmap_μ_left (q : ℤ) (A : CofSp) {B B' : CofSp} (f : B ⟶ B') (a : piH q (ob A ⊗ ob B)) :
    pmap q (μI A B').hom (pmap q (ob A ◁ cofibrantToMonoidalHo.map f) a) =
      pmap q (cofibrantToMonoidalHo.map (A ◁ f)) (pmap q (μI A B).hom a) := by
  rw [← pmap_comp, ← pmap_comp]
  congr 2
  exact Functor.LaxMonoidal.μ_natural_right cofibrantToMonoidalHo A f

theorem zc_hom (X0 : CofSp) : (zc X0).hom = 0 := (ObjectProperty.fullyFaithfulι IsCof).map_preimage _

theorem sepH_right (k : ℤ) (X0 Y0 : CofSp) (a b : piH k (ob (W0 X0) ⊗ ob Y0))
    (h : ∀ n, pmap k (cofibrantToMonoidalHo.map (ret X0 n) ▷ ob Y0) a =
      pmap k (cofibrantToMonoidalHo.map (ret X0 n) ▷ ob Y0) b) : a = b := by
  apply pmap_injective k (μI _ _)
  apply (Φ0 k _).injective
  apply sep_right k X0.obj Y0.obj
  intro n
  have := congrArg (fun t => Φ0 k _ (pmap k (μI X0 Y0).hom t)) (h n)
  simp only [pmap_μ_right, Φ0_natural] at this
  exact this

theorem sepH_left (k : ℤ) (X0 Y0 : CofSp) (a b : piH k (ob X0 ⊗ ob (W0 Y0)))
    (h : ∀ n, pmap k (ob X0 ◁ cofibrantToMonoidalHo.map (ret Y0 n)) a =
      pmap k (ob X0 ◁ cofibrantToMonoidalHo.map (ret Y0 n)) b) : a = b := by
  apply pmap_injective k (μI _ _)
  apply (Φ0 k _).injective
  apply sep_left k X0.obj Y0.obj
  intro n
  have := congrArg (fun t => Φ0 k _ (pmap k (μI X0 Y0).hom t)) (h n)
  simp only [pmap_μ_left, Φ0_natural] at this
  exact this

theorem hz_map (q : ℤ) (X0 : CofSp) (x : piH q (ob X0)) : pmap q (cofibrantToMonoidalHo.map (zc X0)) x = 0 :=
  pmap_zero_of _ (zc_hom X0) x

theorem hz_right (q : ℤ) (X0 Y0 : CofSp) (y : piH q (ob X0 ⊗ ob Y0)) :
    pmap q (cofibrantToMonoidalHo.map (zc X0) ▷ ob Y0) y = 0 := by
  apply pmap_injective q (μI X0 Y0)
  rw [pmap_μ_right, map_zero]
  apply pmap_zero_of
  change (zc X0).hom ▷ Y0.obj = 0
  rw [zc_hom, zero_whiskerRight']

theorem hz_left (q : ℤ) (X0 Y0 : CofSp) (y : piH q (ob X0 ⊗ ob Y0)) :
    pmap q (ob X0 ◁ cofibrantToMonoidalHo.map (zc Y0)) y = 0 := by
  apply pmap_injective q (μI X0 Y0)
  rw [pmap_μ_left, map_zero]
  apply pmap_zero_of
  change X0.obj ◁ (zc Y0).hom = 0
  rw [zc_hom, whiskerLeft_zero']

theorem h_inj_ret (X0 : CofSp) (m n : ℕ) :
    cofibrantToMonoidalHo.map (inj X0 m) ≫ cofibrantToMonoidalHo.map (ret X0 n) =
      if m = n then 𝟙 (ob X0) else cofibrantToMonoidalHo.map (zc X0) := by
  rw [← Functor.map_comp, inj_ret, map_ite, CategoryTheory.Functor.map_id]

theorem h_inj_fld (X0 : CofSp) (m : ℕ) :
    cofibrantToMonoidalHo.map (inj X0 m) ≫ cofibrantToMonoidalHo.map (fld X0) = 𝟙 (ob X0) := by
  rw [← Functor.map_comp, inj_fld, CategoryTheory.Functor.map_id]

/-- **Additivity of the external product in the first variable.** -/
theorem ext_add_left (i j k : ℤ) (h : i + j = k) (X0 Y0 : CofSp) (x x' : piH i (ob X0)) (y : piH j (ob Y0)) :
    ext i j k h (x + x') y = ext i j k h x y + ext i j k h x' y :=
  eh_add i k (tensorRight (ob Y0)) (fun _ x => ext i j k h x y)
    (fun f x => by
      have := ext_natural i j k h f (𝟙 _) x y
      rw [pmap_id, tensorHom_id] at this
      exact this)
    (cofibrantToMonoidalHo.map (inj X0 0)) (cofibrantToMonoidalHo.map (inj X0 1))
    (fun n => cofibrantToMonoidalHo.map (ret X0 n)) (cofibrantToMonoidalHo.map (zc X0))
    (cofibrantToMonoidalHo.map (fld X0)) (hz_map i X0) (hz_right k X0 Y0)
    (fun n => h_inj_ret X0 0 n) (fun n => h_inj_ret X0 1 n) (h_inj_fld X0 0) (h_inj_fld X0 1)
    (sepH_right k X0 Y0) x x'

/-- **Additivity of the external product in the second variable.** -/
theorem ext_add_right (i j k : ℤ) (h : i + j = k) (X0 Y0 : CofSp) (x : piH i (ob X0)) (y y' : piH j (ob Y0)) :
    ext i j k h x (y + y') = ext i j k h x y + ext i j k h x y' :=
  eh_add j k (tensorLeft (ob X0)) (fun _ y => ext i j k h x y)
    (fun g y => by
      have := ext_natural i j k h (𝟙 _) g x y
      rw [pmap_id, id_tensorHom] at this
      exact this)
    (cofibrantToMonoidalHo.map (inj Y0 0)) (cofibrantToMonoidalHo.map (inj Y0 1))
    (fun n => cofibrantToMonoidalHo.map (ret Y0 n)) (cofibrantToMonoidalHo.map (zc Y0))
    (cofibrantToMonoidalHo.map (fld Y0)) (hz_map j Y0) (hz_left k X0 Y0)
    (fun n => h_inj_ret Y0 0 n) (fun n => h_inj_ret Y0 1 n) (h_inj_fld Y0 0) (h_inj_fld Y0 1)
    (sepH_left k X0 Y0) y y'

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho
