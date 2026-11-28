module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderMap
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.LadderFunctoriality
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.WeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict ladders between packaged two-stage straightenings

For a zigzag row `A →f₀ C ←g₀ B →g S ←z EN →τ GL` (two backward legs) the packaged two-stage straightening is
`hat2 = nObj (nKapHom f₀ g₀ g) z` with `kap2 = nKapHom (nKapHom f₀ g₀ g) z τ : hat2 ⟶ GL` (`hatAn`/`kapAn` is the
instance for the paper's zigzag). Strict ladders of rows induce strict commuting squares of these arrows:

* **model ladders** (`hatModel`, `hatModel_kap`, `isEquiv_hatModel`): a change of the `S, EN, GL` nodes along
  `c_S, c_EN, c_GL` commuting with `g, z, τ`;
* **cancellation of the first backward leg** (`hatCancel`, `hatCancel_kap`, `isEquiv_hatCancel`): when `g = g₀ ≫ θ`,
  the row with first backward leg `𝟙_C` and forward map `θ`;
* **the source comparison** (`hatSrc`, `hatSrc_kap`, `isEquiv_hatSrc`): from the one-stage straightening
  `nObj (f₀ ≫ θ) z` of the row with a single backward leg;
* **the source change** (`hatSrcChange`, `hatSrcChange_kap`): along `a : A ⟶ A'` with `a ≫ f₀' = f₀`.

Every map is an actual morphism of Γ-spaces with rigid sections; each square is an equality of morphisms.
-/

open CategoryTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

section Generic

variable {A C B Sx Ex Gx : RigSObj.{u}} (f₀ : A ⟶ C) (g₀ : B ⟶ C) (g : B ⟶ Sx) (z : Ex ⟶ Sx) (τ : Ex ⟶ Gx)
  (hS : ∀ (n : ℕ) (V : RS n), DSub ((Sx.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))
  (hG : ∀ (n : ℕ) (V : RS n), DSub ((Gx.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))

/-- The first stage `nObj f₀ g₀ ⟶ S`. -/
abbrev kap1 : nObj f₀ g₀ ⟶ Sx := nKapHom f₀ g₀ g hS

/-- **The packaged two-stage straightening.** -/
abbrev hat2 : RigSObj.{u} := nObj (kap1 f₀ g₀ g hS) z

/-- **The packaged two-stage `κ̂`.** -/
abbrev kap2 : hat2 f₀ g₀ g z hS ⟶ Gx := nKapHom (kap1 f₀ g₀ g hS) z τ hG

/-! ### Model ladders -/

section Model

variable {Sx' Ex' Gx' : RigSObj.{u}} (g' : B ⟶ Sx') (z' : Ex' ⟶ Sx') (τ' : Ex' ⟶ Gx')
  (hS' : ∀ (n : ℕ) (V : RS n), DSub ((Sx'.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))
  (hG' : ∀ (n : ℕ) (V : RS n), DSub ((Gx'.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))
  (cS : Sx ⟶ Sx') (cEN : Ex ⟶ Ex') (cGL : Gx ⟶ Gx')
  (hg : g ≫ cS = g') (hz : cEN ≫ z' = z ≫ cS) (hτ : τ ≫ cGL = cEN ≫ τ')

include hg in
theorem kap1_model : 𝟙 (nObj f₀ g₀) ≫ kap1 f₀ g₀ g' hS' = kap1 f₀ g₀ g hS ≫ cS := by
  have h := nObjMap_nKapHom f₀ g₀ f₀ g₀ (𝟙 A) (𝟙 C) (𝟙 B) (by simp) (by simp) g g' cS
    (hg.trans (Category.id_comp g').symm) hS hS'
  rw [nObjMap_id] at h
  exact h

/-- **The model ladder** `hat2 ⟶ hat2'` (identity on the first stage). -/
abbrev hatModel : hat2 f₀ g₀ g z hS ⟶ hat2 f₀ g₀ g' z' hS' :=
  nObjMap (kap1 f₀ g₀ g hS) z (kap1 f₀ g₀ g' hS') z' (𝟙 _) cS cEN (kap1_model f₀ g₀ g hS g' hS' cS hg) hz

include hτ in
theorem hatModel_kap :
    hatModel f₀ g₀ g z hS g' z' hS' cS cEN hg hz ≫ kap2 f₀ g₀ g' z' τ' hS' hG' = kap2 f₀ g₀ g z τ hS hG ≫ cGL :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ τ τ' cGL hτ hG hG'

theorem isEquiv_hatModel (hzE : RigSObj.IsEquiv z) (hzE' : RigSObj.IsEquiv z') :
    RigSObj.IsEquiv (hatModel f₀ g₀ g z hS g' z' hS' cS cEN hg hz) :=
  isEquiv_nObjMap _ _ _ _ _ _ _ _ _ (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hzE hzE'

end Model

/-! ### Cancellation of the first backward leg -/

section Cancel

variable (θ : C ⟶ Sx) (hθ : g₀ ≫ θ = g)

/-- The first stage with the first backward leg cancelled. -/
abbrev kap1c : nObj f₀ (𝟙 C) ⟶ Sx := nKapHom f₀ (𝟙 C) θ hS

/-- The first-stage cancellation map `nObj f₀ g₀ ⟶ nObj f₀ 𝟙`. -/
abbrev cancel1 : nObj f₀ g₀ ⟶ nObj f₀ (𝟙 C) :=
  nObjMap f₀ g₀ f₀ (𝟙 C) (𝟙 A) (𝟙 C) g₀ (by simp) (by simp)

include hθ in
theorem cancel1_kap : cancel1 f₀ g₀ ≫ kap1c f₀ hS θ = kap1 f₀ g₀ g hS ≫ 𝟙 Sx :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ g θ (𝟙 Sx) ((Category.comp_id g).trans hθ.symm) hS hS

/-- **The cancellation map** on the packaged two-stage objects. -/
abbrev hatCancel : hat2 f₀ g₀ g z hS ⟶ nObj (kap1c f₀ hS θ) z :=
  nObjMap (kap1 f₀ g₀ g hS) z (kap1c f₀ hS θ) z (cancel1 f₀ g₀) (𝟙 Sx) (𝟙 Ex)
    (cancel1_kap f₀ g₀ g hS θ hθ) (by simp)

theorem hatCancel_kap :
    hatCancel f₀ g₀ g z hS θ hθ ≫ nKapHom (kap1c f₀ hS θ) z τ hG = kap2 f₀ g₀ g z τ hS hG ≫ 𝟙 Gx :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ τ τ (𝟙 Gx) (by simp) hG hG

theorem isEquiv_cancel1 (hg₀ : RigSObj.IsEquiv g₀) : RigSObj.IsEquiv (cancel1 f₀ g₀) :=
  isEquiv_nObjMap _ _ _ _ _ _ _ _ _ (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hg₀
    (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)

theorem isEquiv_hatCancel (hg₀ : RigSObj.IsEquiv g₀) (hzE : RigSObj.IsEquiv z) :
    RigSObj.IsEquiv (hatCancel f₀ g₀ g z hS θ hθ) :=
  isEquiv_nObjMap _ _ _ _ _ _ _ _ _ (isEquiv_cancel1 f₀ g₀ hg₀) hzE hzE

/-! ### The source comparison from the one-backward-leg row -/

/-- The section of the cancelled first stage, `A ⟶ nObj f₀ 𝟙`. -/
abbrev src1 : A ⟶ nObj f₀ (𝟙 C) := nSrcHom f₀ (𝟙 C) (𝟙 A) f₀ (by simp)

theorem src1_kap : src1 f₀ ≫ kap1c f₀ hS θ = (f₀ ≫ θ) ≫ 𝟙 Sx := by
  rw [Category.comp_id]
  exact nSrcHom_nKapHom _ _ _ _ _ _ _

/-- **The source comparison** `nObj (f₀ ≫ θ) z ⟶ nObj (kap1c) z`. -/
abbrev hatSrc : nObj (f₀ ≫ θ) z ⟶ nObj (kap1c f₀ hS θ) z :=
  nObjMap (f₀ ≫ θ) z (kap1c f₀ hS θ) z (src1 f₀) (𝟙 Sx) (𝟙 Ex) (src1_kap f₀ hS θ) (by simp)

theorem hatSrc_kap :
    hatSrc f₀ z hS θ ≫ nKapHom (kap1c f₀ hS θ) z τ hG = nKapHom (f₀ ≫ θ) z τ hG ≫ 𝟙 Gx :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ τ τ (𝟙 Gx) (by simp) hG hG

theorem isEquiv_hatSrc
    (hA : ∀ (n : ℕ) (V : RS n), DSub ((A.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))
    (hC : ∀ (n : ℕ) (V : RS n), DSub ((C.X.sec n (zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))).obj V))
    (hzE : RigSObj.IsEquiv z) : RigSObj.IsEquiv (hatSrc f₀ z hS θ) :=
  isEquiv_nObjMap _ _ _ _ _ _ _ _ _
    (isEquiv_nSrcHom f₀ (𝟙 C) (𝟙 A) f₀ (by simp) (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _)
      (fun _ _ _ => StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) hA hC) hzE hzE

end Cancel

/-! ### Change of source in the one-backward-leg row -/

section SrcChange

variable {A' : RigSObj.{u}} (h₀ : A ⟶ Sx) (h₀' : A' ⟶ Sx) (a : A ⟶ A') (ha : a ≫ h₀' = h₀ ≫ 𝟙 Sx)

/-- **The source change** `nObj h₀ z ⟶ nObj h₀' z` along `a`. -/
abbrev hatSrcChange : nObj h₀ z ⟶ nObj h₀' z := nObjMap h₀ z h₀' z a (𝟙 Sx) (𝟙 Ex) ha (by simp)

theorem hatSrcChange_kap :
    hatSrcChange z h₀ h₀' a ha ≫ nKapHom h₀' z τ hG = nKapHom h₀ z τ hG ≫ 𝟙 Gx :=
  nObjMap_nKapHom _ _ _ _ _ _ _ _ _ τ τ (𝟙 Gx) (by simp) hG hG

theorem isEquiv_hatSrcChange (haE : RigSObj.IsEquiv a) (hzE : RigSObj.IsEquiv z) :
    RigSObj.IsEquiv (hatSrcChange z h₀ h₀' a ha) :=
  isEquiv_nObjMap _ _ _ _ _ _ _ _ _ haE hzE hzE

end SrcChange

end Generic

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
