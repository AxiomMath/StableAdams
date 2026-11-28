/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.KTheory.Connective.GeneralLinearGammaSpace
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.PointedLabels
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The projection `π_G(𝕊) : BGL^top(ℂ, 𝕊) → BGL^top(ℂ)`

The models are the graded topological permutative categories `GL^top(ℂ, 𝕊) = StableAdams.ConnectiveComplexKTheory.Graded.glTPC`
(objects `∐ 𝕊^i`, arrows `∐ 𝕊^i ×_k GL_i`) and `GL^top(ℂ) = StableAdams.ConnectiveComplexKTheory.KGeom.glNatTPC` (objects `ℕ`, arrows
`∐ GL_i`). Rank-zero convention of `glTPC`: `𝕊^0 = SphX 0` is the one-point space `{0}`, not `∞`, matching the paper's
"`𝕊^0` a singleton". Both have `GL_0` trivial.

* `projFunctor : ContPermFunctor glContPermCat glNatContPermCat`: the strict permutative functor forgetting the
  sphere coordinate. It is the grade on objects and keeps the label on arrows. It commutes strictly with identities,
  composition, the unit, both tensors (block smash ↦ sum of grades, block sum ↦ block sum) and the symmetry
  (constant block transposition `sigU`).
* **`projTPC : GradedContPermFunctor glTPC glNatTPC`**: the graded functor (`fX` collapses to the point, `fG = id`).
* **`projGraded := GammaSpaceRigidSections.gradedPush projTPC : GradedHom (mayGraded glTPC) BGLnatGraded`** and `projΓ`: the induced map
  of May Γ-spaces over `𝒩`.
* `glNatTPC_constantSymmetry`, `pointedLabels_glNat`, **`projFixedCompat`** and **`rigSProj`**: `π_G(𝕊)` is a morphism
  `mayRigSObj glTPC ⟶ mayRigSObj glNatTPC` of Γ-spaces with rigid sections, with base map `projGraded`
  (`rigSProj_base`).
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.EtaleHomotopyType.GLGamma

/-- **The strict permutative projection `GL^top(ℂ, 𝕊) → GL^top(ℂ)`.** -/
def projFunctor : ContPermFunctor glContPermCat glNatContPermCat where
  obMap a := a.1
  morMap f := mkGL f.1 f.2.2
  continuous_obMap := continuous_sigma fun _ => continuous_const
  continuous_morMap := continuous_sigma fun _ => continuous_sigmaMk.comp continuous_snd
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl
  obMap_unit := rfl
  obMap_tensor _ _ := rfl
  morMap_tensor _ _ := rfl
  morMap_sym _ _ := rfl

/-- **The projection as a graded functor**: the sphere coordinate collapses to the point, labels are kept. -/
def projTPC : GradedContPermFunctor glTPC glNatTPC where
  F := projFunctor
  fX _ _ := PUnit.unit
  fG _ := MonoidHom.id _
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

/-- **`π_G(𝕊)`**: the graded map of May Γ-spaces `BGL^top(ℂ, 𝕊) → BGL^top(ℂ)` over `𝒩`. -/
abbrev projGraded : GammaSpaceRigidSections.GradedHom (GammaSpaceRigidSections.mayGraded glTPC) BGLnatGraded := GammaSpaceRigidSections.gradedPush projTPC

/-- The underlying map of Γ-spaces. -/
abbrev projΓ : (GammaSpaceRigidSections.mayGraded glTPC).E ⟶ BGLnat := projGraded.f

/-! ### `π_G(𝕊)` as a morphism of Γ-spaces with rigid sections -/

/-- The symmetry labels of `GL^top(ℂ)` are constant on grades (the block transposition `sigU`). -/
theorem glNatTPC_constantSymmetry : glNatTPC.ConstantSymmetry :=
  ⟨fun i j => toUnits (sigU i j), fun _ _ _ _ => rfl⟩

/-- The labels of `GL^top(ℂ)` fix the basepoints (the action on the point is trivial). -/
theorem pointedLabels_glNat : PointedLabels glNatTPC := fun _ _ => rfl

/-- **The projection satisfies the fixed-smash compatibilities.** The chosen constant symmetry labels agree, since
each is the label of `σ(*, *)`. -/
theorem projFixedCompat : ForwardMay.FixedCompat glTPC_constantSymmetry glNatTPC_constantSymmetry projTPC where
  continuous_fX _ := continuous_const
  continuous_fG _ := continuous_id
  fX_pt _ := rfl
  fX_act _ _ _ := rfl
  fX_tX _ _ _ _ := rfl
  fG_tG _ _ _ _ := rfl
  fG_s i j := by
    rw [GammaSpaceRigidSections.choose_constantSymmetry, GammaSpaceRigidSections.choose_constantSymmetry]
    rfl

/-- **`π_G(𝕊)` as a morphism of Γ-spaces with rigid sections** `BGL^top(ℂ, 𝕊) ⟶ BGL^top(ℂ)`. -/
def rigSProj : GammaSpaceRigidSections.mayRigSObj glTPC_constantSymmetry pointedLabels_GL ⟶
    GammaSpaceRigidSections.mayRigSObj glNatTPC_constantSymmetry pointedLabels_glNat :=
  GammaSpaceRigidSections.rigSObjPush (hptP := pointedLabels_GL) (hptQ := pointedLabels_glNat) projFixedCompat

/-- Its base map is the graded projection `projGraded`. -/
theorem rigSProj_base : (show GammaSpaceRigidSections.RigSHom _ _ from rigSProj).base = projGraded := rfl

end StableAdams.EtaleHomotopyType.GLGamma
