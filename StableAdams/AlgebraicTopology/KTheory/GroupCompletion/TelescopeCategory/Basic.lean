module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope subcategory `𝒯 ⊂ S⁻¹𝒰`

* **`wideSub A P hId hComp`** (generic): for a continuous internal category `A` and a set `P` of arrows containing
  the identities and closed under composition, the wide subcategory with the same object space and arrows `P`
  (k-ified subspace topology); **`wideValF`** is its inclusion and **`wideLift`** lifts a functor whose arrows
  land in `P`;
* **`telMor`**: arrows of `S⁻¹𝒰` whose second partial isometry is the identity, `β = idV n`. They contain every
  identity (`telMor_ident`) and are closed under composition (`telMor_comp`);
* **`telCat`**: the telescope subcategory `𝒯`; **`telValF : 𝒯 → S⁻¹𝒰`**;
* **`stageT k`**: every telescope stage `𝒰 → S⁻¹𝒰` factors through `𝒯` (`stageT_comp : stageT k ⋙ telValF = stageF k`);
* **`stageNatT k : stageT k ⇒ trU 1 ⋙ stageT (k+1)`**: the stage stabilization transformation lies in `𝒯`;
  **`stageHomotopyT`** is the stage homotopy on `B_sing 𝒯` (generic `wideNatLift`);
* **`stabT a`**: the stabilization arrows `a → a + (1,1)` lie in `𝒯` (`stabOne_mem`). Translations `trF o` do
  *not* restrict to `𝒯` when `o.2 > 0`, since the added line sits after the row index `N`, not after `n`.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification Topology StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

section Wide

variable (A : ContArrowCat.{0}) (P : Set A.Mor) (hId : ∀ a, A.ident a ∈ P)
  (hComp : ∀ (f g : A.Mor) (h : A.tgt f = A.src g), f ∈ P → g ∈ P → A.comp f g h ∈ P)

/-- **The wide subcategory with arrows `P`.** -/
def wideSub : ContArrowCat.{0} where
  Ob := A.Ob
  Mor := KSpace P
  src f := A.src (show P from f).1
  tgt f := A.tgt (show P from f).1
  ident a := (⟨A.ident a, hId a⟩ : P)
  comp f g h := (⟨A.comp (show P from f).1 (show P from g).1 h,
      hComp _ _ h (show P from f).2 (show P from g).2⟩ : P)
  src_ident a := A.src_ident _
  tgt_ident a := A.tgt_ident _
  src_comp f g h := A.src_comp _ _ _
  tgt_comp f g h := A.tgt_comp _ _ _
  ident_comp f := Subtype.ext (A.ident_comp _)
  comp_ident f := Subtype.ext (A.comp_ident _)
  assoc f g k h₁ h₂ := Subtype.ext (A.assoc _ _ _ _ _)
  topOb := A.topOb
  topMor := inferInstanceAs (TopologicalSpace (KSpace P))
  cgOb := A.cgOb
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace P))
  whOb := A.whOb
  whMor := isWeakHausdorff_kspace (isWeakHausdorff_subtype A.whMor P)
  continuous_src := A.continuous_src.comp (continuous_subtype_val.comp (continuous_kspace_val (Y := P)))
  continuous_tgt := A.continuous_tgt.comp (continuous_subtype_val.comp (continuous_kspace_val (Y := P)))
  continuous_ident := by
    have := A.cgOb
    exact continuous_toKSpace_of ((A.continuous_ident).subtype_mk _)
  continuous_comp := by
    let Dom := {p : KSpace P × KSpace P // A.tgt (show P from p.1).1 = A.src (show P from p.2).1}
    let APB := {q : A.Mor × A.Mor // A.tgt q.1 = A.src q.2}
    let ι : Dom → APB := fun p => ⟨((show P from p.1.1).1, (show P from p.1.2).1), p.2⟩
    have hι0 : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ ?_
      · exact continuous_subtype_val.comp (continuous_kspace_val.comp
          (continuous_fst.comp continuous_subtype_val))
      · exact continuous_subtype_val.comp (continuous_kspace_val.comp
          (continuous_snd.comp continuous_subtype_val))
    have hι := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨ι, hι0⟩
    have hF : @Continuous Dom A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => A.comp (ι p).1.1 (ι p).1.2 (ι p).2) :=
      @Continuous.comp Dom APB A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom)
        (TopologicalSpace.compactlyGenerated.{0} APB) _ ι (fun q => A.comp q.1.1 q.1.2 q.2)
        A.continuous_comp hι
    have hG : @Continuous Dom P (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => (⟨A.comp (ι p).1.1 (ι p).1.2 (ι p).2,
          hComp _ _ (ι p).2 (show P from p.1.1).2 (show P from p.1.2).2⟩ : P)) :=
      @Continuous.subtype_mk A.Mor Dom _ (TopologicalSpace.compactlyGenerated.{0} Dom) _ _ hF _
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Dom P
      (TopologicalSpace.compactlyGenerated.{0} Dom) _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Dom) _).1 hG

/-- **The inclusion of the wide subcategory.** -/
def wideValF : ContArrowFunctor (wideSub A P hId hComp) A where
  obMap a := a
  morMap f := (show P from f).1
  continuous_obMap := continuous_id
  continuous_morMap := continuous_subtype_val.comp (continuous_kspace_val (Y := P))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable {A P hId hComp}

/-- **Lift of a functor whose arrows land in `P`.** -/
def wideLift {C : ContArrowCat.{0}} (Φ : ContArrowFunctor C A)
    (hΦ : ∀ f, Φ.morMap f ∈ P) : ContArrowFunctor C (wideSub A P hId hComp) where
  obMap := Φ.obMap
  morMap f := (⟨Φ.morMap f, hΦ f⟩ : P)
  continuous_obMap := Φ.continuous_obMap
  continuous_morMap := by
    have := C.cgMor
    exact continuous_toKSpace_of (Φ.continuous_morMap.subtype_mk _)
  src_morMap := Φ.src_morMap
  tgt_morMap := Φ.tgt_morMap
  morMap_ident a := Subtype.ext (Φ.morMap_ident a)
  morMap_comp f g h := Subtype.ext (Φ.morMap_comp f g h)

/-- **Lift of a transformation** into the wide subcategory, when its components lie in `P`. -/
def wideNatLift {C : ContArrowCat.{0}} {F G : ContArrowFunctor C (wideSub A P hId hComp)}
    (τ : ContArrowFunctor.ContNatTrans (F.comp (wideValF A P hId hComp)) (G.comp (wideValF A P hId hComp)))
    (hτ : ∀ c, τ.app c ∈ P) : ContArrowFunctor.ContNatTrans F G where
  app c := (⟨τ.app c, hτ c⟩ : P)
  continuous_app := by
    have := C.cgOb
    exact continuous_toKSpace_of (τ.continuous_app.subtype_mk _)
  src_app := τ.src_app
  tgt_app := τ.tgt_app
  naturality f := Subtype.ext (τ.naturality f)

theorem wideNatLift_app {C : ContArrowCat.{0}} {F G : ContArrowFunctor C (wideSub A P hId hComp)}
    (τ : ContArrowFunctor.ContNatTrans (F.comp (wideValF A P hId hComp)) (G.comp (wideValF A P hId hComp)))
    (hτ : ∀ c, τ.app c ∈ P) (c : C.Ob) : (show P from (wideNatLift τ hτ).app c).1 = τ.app c := rfl

end Wide

/-! ### The telescope subcategory -/

/-- Arrows of `S⁻¹𝒰` with `β = idV n`. -/
def telMor : Set sContPermCat.toContArrowCat.Mor := {f | (show SMor from f).β = idV (show SMor from f).n}

theorem telMor_ident (a : sContPermCat.toContArrowCat.Ob) : sContPermCat.toContArrowCat.ident a ∈ telMor := rfl

theorem telMor_comp (f g : sContPermCat.toContArrowCat.Mor)
    (h : sContPermCat.toContArrowCat.tgt f = sContPermCat.toContArrowCat.src g) :
    f ∈ telMor → g ∈ telMor → sContPermCat.toContArrowCat.comp f g h ∈ telMor := fun hf hg => by
  change mmV (show SMor from g).n (show SMor from g).β (show SMor from f).β = idV (show SMor from f).n
  have hN : (show SMor from f).N = (show SMor from g).n := congrArg Prod.snd h
  have hf' : (show SMor from f).β = idV (show SMor from f).n := hf
  have hg' : (show SMor from g).β = idV (show SMor from g).n := hg
  have hz : ∀ k l, (show SMor from g).n ≤ k → (show SMor from f).β k l = 0 := fun k l hk =>
    rowS (show SMor from f).sβ k l (by omega)
  rw [hg', mmV_idV_left hz le_rfl, hf']

/-- **The telescope category `𝒯`**: `S⁻¹𝒰` with arrows `β = id`. -/
abbrev telCat : ContArrowCat.{0} := wideSub sContPermCat.toContArrowCat telMor telMor_ident telMor_comp

/-- **The inclusion** `𝒯 → S⁻¹𝒰`. -/
abbrev telValF : ContArrowFunctor telCat sContPermCat.toContArrowCat := wideValF _ _ _ _

theorem stageF_mem (k : ℕ) (f : uContPermCat.toContArrowCat.Mor) : (stageF k).morMap f ∈ telMor := by
  change blk2 0 0 (0 : ℕ → ℕ → ℂ) (idV k) = idV (0 + k)
  rw [blk2_zero_left, Nat.zero_add]

/-- **The `k`-th stage, as a functor into `𝒯`.** -/
def stageT (k : ℕ) : ContArrowFunctor uContPermCat.toContArrowCat telCat :=
  wideLift (stageF k) (stageF_mem k)

/-- **Every telescope stage factors through `𝒯`.** -/
theorem stageT_comp (k : ℕ) : (stageT k).comp telValF = stageF k :=
  ContArrowFunctor.ext' rfl rfl

/-- **Stabilization arrows lie in `𝒯`**: `stabOne a : a → a + (1,1)` has `β = idV a.2`. -/
theorem stabOne_mem (a : ℕ × ℕ) : stabOne a ∈ telMor := by
  change blk2 a.2 a.2 (idV a.2) (0 : ℕ → ℕ → ℂ) = idV (a.2 + 0)
  rw [Nat.add_zero]
  exact blk2_zero_right (RS_idV _) _ fun _ _ => rfl

/-- **The stabilization arrows as a transformation in `𝒯`**: `stageT k ⇒ stageT k` translated, restricted to
the stage image. Componentwise: the arrow `(n, k) → (n + 1, k + 1)` of `𝒯`. -/
def stabT (a : ℕ × ℕ) : telCat.Mor := (⟨stabOne a, stabOne_mem a⟩ : telMor)

theorem telValF_stabT (a : ℕ × ℕ) : telValF.morMap (stabT a) = stabOne a := rfl

/-- The stage whisker, retargeted along `stageF_succ`. -/
def stageNatS (k : ℕ) : ContArrowFunctor.ContNatTrans (stageF k) ((trU 1).comp (stageF (k + 1))) :=
  stageF_succ k ▸ whiskerNat (stageF k) stabNat

theorem stageNatS_mem (k : ℕ) : ∀ c, (stageNatS k).app c ∈ telMor := by
  have : ∀ (G : ContArrowFunctor uContPermCat.toContArrowCat sContPermCat.toContArrowCat)
      (e : (stageF k).comp (trF (1, 1)) = G) (c),
      (e ▸ whiskerNat (stageF k) stabNat : ContArrowFunctor.ContNatTrans (stageF k) G).app c ∈ telMor := by
    rintro G rfl c
    exact stabOne_mem _
  exact this _ (stageF_succ k).symm

/-- **The stabilization transformation inside `𝒯`**: `stageT k ⇒ (trU 1) ⋙ stageT (k + 1)`, with components the
stabilization arrows `(n, k) → (n + 1, k + 1)`. -/
def stageNatT (k : ℕ) : ContArrowFunctor.ContNatTrans (stageT k) ((trU 1).comp (stageT (k + 1))) :=
  wideNatLift (stageNatS k) (stageNatS_mem k)

/-- **The stage homotopy inside `B_sing 𝒯`.** -/
noncomputable def stageHomotopyT (k : ℕ) :
    SSet.Homotopy (stageT k).singNerveMap ((trU 1).comp (stageT (k + 1))).singNerveMap :=
  (stageNatT k).singHomotopy

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
