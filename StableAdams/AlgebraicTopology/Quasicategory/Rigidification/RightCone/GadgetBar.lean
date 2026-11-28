module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.GadgetCategory
public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.ElementsBar
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlaggedNerve
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The gadget bar, its evaluation, and the right-cone functor `d_E`

For `K : SSet.{u}` and vertices `x, y`:

* `ΦG`: the coefficient diagram `(Y, h) ↦ 𝔖Y(a, b)` on `(𝒢 ↓ K)_{x,y}`, with its evaluation
  cocone `cG` to `𝔖K(x, y)` (the hom maps of `𝔖 h`);
* `necEquiv`: on necklaces, the elements of `ΦG` are the flagged necklaces, so the
  value functors are `fnComp` (`eV_nec_weak`, from `fnComp_weak`);
* **`gadget_bar_aug_weak`**: the evaluation `diag b((𝒢 ↓ K)_{x,y}, ΦG) ⟶ 𝔖K(x, y)` is weak
  (necklace bar augmentation, `gadget_inclusion_weak`, two-out-of-three);
* `SxO X`: the simplex category `Δ ↓ X` of a simplicial set (objects `([n], σ)`, arrows
  `α : [n] → [m]` with `α^* τ = σ`), a small category in `Type u`;
* **`dE E x y : Δ ↓ Map^R_E(x, y) ⥤ (𝒢 ↓ E)_{x,y}`**, `([n], σ) ↦ (Rⁿ, σ̂)` and `α ↦ R^α`;
* `RightConeCofinal E x y`: the proposition that `N d_E` is weak;
* **`rc_bar_aug_weak`**: under `RightConeCofinal E x y`, the evaluation
  `diag b(Δ ↓ Map^R_E(x, y), 𝔖R^•(0, 1)) ⟶ 𝔖E(x, y)` (components `𝔖 σ̂`) is weak.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

variable (K : SSet.{u}) (x y : K _⦋0⦌)

/-! ### The gadget coefficients and their evaluation -/

/-- **The coefficients** `(Y, h) ↦ 𝔖Y(a, b)` on `(𝒢 ↓ K)_{x,y}`. -/
noncomputable def ΦG : GOver K x y ⥤ SSet.{u} where
  obj A := GH.{u} A.i
  map g := rH g.1 g.2.1 g.2.2.1
  map_id _ := rH_id
  map_comp f g := rH_comp f.1 g.1 _ _ _ _ _ _

/-- **The evaluation cocone** `𝔖Y(a, b) ⟶ 𝔖K(x, y)`, the hom maps of `𝔖 h`. -/
noncomputable def cG : Coc (ΦG K x y) (RE K x y) where
  ε A := rH A.t A.hx A.hy
  w {A B} g := by
    change rH g.1 g.2.1 g.2.2.1 ≫ rH B.t B.hx B.hy = rH A.t A.hx A.hy
    rw [← rH_comp g.1 B.t g.2.1 g.2.2.1 B.hx B.hy
      ((congrArg (fun f => f.app _ (Ga A.i)) g.2.2.2).trans A.hx)
      ((congrArg (fun f => f.app _ (Gb A.i)) g.2.2.2).trans A.hy)]
    exact rH_congr g.2.2.2 _ _ _ _

/-! ### Necklaces: the elements are the flagged necklaces -/

variable {K x y}

/-- Elements over necklaces to flagged necklaces. -/
noncomputable def toFN (q : ℕ) : EO (gIncl K x y ⋙ ΦG K x y) q ⥤ FN K q x y where
  obj P := ⟨P.i, P.z⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Flagged necklaces to elements over necklaces. -/
noncomputable def ofFN (q : ℕ) : FN K q x y ⥤ EO (gIncl K x y ⋙ ΦG K x y) q where
  obj P := ⟨P.A, P.z⟩
  map f := ⟨f.1, f.2⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- **The elements of the necklace coefficients are the flagged necklaces.** -/
noncomputable def necEquiv (q : ℕ) : EO (gIncl K x y ⋙ ΦG K x y) q ≌ FN K q x y where
  functor := toFN q
  inverse := ofFN q
  unitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => e_hom_ext (by
    change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
    rw [Category.comp_id, Category.id_comp]))
  counitIso := NatIso.ofComponents (fun _ => Iso.refl _) (fun f => Subtype.ext (by
    change f.1 ≫ 𝟙 _ = 𝟙 _ ≫ f.1
    rw [Category.comp_id, Category.id_comp]))
  functor_unitIso_comp _ := Subtype.ext (Category.id_comp _)

/-- The necklace evaluation cocone. -/
noncomputable abbrev cN : Coc (gIncl K x y ⋙ ΦG K x y) (RE K x y) := (cG K x y).reix (gIncl K x y)

lemma eV_nec (q : ℕ) : eV (cN (K := K) (x := x) (y := y)) q = toFN q ⋙ fnComp :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => Subsingleton.elim _ _)

/-- The necklace value functors are weak on nerves (`fnComp_weak`). -/
theorem eV_nec_weak (q : ℕ) :
    SSetW.IsWeakEquivalence (nerveMap (eV (cN (K := K) (x := x) (y := y)) q)) := by
  rw [eV_nec, SignedWordHammockDiagram.ThmA.nerveMap_comp]
  exact (nerveMap_weak_of_equivalence (necEquiv q)).comp (fnComp_weak K q x y)

variable (K x y)

/-- **The gadget bar evaluates weakly to `𝔖K(x, y)`.** -/
theorem gadget_bar_aug_weak : SSetW.IsWeakEquivalence (barAugE (cG K x y)) := by
  have hN : SSetW.IsWeakEquivalence (barAugE (cN (K := K) (x := x) (y := y))) :=
    barAugE_weak _ eV_nec_weak
  have hR : SSetW.IsWeakEquivalence (diag.map (eReix (ΦG K x y) (gIncl K x y))) :=
    eReix_weak _ _ (gadget_inclusion_weak K x y) fun A => gadget_contr A.i
  rw [← barAugE_reix] at hN
  exact SSetW.IsWeakEquivalence.of_comp_right hR hN

/-! ### The simplex category and the right-cone functor -/

/-- Objects of the simplex category `Δ ↓ X`. -/
structure SxO (X : SSet.{u}) where
  /-- the dimension -/
  n : ℕ
  /-- the simplex -/
  σ : X _⦋n⦌

/-- **The simplex category `Δ ↓ X`**: `α : [n] → [m]` with `α^* τ = σ`. -/
instance sxCat (X : SSet.{u}) : Category (SxO X) where
  Hom a b := {θ : ULift.{u} (⦋a.n⦌ ⟶ ⦋b.n⦌) // X.map θ.down.op b.σ = a.σ}
  id a := ⟨⟨𝟙 _⟩, by
    change X.map (𝟙 _) a.σ = a.σ
    rw [Functor.map_id_apply]⟩
  comp f g := ⟨⟨f.1.down ≫ g.1.down⟩, by
    change X.map (g.1.down.op ≫ f.1.down.op) _ = _
    rw [Functor.map_comp_apply, g.2, f.2]⟩
  id_comp f := Subtype.ext (ULift.ext (Category.id_comp f.1.down))
  comp_id f := Subtype.ext (ULift.ext (Category.comp_id f.1.down))
  assoc f g h := Subtype.ext (ULift.ext (Category.assoc f.1.down g.1.down h.1.down))

lemma sx_hom_ext {X : SSet.{u}} {a b : SxO X} {f g : a ⟶ b} (h : f.1.down = g.1.down) : f = g :=
  Subtype.ext (ULift.ext h)

/-- `Δ ↓ g` for a map of simplicial sets. -/
def sxF {X X' : SSet.{u}} (g : X ⟶ X') : SxO X ⥤ SxO X' where
  obj a := ⟨a.n, g.app _ a.σ⟩
  map {_ b} f := ⟨f.1, (NatTrans.naturality_apply g f.1.down.op b.σ).symm.trans
    (congrArg (g.app _) f.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable (E : SSet.{u}) (x y : E _⦋0⦌)

/-- `Map^R_E(x, y)`. -/
abbrev MR : SSet.{u} := StableAdams.SectionedFibrationClassification.MappingSpace.RMap x y

/-- **The right-cone functor** `d_E : Δ ↓ Map^R_E(x, y) ⥤ (𝒢 ↓ E)_{x,y}`. -/
def dE : SxO (MR E x y) ⥤ GOver E x y where
  obj a := ⟨.coneI a.n, hatR a.σ, hatR_r0 a.σ, hatR_r1 a.σ⟩
  map {_ b} f := ⟨rcF f.1.down, rcF_r0 _, rcF_r1 _,
    (hatR_map f.1.down b.σ).symm.trans (congrArg hatR f.2)⟩
  map_id _ := gHom_ext rcF_id
  map_comp _ _ := gHom_ext (rcF_comp _ _)

/-- **Right-cone cofinality**: `N d_E` is a Kan–Quillen weak equivalence. -/
def RightConeCofinal : Prop := SSetW.IsWeakEquivalence (nerveMap (dE E x y))

/-- The right-cone evaluation cocone: components `𝔖 σ̂ : 𝔖Rⁿ(0, 1) ⟶ 𝔖E(x, y)`. -/
noncomputable abbrev cR : Coc (dE E x y ⋙ ΦG E x y) (RE E x y) := (cG E x y).reix (dE E x y)

lemma cR_ε (a : SxO (MR E x y)) : (cR E x y).ε a = rigHat a.σ := rfl

/-- **Under right-cone cofinality, the right-cone bar evaluates weakly to `𝔖E(x, y)`.** -/
theorem rc_bar_aug_weak (h : RightConeCofinal E x y) :
    SSetW.IsWeakEquivalence (barAugE (cR E x y)) := by
  rw [← barAugE_reix]
  exact (eReix_weak _ _ h fun A => gadget_contr A.i).comp (gadget_bar_aug_weak E x y)

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
