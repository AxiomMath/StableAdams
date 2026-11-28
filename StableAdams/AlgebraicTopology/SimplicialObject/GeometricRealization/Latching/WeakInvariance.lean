module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.DimensionFiltrationPushout
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of latching objects

For a levelwise weak equivalence `f : W ⟶ Z` of proper simplicial CGWH spaces,
**`isWeak_latchRestr`**: every latching map `Lₙ f : Lₙ W → Lₙ Z` is a weak homotopy equivalence.

This is the finite-direct-colimit argument for the category of proper surjections out of `[n]`,
graded by the target dimension: the stage `filt (d+1)` is the closed-HEP pushout of `filt d` along
`E × L_d ⊂ E × Y_d` (`filtHomeo`), the latching object at an object `e : [n] ↠ [d]` of the
latching category being exactly `L_d Y → Y_d` (closed HEP by properness). Induction over `d` uses
closed-HEP pushout gluing, the coproduct over `E` being `E × (-)` with `E` finite discrete, and
induction over `n` supplies `L_d f` for `d < n`. The topology is the actual closed-union topology of
`Lₙ ⊂ Yₙ`.
-/

noncomputable section

open CategoryTheory Limits Opposite Topology Simplicial StableAdams.ArithmeticFractureSquare.CompactTest unitInterval
open StableAdams.ArithmeticFractureSquare.NDR Set

universe u

namespace StableAdams.SimplicialSpaceRealization

variable {W Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (f : W ⟶ Z)

theorem ndim_map_le {n : ℕ} (z : W.obj (op (SimplexCategory.mk n))) :
    ndim Z (f.app _ z) ≤ ndim W z := by
  obtain ⟨γ, hγ, w, hz⟩ := ndim_spec W z
  have e : f.app _ z = Z.map γ.op (f.app _ w.1) :=
    (congrArg (fun y => f.app _ y) hz).trans (ConcreteCategory.congr_hom (f.naturality γ.op) w.1)
  rw [e]
  exact ndim_le_of Z γ _

/-- The induced map of filtration stages. -/
def filtMap (n d : ℕ) : C(filt W n d, filt Z n d) :=
  ⟨fun z => ⟨f.app _ z.1, lt_of_le_of_lt (ndim_map_le f z.1) z.2⟩,
    Continuous.subtype_mk ((f.app _).hom.continuous.comp continuous_subtype_val) _⟩

variable (hW : IsCGWHSimplicial W) (hZ : IsCGWHSimplicial Z) (hPW : IsProperSimplicialSpace W)
  (hPZ : IsProperSimplicialSpace Z)
  (hf : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (f.app n).hom)

theorem isClosedHEP_latchPart {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (hY : IsCGWHSimplicial Y)
    (hPY : IsProperSimplicialSpace Y) (n d : ℕ) : IsClosedHEP.{u} (latchPart n d Y) :=
  (ndrProd (ndrUniv (EpiTo n d)) (ndr_of_closed_hep (isClosedHEP_degenUnion hY hPY d)).some).isClosedHEP

theorem isClosed_latchPart {Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (hY : IsCGWHSimplicial Y)
    (n d : ℕ) : IsClosed (latchPart n d Y) :=
  isClosed_univ.prod (isClosed_degenUnion d hY)

/-- `E × L_d ≃ₜ latchPart`. -/
def eLatch (n d : ℕ) (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) :
    latchPart n d Y ≃ₜ EpiTo n d × degenUnion Y d :=
  (Homeomorph.Set.prod _ _).trans ((Homeomorph.Set.univ _).prodCongr (Homeomorph.refl _))

include hW hZ hPW hPZ hf in
theorem isWeak_filtMap_succ (n d : ℕ) (hd : d < n)
    (hL : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (latchRestr f d))
    (ih : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (filtMap f n d)) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (filtMap f n (d + 1)) := by
  let φB : C(EpiTo n d × W.obj (op (SimplexCategory.mk d)), EpiTo n d × Z.obj (op (SimplexCategory.mk d))) :=
    (ContinuousMap.id _).prodMap (f.app _).hom
  have hφA : ∀ x ∈ latchPart n d W, φB x ∈ latchPart n d Z :=
    fun x hx => ⟨trivial, f_degenUnion f hx.2⟩
  have hcomm : ∀ x : latchPart n d W, filtMap f n d (latchAtt n d W x) =
      latchAtt n d Z ⟨φB x, hφA x.1 x.2⟩ := fun x => by
    apply Subtype.ext
    change f.app _ (W.map x.1.1.1.op x.1.2) = Z.map x.1.1.1.op (f.app _ x.1.2)
    exact ConcreteCategory.congr_hom (f.naturality x.1.1.1.op) x.1.2
  have hwB : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence φB :=
    isWeak_prodMap StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id (hf _)
  have hwA : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (φAmap φB hφA) :=
    isWeak_of_homeo_square (eLatch n d W).symm (eLatch n d Z).symm
      (φ := (ContinuousMap.id _).prodMap (latchRestr f d)) (fun q => rfl)
      (isWeak_prodMap StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id hL)
  have hpush := isWeak_pushMap (latchAtt n d W) (latchAtt n d Z) (filtMap f n d) φB hφA hcomm
    (isClosed_latchPart hW n d) (isClosed_latchPart hZ n d) ih hwA hwB
    (isClosedHEP_latchPart hW hPW n d) (isClosedHEP_latchPart hZ hPZ n d)
  refine isWeak_of_homeo_square (filtHomeo hW hd) (filtHomeo hZ hd)
    (φ := pushMap _ _ (filtMap f n d) φB hφA hcomm) (fun q => ?_) hpush
  induction q using Pushout.ind with
  | hB b =>
    apply Subtype.ext
    change f.app _ (W.map b.1.1.op b.2) = Z.map b.1.1.op (f.app _ b.2)
    exact ConcreteCategory.congr_hom (f.naturality b.1.1.op) b.2
  | hX x => rfl

include hW hZ hPW hPZ hf in
/-- **Weak invariance of latching objects.** -/
theorem isWeak_latchRestr : ∀ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (latchRestr f n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  have hfilt : ∀ d ≤ n, StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (filtMap f n d) := by
    intro d
    induction d with
    | zero =>
      intro _
      haveI : IsEmpty (filt Z n 0) := by rw [filt_zero]; exact Set.isEmpty_coe_sort.2 rfl
      exact isWeak_of_isEmpty _
    | succ d ih =>
      intro hd
      exact isWeak_filtMap_succ f hW hZ hPW hPZ hf n d (by omega) (ihn d (by omega)) (ih (by omega))
  refine isWeak_of_homeo_square (Homeomorph.setCongr (filt_n W n))
    (Homeomorph.setCongr (filt_n Z n)) (φ := filtMap f n n) (fun q => rfl) (hfilt n le_rfl)

end StableAdams.SimplicialSpaceRealization
