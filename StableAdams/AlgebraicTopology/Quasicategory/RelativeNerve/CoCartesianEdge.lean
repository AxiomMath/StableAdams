module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.PrefixSlice
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
public import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.LeftHornLifting
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.RelativeNerve.CoCartesianFibration
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edges with invertible top value are coCartesian

* `EdgeInv e`: inverse data for an edge `e : Δ[1] → X` (an edge `g` and `2`-simplices witnessing `g ∘ e ≃ 1`,
  `e ∘ g ≃ 1`), stable under maps of simplicial sets (`EdgeInv.map`);
* `hornZero_fill_inv`: in a quasicategory, every `Λ^0[N]` horn whose first edge has inverse data has a filler
  (Joyal, through `PrefixSlice.hornZero_lift_of_inverse`);
* `hornY_edge_eq`: the first edge of the last-vertex horn of a relative-nerve `Λ^0` problem is the top value of
  its first edge, transported;
* **`isCoCartesian_of_topv_inv`**: for a quasicategory-valued strict diagram `Y`, an edge of `R_B Y` whose top
  value is invertible is coCartesian (generalizing `isCoCartesian_of_topv_degenerate`).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SSet MorphismProperty

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve

/-! ### Inverse data for edges -/

/-- **Inverse data** for an edge `e : Δ[1] → X`. -/
structure EdgeInv {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) where
  /-- the inverse edge -/
  g : (Δ[1] : SSet.{u}) ⟶ X
  /-- `g ∘ e ≃ 1` -/
  α : (Δ[2] : SSet.{u}) ⟶ X
  /-- `e ∘ g ≃ 1` -/
  β : (Δ[2] : SSet.{u}) ⟶ X
  hα₂ : stdSimplex.δ 2 ≫ α = e
  hα₀ : stdSimplex.δ 0 ≫ α = g
  hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e
  hβ₂ : stdSimplex.δ 2 ≫ β = g
  hβ₀ : stdSimplex.δ 0 ≫ β = e
  hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e

/-- Inverse data along a map of simplicial sets. -/
def EdgeInv.map {X X' : SSet.{u}} {e : (Δ[1] : SSet.{u}) ⟶ X} (d : EdgeInv e) (F : X ⟶ X') : EdgeInv (e ≫ F) where
  g := d.g ≫ F
  α := d.α ≫ F
  β := d.β ≫ F
  hα₂ := by rw [← Category.assoc, d.hα₂]
  hα₀ := by rw [← Category.assoc, d.hα₀]
  hα₁ := by rw [← Category.assoc, d.hα₁]; simp only [Category.assoc]
  hβ₂ := by rw [← Category.assoc, d.hβ₂]
  hβ₀ := by rw [← Category.assoc, d.hβ₀]
  hβ₁ := by rw [← Category.assoc, d.hβ₁]; simp only [Category.assoc]

/-- Transport of inverse data along an equality of edges. -/
def EdgeInv.congr {X : SSet.{u}} {e e' : (Δ[1] : SSet.{u}) ⟶ X} (d : EdgeInv e) (h : e = e') : EdgeInv e' :=
  h ▸ d

/-- A simplex of the nerve, as a map from the standard simplex. -/
abbrev nv {C : Type u} [Category.{v} C] (n : ℕ) (x : ComposableArrows C n) := (SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm x

lemma yonedaEquiv_symm_comp' {X X' : SSet.{u}} {n : ℕ} (x : X _⦋n⦌) (F : X ⟶ X') :
    SSet.yonedaEquiv.symm x ≫ F = SSet.yonedaEquiv.symm (F.app _ x) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### Initial horns with invertible first edge -/

/-- **Joyal's initial horn filling** in a quasicategory. -/
theorem hornZero_fill_inv {X : SSet.{u}} [Quasicategory X] {N : ℕ} (hN : 2 ≤ N)
    (a : (horn.{u} N 0 : SSet.{u}) ⟶ X) (d : EdgeInv (hornEdge N hN ≫ a)) :
    ∃ l : (Δ[N] : SSet.{u}) ⟶ X, (horn N 0).ι ≫ l = a := by
  obtain ⟨l, hl, -⟩ := PrefixSlice.hornZero_lift_of_inverse (toPt X) hN a (toPt _) (toPt_uniq _ _)
    d.g d.α d.β d.hα₂ d.hα₀ d.hα₁ d.hβ₂ d.hβ₀ d.hβ₁
  exact ⟨l, hl⟩

/-! ### Edges with invertible top value -/

variable {B : Type u} [SmallCategory B] {Y : B ⥤ SSet.{u}}

/-- **The first edge of the last-vertex horn** is the transported top value of the first edge. -/
lemma hornY_edge_eq {n : ℕ} (hN : 2 ≤ n + 1) (a : (horn.{u} (n + 1) 0 : SSet.{u}) ⟶ RN Y)
    (σ : Δ[n + 1] ⟶ nerve B) (w : a ≫ proj Y = (horn (n + 1) 0).ι ≫ σ) :
    ∃ F : Y.obj ((a.app _ (SSet.yonedaEquiv (hornEdge (n + 1) hN)) : Simp Y 1).b.obj (Fin.last 1)) ⟶
        Y.obj ((bch σ).obj (Fin.last (n + 1))),
      hornEdge (n + 1) hN ≫ hornY a σ w =
        SSet.yonedaEquiv.symm (topv (a.app _ (SSet.yonedaEquiv (hornEdge (n + 1) hN)) : Simp Y 1)) ≫ F := by
  set xE := SSet.yonedaEquiv (hornEdge (n + 1) hN)
  let φ := eqToHom (congrArg (fun c : ComposableArrows B 1 => Y.obj (c.obj (Fin.last 1))) (hbx a σ w xE))
  let ψ := tr Y (bch σ) (Fin.le_last ((stdSimplex.objEquiv xE.1).toOrderHom (Fin.last 1)))
  refine ⟨φ ≫ ψ, ?_⟩
  rw [yonedaEquiv_symm_comp']
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-- **An edge with invertible top value is coCartesian.** -/
theorem isCoCartesian_of_topv_inv [∀ b, Quasicategory (Y.obj b)] (t : Simp Y 1)
    (d : EdgeInv (SSet.yonedaEquiv.symm (topv t))) :
    PrefixSlice.IsCoCartesian (proj Y) (SSet.yonedaEquiv.symm (t : (RN Y).obj (op ⦋1⦌))) := by
  rw [PrefixSlice.isCoCartesian_iff]
  intro N hN a σ hab he
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hE : (a.app _ (SSet.yonedaEquiv (hornEdge (n + 1) hN)) : Simp Y 1) = t :=
    (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg _ he).trans (Equiv.apply_symm_apply _ _))
  obtain ⟨F, hF⟩ := hornY_edge_eq hN a σ hab
  subst hE
  obtain ⟨w', hw'⟩ := hornZero_fill_inv hN (hornY a σ hab) ((d.map F).congr hF.symm)
  have hi : (0 : Fin (n + 2)) < Fin.last (n + 1) := by
    rw [Fin.lt_def]; simp only [Fin.val_zero, Fin.val_last]; omega
  exact ⟨RelNerve.lift a σ hab hi w' hw'.symm, horn_lift a σ hab hi w' hw'.symm,
    lift_proj a σ hab hi w' hw'.symm⟩

end StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

end
