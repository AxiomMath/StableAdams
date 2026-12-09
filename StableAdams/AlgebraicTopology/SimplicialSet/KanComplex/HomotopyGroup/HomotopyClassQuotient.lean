module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.BoundaryRelativeHomotopy
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Riou's pointed-simplex homotopy quotient

Riou's presentation of simplicial homotopy sets, in the namespace
`StableAdams.GammaSpaceHomotopyTheory.Models.Riou`, from J. Riou, `topcat-model-category` `6c0c356`,
`TopCatModelCategory/SSet/HomotopyGroup.lean`: `SSet.KanComplex.π`, `π.mk`, `mapπ` (with the
relative-morphism API of `TopCatModelCategory/SSet/HomotopyBasic.lean`, which was upstreamed
verbatim to Mathlib as `SSet.RelativeMorphism`, `Homotopy`, `HomotopyClass`,
`HomotopyClass.postcomp`).

`π n X x` is the type of homotopy classes, relative to `∂Δ[n]`, of pointed simplices
`X.PtSimplex n x` (maps `Δ[n] ⟶ X` carrying `∂Δ[n]` to `x`). Every class has a representative
(`π.mk_surjective`), `mapπ` is given by postcomposition (`mapπ_mk`) and is compatible with
composition (`mapπ_mapπ`), and `π` is by definition `KanCx.HoClass` (`π_eq_hoClass`).
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Models

open SSet

/-! ### Riou's presentation -/

namespace Riou

/-- Riou's `SSet.KanComplex.π`. -/
def π (n : ℕ) (X : SSet.{u}) (x : X _⦋0⦌) : Type u :=
  RelativeMorphism.HomotopyClass
    (boundary n) (Subcomplex.ofSimplex x)
      (const ⟨x, Subcomplex.mem_ofSimplex_obj x⟩)

/-- Riou's `SSet.KanComplex.π.mk`. -/
def π.mk {n : ℕ} {X : SSet.{u}} {x : X _⦋0⦌} (f : X.PtSimplex n x) : π n X x :=
  f.homotopyClass

lemma π.mk_surjective {n : ℕ} {X : SSet.{u}} {x : X _⦋0⦌} :
    Function.Surjective (π.mk : _ → π n X x) :=
  Quot.mk_surjective

instance (n : ℕ) (X : SSet.{u}) (x : X _⦋0⦌) : One (π n X x) where
  one := RelativeMorphism.const.homotopyClass

section

variable {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (x : X _⦋0⦌) (y : Y _⦋0⦌) (h : f.app _ x = y)

/-- Riou's `SSet.KanComplex.mapπ`:
postcomposition with the pointed map `ofSimplex₀ f x y h`. -/
def mapπ (p : π n X x) : π n Y y :=
  p.postcomp (.ofSimplex₀ f x y h) (comp_const _ _)

/-- **Postcomposition formula** (Riou). -/
@[simp]
lemma mapπ_mk (z : X.PtSimplex n x) :
    mapπ f n x y h (π.mk z) = π.mk (z.comp (.ofSimplex₀ f x y h) (comp_const _ _)) := rfl

lemma mapπ_mk_map (z : X.PtSimplex n x) :
    mapπ f n x y h (π.mk z) = π.mk (⟨z.map ≫ f, by
      rw [z.comm_assoc, Subcomplex.ofSimplex_ι, Subcomplex.ofSimplex_ι, const_comp x f, comp_const,
        comp_const, h]⟩ : Y.PtSimplex n y) := rfl

variable {Z : SSet.{u}} (g : Y ⟶ Z) (z : Z _⦋0⦌) (h' : g.app _ y = z)

lemma mapπ_mapπ (p : π n X x) :
    mapπ g n y z h' (mapπ f n x y h p) =
      mapπ (f ≫ g) n x z (by simp [h, h']) p := by
  obtain ⟨h, rfl⟩ := p.eq_homotopyClass
  rfl

end

/-- Riou's `π` coincides with the project's `KanCx.HoClass` (same definition). -/
lemma π_eq_hoClass (n : ℕ) (X : SSet.{u}) (x : X _⦋0⦌) : π n X x = KanCx.HoClass X n x := rfl

end Riou

end StableAdams.GammaSpaceHomotopyTheory.Models
