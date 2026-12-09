module

public import StableAdams.Topology.Homotopy.Telescope.Collapse
import Mathlib.CategoryTheory.Category.Init
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Telescope.Cellular

@[expose] public section

/-!
# Telescopes of cofibration sequences: CW type

For a sequence of based closed HEP inclusions `Xₙ ⊂ Xₙ₊₁`, if every `Xₙ` has pointed Hausdorff CW
homotopy type then so do the telescope `T(X)` and the union `X_∞`
(`telescope_union_hasPointedCWType`). Based homotopy equivalences compose and invert
(`BasedHomotopyEquiv.trans`, `BasedHomotopyEquiv.symm`), and pointed Hausdorff CW homotopy type is
invariant under them (`HasPointedCWType.of_basedHomotopyEquiv`).
-/

open unitInterval Topology StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Telescope

/-! ### Composition and inversion of based homotopy equivalences -/

section Based

variable {A : Type u} {B : Type v} {C : Type w} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C]

/-- Precomposition of a homotopy relative to `S` with a map sending `T` into `S`. -/
def homotopyRelPrecomp {D : Type*} [TopologicalSpace D] {f₀ f₁ : C(B, C)} {S : Set B}
    (F : f₀.HomotopyRel f₁ S) (g : C(D, B)) {T : Set D} (hT : ∀ d ∈ T, g d ∈ S) :
    (f₀.comp g).HomotopyRel (f₁.comp g) T where
  toFun p := F (p.1, g p.2)
  continuous_toFun := F.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
  map_zero_left d := F.apply_zero (g d)
  map_one_left d := F.apply_one (g d)
  prop' t d hd := F.eq_fst t (hT d hd)

/-- The inverse based homotopy equivalence. -/
def BasedHomotopyEquiv.symm {a₀ : A} {b₀ : B} (e : BasedHomotopyEquiv A B a₀ b₀) :
    BasedHomotopyEquiv B A b₀ a₀ where
  toFun := e.invFun
  invFun := e.toFun
  map_base := e.inv_map_base
  inv_map_base := e.map_base
  left := e.right
  right := e.left

/-- The composite of based homotopy equivalences. -/
def BasedHomotopyEquiv.trans {a₀ : A} {b₀ : B} {c₀ : C} (e : BasedHomotopyEquiv A B a₀ b₀)
    (e' : BasedHomotopyEquiv B C b₀ c₀) : BasedHomotopyEquiv A C a₀ c₀ where
  toFun := e'.toFun.comp e.toFun
  invFun := e.invFun.comp e'.invFun
  map_base := by simp [e.map_base, e'.map_base]
  inv_map_base := by simp [e.inv_map_base, e'.inv_map_base]
  left := (((homotopyRelPrecomp e'.left e.toFun (T := {a₀}) (by
      rintro d rfl; exact e.map_base)).compContinuousMap e.invFun).cast rfl rfl).trans e.left
  right := (((homotopyRelPrecomp e.right e'.invFun (T := {c₀}) (by
      rintro d rfl; exact e'.inv_map_base)).compContinuousMap e'.toFun).cast rfl rfl).trans
      e'.right

@[simp] theorem BasedHomotopyEquiv.trans_toFun {a₀ : A} {b₀ : B} {c₀ : C}
    (e : BasedHomotopyEquiv A B a₀ b₀) (e' : BasedHomotopyEquiv B C b₀ c₀) :
    (e.trans e').toFun = e'.toFun.comp e.toFun := rfl

@[simp] theorem BasedHomotopyEquiv.trans_invFun {a₀ : A} {b₀ : B} {c₀ : C}
    (e : BasedHomotopyEquiv A B a₀ b₀) (e' : BasedHomotopyEquiv B C b₀ c₀) :
    (e.trans e').invFun = e.invFun.comp e'.invFun := rfl

end Based

/-- Pointed Hausdorff CW homotopy type is invariant under based homotopy equivalence. -/
theorem HasPointedCWType.of_basedHomotopyEquiv {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} (h : HasPointedCWType A a₀)
    (e : BasedHomotopyEquiv A B a₀ b₀) : HasPointedCWType B b₀ := by
  obtain ⟨M, tM, hM, cM, m₀, ⟨E⟩⟩ := h
  exact ⟨M, tM, hM, cM, m₀, ⟨e.symm.trans E⟩⟩

/-! ### CW type for based closed HEP inclusions -/

section Collapse

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)] (hS : Monotone S)
  (hcont : ∀ n : ℕ, Continuous (Set.inclusion (hS (Nat.le_succ n))))

local notation "𝕋" => Tel (fun n => S n) (inclusions S hS hcont)

/-- The basepoint `x₀ ∈ X₀` viewed in `Xₙ`. -/
def stagePoint (x₀ : S 0) (n : ℕ) : S n := ⟨x₀.1, hS (Nat.zero_le n) x₀.2⟩

/-- **Clause 2.** If every `(Xₙ, x₀)` has pointed Hausdorff CW homotopy type, then so do the
telescope `(T(X), i₀ x₀)` and, for HEP inclusions, the weak union `(X_∞, x₀)`. -/
theorem telescope_union_hasPointedCWType
    (hhep : ∀ n, HasHEP.{u} (inclusions S hS hcont n)) (x₀ : S 0)
    (hX : ∀ n, HasPointedCWType (S n) (stagePoint S hS x₀ n)) :
    HasPointedCWType 𝕋 (basepoint x₀) ∧ HasPointedCWType (Union S) (toUnionOf S 0 x₀) := by
  have hT : HasPointedCWType 𝕋 (basepoint x₀) :=
    hasPointedCWType_tel (X := fun n => S n) (f := inclusions S hS hcont) hX
  exact ⟨hT, hT.of_basedHomotopyEquiv (collapseBasedEquiv S hS hcont hhep x₀)⟩

end Collapse

end StableAdams.ArithmeticFractureSquare.Telescope
