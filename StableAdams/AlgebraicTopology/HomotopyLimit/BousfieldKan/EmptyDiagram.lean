module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The empty case: objectwise empty diagrams

* `isEmpty_of_hom`: a simplicial set mapping to one with no `m`-simplices has none either;
  `isEmpty_obj_of_zero`: no `0`-simplices means no simplices at all (vertex maps).
* **`completion₀_isEmpty`**: `completionFunctor₀ p` (with `p` prime) of a simplicial set without
  vertices has no vertices: a vertex of `Tot` evaluates to a vertex of `A(K)`, i.e. a finitely
  supported function on the empty set with augmentation `1 ≠ 0`.
* **`holim_map_isIso_of_empty`**: for diagrams `F`, `G` with no vertices in any value, every
  `(holim J).map α` is an isomorphism. If `J` is empty both sides are terminal; otherwise both are
  empty, since a vertex of `holim` evaluates, at any object `j`, to a vertex of `F j`.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open HoLim StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

lemma isEmpty_of_hom {K L : SSet.{u}} (f : K ⟶ L) {m : SimplexCategoryᵒᵖ} (h : IsEmpty (L.obj m)) :
    IsEmpty (K.obj m) :=
  ⟨fun x => h.elim (f.app m x)⟩

lemma isEmpty_obj_of_zero (K : SSet.{u}) (h : IsEmpty (K _⦋0⦌)) (n : SimplexCategoryᵒᵖ) :
    IsEmpty (K.obj n) :=
  ⟨fun x => h.elim (K.map (SimplexCategory.const ⦋0⦌ n.unop 0).op x)⟩

/-- A vertex of `Δ[0] ⊗ Δ[0]`. -/
def vertex00 : (SSet.stdSimplex.obj ⦋0⦌ ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{u}) _⦋0⦌ :=
  (SSet.yonedaEquiv (𝟙 _), SSet.yonedaEquiv (𝟙 _))

/-- **Completion preserves the absence of vertices.** -/
theorem completion₀_isEmpty (p : ℕ) [Fact p.Prime] (K : SSet.{0}) (h : IsEmpty (K _⦋0⦌)) :
    IsEmpty ((completionFunctor₀ p).obj K _⦋0⦌) := by
  refine ⟨fun z => ?_⟩
  let a : A (ZMod p) (K _⦋0⦌) := ((z.app ⦋0⦌).app (op ⦋0⦌)) vertex00
  have h0 : a.1 = 0 := Subsingleton.elim _ _
  have h1 := a.2
  rw [h0] at h1
  simp [aug] at h1

/-- **The literal holim map of objectwise empty diagrams is an isomorphism.** -/
theorem holim_map_isIso_of_empty {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{w}} (α : F ⟶ G)
    (hF : ∀ j, IsEmpty ((F.obj j) _⦋0⦌)) (hG : ∀ j, IsEmpty ((G.obj j) _⦋0⦌)) :
    IsIso ((holim J).map α) := by
  have hb : ∀ n, Function.Bijective (((holim J).map α).app n) := by
    intro n
    by_cases hJ : IsEmpty J
    · have hs : ∀ H : J ⥤ SSet.{w}, Subsingleton (((holim J).obj H).obj n) := fun H =>
        ⟨fun a b => NatTrans.ext (funext fun j => isEmptyElim j)⟩
      have hi : ∀ H : J ⥤ SSet.{w}, Nonempty (((holim J).obj H).obj n) := fun H =>
        ⟨{ app := fun j => isEmptyElim j, naturality := fun j => isEmptyElim j }⟩
      refine ⟨fun a b _ => (hs F).elim a b, fun b => ?_⟩
      obtain ⟨a⟩ := hi F
      exact ⟨a, (hs G).elim _ _⟩
    · obtain ⟨j⟩ := not_isEmpty_iff.1 hJ
      have he : ∀ H : J ⥤ SSet.{w}, (∀ j, IsEmpty ((H.obj j) _⦋0⦌)) →
          IsEmpty (((holim J).obj H).obj n) := fun H hH => by
        refine isEmpty_obj_of_zero _ ⟨fun η => ?_⟩ n
        let x0 : ((overNerve.{w} J).obj j) _⦋0⦌ :=
          ULift.up (ComposableArrows.mk₀ (Over.mk (𝟙 j)))
        let v : ((cyl.{w} (J := J) ⦋0⦌).obj j) _⦋0⦌ := (x0, SSet.yonedaEquiv (𝟙 _))
        exact (hH j).elim ((η.app j).app (op ⦋0⦌) v).down
      have h1 := he F hF
      have h2 := he G hG
      exact ⟨fun a => isEmptyElim a, fun b => isEmptyElim b⟩
  have : ∀ n, IsIso (((holim J).map α).app n) := fun n => (isIso_iff_bijective _).2 (hb n)
  exact NatIso.isIso_of_isIso_app _

end HolimTot

end StableAdams.EtaleHomotopyType
