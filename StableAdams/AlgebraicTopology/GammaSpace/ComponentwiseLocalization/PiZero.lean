module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.Connective.RankPi0
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components and rank fibres of a rank-graded Γ-space

Generic. For a rank `ρ : B ⟶ Γ(M)` to a discrete Γ-space:

* `eq_of_π₀_mk_disc`: `π₀` of a discrete level is its set;
* `fibEdge`, **`mk_fib_eq_iff`**: two vertices of the rank-`v` fibre are in one component of the fibre iff they are in
  one component of `B(X)` (edges preserve the rank);
* **`bijective_iff_fib_connected`**: `ρ` is bijective on components of `B(X)` iff every rank fibre `fib ρ X v` is
  connected (Mathlib `SSet.IsConnected`);
* `fib_locRank_zero`: the rank-zero fibre of `A_L` is the point.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M]

/-- `π₀` of a discrete level is its set. -/
theorem eq_of_π₀_mk_disc (X : FinPt) {a b : ((gammaSpace M).obj.obj X).obj (op ⦋0⦌)}
    (h : SSet.π₀.mk (X := PtSSet.toSSet.obj ((gammaSpace M).obj.obj X)) a = SSet.π₀.mk b) : a = b := by
  have h' := (SSet.π₀.mk_eq_mk_iff (X := PtSSet.toSSet.obj ((gammaSpace M).obj.obj X)) a b).1 h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨e⟩ := hab
    exact e.src_eq.symm.trans e.tgt_eq
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

section Gen

variable {B : GammaSpace.{u}} (ρ : B ⟶ gammaSpace M) (X : FinPt)

/-- The source and the target of an edge have the same rank. -/
lemma rk_edge {x y : (PtSSet.toSSet.obj (B.obj.obj X)) _⦋0⦌} (e : SSet.Edge x y) : rk ρ x = rk ρ y := by
  exact (congrArg (rk ρ) e.src_eq).symm.trans ((rk_map ρ (SimplexCategory.δ (1 : Fin 2)).op e.edge).trans
    ((rk_map ρ (SimplexCategory.δ (0 : Fin 2)).op e.edge).symm.trans (congrArg (rk ρ) e.tgt_eq)))

/-- An edge of `B(X)` between vertices of rank `v` is an edge of the fibre. -/
def fibEdge {v : Vec M X} {x y : (PtSSet.toSSet.obj (B.obj.obj X)) _⦋0⦌} (e : SSet.Edge x y) (hx : rk ρ x = v)
    (hy : rk ρ y = v) : SSet.Edge (X := fib ρ X v) ⟨x, hx⟩ ⟨y, hy⟩ :=
  SSet.Edge.mk ⟨e.edge, ((rk_map ρ _ e.edge).symm.trans (congrArg (rk ρ) e.src_eq)).trans hx⟩
    (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)

/-- The inclusion of a fibre. -/
def fibι (v : Vec M X) : fib ρ X v ⟶ PtSSet.toSSet.obj (B.obj.obj X) where
  app _ := ↾fun σ => σ.1
  naturality _ _ _ := rfl

open Classical in
/-- **Two vertices of a fibre are in one component of the fibre iff they are in one component of `B(X)`.** -/
theorem mk_fib_eq_iff {v : Vec M X} (x y : (fib ρ X v) _⦋0⦌) :
    SSet.π₀.mk x = SSet.π₀.mk y ↔
      SSet.π₀.mk (X := PtSSet.toSSet.obj (B.obj.obj X)) x.1 = SSet.π₀.mk y.1 := by
  refine ⟨fun h => congrArg (SSet.mapπ₀ (fibι ρ X v)) h, fun h => ?_⟩
  let g : SSet.π₀ (PtSSet.toSSet.obj (B.obj.obj X)) → Option (SSet.π₀ (fib ρ X v)) :=
    SSet.π₀.lift (fun z => if hz : rk ρ z = v then some (SSet.π₀.mk ⟨z, hz⟩) else none)
      (fun z z' e => by
        by_cases hz : rk ρ z = v
        · have hz' : rk ρ z' = v := (rk_edge ρ X e).symm.trans hz
          simp only [hz, hz', ↓reduceDIte]
          exact congrArg some (SSet.π₀.sound (fibEdge ρ X e hz hz'))
        · have hz' : ¬ rk ρ z' = v := fun h' => hz ((rk_edge ρ X e).trans h')
          simp only [hz, hz', ↓reduceDIte])
  have hx : g (SSet.π₀.mk x.1) = some (SSet.π₀.mk x) := by
    change (if hz : rk ρ x.1 = v then some (SSet.π₀.mk (X := fib ρ X v) ⟨x.1, hz⟩) else none) = _
    split_ifs with hz
    · rfl
    · exact absurd x.2 hz
  have hy : g (SSet.π₀.mk y.1) = some (SSet.π₀.mk y) := by
    change (if hz : rk ρ y.1 = v then some (SSet.π₀.mk (X := fib ρ X v) ⟨y.1, hz⟩) else none) = _
    split_ifs with hz
    · rfl
    · exact absurd y.2 hz
  have hg := congrArg g h
  rw [hx, hy] at hg
  exact Option.some.inj hg

/-- **The rank is bijective on components iff every rank fibre is connected.** -/
theorem bijective_iff_fib_connected :
    Function.Bijective (SSet.mapπ₀ (PtSSet.toSSet.map (ρ.hom.app X))) ↔ ∀ v : Vec M X, (fib ρ X v).IsConnected := by
  constructor
  · intro hb v
    obtain ⟨c, hc⟩ := hb.2 (SSet.π₀.mk (X := PtSSet.toSSet.obj ((gammaSpace M).obj.obj X)) v)
    induction c using SSet.π₀.rec with | mk x => ?_
    have hx : rk ρ x = v := eq_of_π₀_mk_disc X hc
    refine (SSet.isConnected_iff _).2 ⟨⟨fun a b => ?_⟩, ⟨⟨x, hx⟩⟩⟩
    induction a using SSet.π₀.rec with | mk a => ?_
    induction b using SSet.π₀.rec with | mk b => ?_
    refine (mk_fib_eq_iff ρ X a b).2 (hb.1 ?_)
    change SSet.π₀.mk (X := PtSSet.toSSet.obj ((gammaSpace M).obj.obj X)) (rk ρ a.1) = SSet.π₀.mk (rk ρ b.1)
    rw [a.2, b.2]
  · intro hc
    constructor
    · intro a b h
      induction a using SSet.π₀.rec with | mk x => ?_
      induction b using SSet.π₀.rec with | mk y => ?_
      have hxy : rk ρ x = rk ρ y := eq_of_π₀_mk_disc X h
      have := hc (rk ρ x)
      exact (mk_fib_eq_iff ρ X (v := rk ρ x) ⟨x, rfl⟩ ⟨y, hxy.symm⟩).1 (Subsingleton.elim _ _)
    · intro c
      induction c using SSet.π₀.rec with | mk v => ?_
      have := hc v
      obtain ⟨x⟩ : (fib ρ X v).Nonempty := inferInstance
      exact ⟨SSet.π₀.mk x.1, congrArg SSet.π₀.mk x.2⟩

end Gen

/-- `IsConnected` is invariant under isomorphism. -/
theorem isConnected_of_iso {F G : SSet.{u}} (e : F ≅ G) [F.IsConnected] : G.IsConnected := by
  refine (SSet.isConnected_iff _).2 ⟨⟨fun a b => ?_⟩, ?_⟩
  · obtain ⟨a', rfl⟩ := (bijective_mapπ₀_iso e).2 a
    obtain ⟨b', rfl⟩ := (bijective_mapπ₀_iso e).2 b
    rw [Subsingleton.elim a' b']
  · obtain ⟨x⟩ : F.Nonempty := inferInstance
    exact ⟨e.hom.app _ x⟩

variable {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (L : SSet.{u} ⥤ SSet.{u})

/-- **The rank-zero fibre of `A_L` is connected** (it is the point). -/
theorem fib_locRank_zero (X : FinPt) : (fib (locRank r L) X (zv X)).IsConnected := by
  have key : ∀ x : (fib (locRank r L) X (zv X)) _⦋0⦌, x.1 = Option.none := by
    rintro ⟨e, he⟩
    rcases e with _ | ⟨⟨w, hw⟩, τ⟩
    · rfl
    · exact absurd he hw
  refine (SSet.isConnected_iff _).2 ⟨⟨fun a b => ?_⟩, ⟨⟨Option.none, rfl⟩⟩⟩
  induction a using SSet.π₀.rec with | mk a => ?_
  induction b using SSet.π₀.rec with | mk b => ?_
  rw [Subtype.ext ((key a).trans (key b).symm)]

end StableAdams.AlgebraicPermutativeCategories.RankLocal
