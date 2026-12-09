module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateEquiv
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The iterated comparisons of `MayOb` objects and of their May objects agree

For a strict permutative category `𝒜` and a May object `a : MayOb 𝒜 n`, the associated May object
`toMayObj a` has iterated comparisons `itVal` which are `MayOb.γL` along the shifted lists:

* `predE`: the nonzero points of `{0, …, n}` shifted down, `down_ofList`, `down_single`;
* **`itVal_toMayObj`**: `itVal (toMayObj a) l = a.γL (l.map predE)`;
* `map_predE_ordList`: the shifted ordered list of a pointed subset is the sorted list `sl (down S)`;
* **`gammaApp_toMayObj`**: the canonical comparison `γ_S` of `toMayObj a` is `a.γ (down S)`.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.AlgebraMay

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {n : ℕ}

/-- The nonzero points of `{0, …, n}`, shifted down. -/
def predE (n : ℕ) : {s : Fin (n + 1) // s ≠ 0} ↪ Fin n :=
  ⟨fun s => s.1.pred s.2, fun _ _ h => Subtype.ext (Fin.pred_inj.1 h)⟩

theorem predE_apply (s : {s : Fin (n + 1) // s ≠ 0}) : predE n s = s.1.pred s.2 := rfl

theorem down_ofList (l : List {s : Fin (n + 1) // s ≠ 0}) : down (ofList l) = (l.map (predE n)).toFinset := by
  ext i
  rw [mem_down, mem_ofList, List.mem_toFinset, List.mem_map]
  constructor
  · rintro (h | ⟨s, hs, hsi⟩)
    · exact absurd h (Fin.succ_ne_zero i)
    · exact ⟨s, hs, by rw [predE_apply, Fin.pred_eq_iff_eq_succ]; exact hsi⟩
  · rintro ⟨s, hs, hsi⟩
    refine Or.inr ⟨s, hs, ?_⟩
    rw [predE_apply, Fin.pred_eq_iff_eq_succ] at hsi
    exact hsi

theorem down_single (s : {s : Fin (n + 1) // s ≠ 0}) : down (single s) = {predE n s} := by
  rw [← ofList_singleton, down_ofList]
  rfl

variable {𝒜 : StableAdams.AlgebraicPermutativeCategories.StrictPermCat.{u}} (a : StableAdams.AlgebraicPermutativeCategories.MayOb 𝒜 n)

/-- **The iterated comparisons agree.** -/
theorem itVal_toMayObj : ∀ (l : List {s : Fin (n + 1) // s ≠ 0}) (h : l.Nodup),
    itVal (toMayObj a) l h = a.γL (l.map (predE n))
  | [], h => by
    rw [itVal_nil]
    show 𝒜.ident (a.a (down (ofList []))) = 𝒜.ident 𝒜.unit
    rw [ofList_nil, down_bot, a.a_empty]
  | s :: l, h => by
    rw [itVal_cons, List.map_cons, StableAdams.AlgebraicPermutativeCategories.MayOb.γL_cons]
    have hd : Disjoint ({predE n s} : Finset (Fin n)) (l.map (predE n)).toFinset := by
      rw [← down_single, ← down_ofList]
      exact disjoint_down (disj_single_ofList (List.nodup_cons.1 h).1)
    rw [StableAdams.AlgebraicPermutativeCategories.MayOb.ii_eq hd]
    have e1 : ((toMayObj a).cmp (single s) (ofList l) (disj_single_ofList (List.nodup_cons.1 h).1) :
        ArrowCat.Hom _ _ _).val = a.i {predE n s} (l.map (predE n)).toFinset hd :=
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.AlgOb.i_congr a (down_single s) (down_ofList l) _ hd
    have e2 : (toPC 𝒜).tensorMor ((toPC 𝒜).ident (singles (toMayObj a) s))
        (itVal (toMayObj a) l (List.nodup_cons.1 h).2) =
        𝒜.tensorMor (𝒜.ident (a.a {predE n s})) (a.γL (l.map (predE n))) := by
      rw [itVal_toMayObj l (List.nodup_cons.1 h).2]
      show 𝒜.tensorMor (𝒜.ident (a.a (down (single s)))) _ = _
      rw [down_single]
    refine (ArrowCat.comp_congr (toPC 𝒜).toArrowCat e1 e2 _).trans ?_
    exact (StableAdams.AlgebraicPermutativeCategories.StrictPermCat.cmp_eq _).symm

theorem map_predE_ordList (S : RigidSubset (Fin (n + 1)) 0) :
    (ordList S).map (predE n) = StableAdams.AlgebraicPermutativeCategories.sl (down S) := by
  have hm : StrictMonoOn (predE n) ((S.carrier.subtype (· ≠ 0)) : Set {s : Fin (n + 1) // s ≠ 0}) :=
    fun x _ y _ hxy => by
      show x.1.pred x.2 < y.1.pred y.2
      rw [Fin.pred_lt_pred_iff]
      exact hxy
  refine (hm.map_finsetSort).trans (congrArg (fun A : Finset (Fin n) => A.sort (· ≤ ·)) ?_)
  ext i
  rw [Finset.mem_map, mem_down]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Finset.mem_subtype] at hx
    rw [predE_apply, Fin.succ_pred]
    exact hx
  · intro hi
    exact ⟨⟨i.succ, Fin.succ_ne_zero i⟩, Finset.mem_subtype.2 hi, Fin.pred_succ (h := Fin.succ_ne_zero i) i⟩

/-- **The canonical comparison of `toMayObj a` is `γ`.** -/
theorem gammaApp_toMayObj (S : RigidSubset (Fin (n + 1)) 0) :
    ((gammaApp (toMayObj a) S : _ ⟶ _) : ArrowCat.Hom _ _ _).val = a.γ (down S) := by
  rw [gammaApp_val, itVal_toMayObj, map_predE_ordList]
  rfl

end StableAdams.ArithmeticFractureSquare.Coherent
