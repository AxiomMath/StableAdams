module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquivConnected
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular set of the virtual-rank telescope is the sequential colimit along prepend-unit

* `telDiag : ℕ ⥤ SSet`, the sequence `Sing M → Sing M → ⋯` (`M = Σ n, G∞(n)`) along `Sing(shiftT)`, the
  prepend-unit stabilization — homotopic to adding the trivial line, `M →^{+[ℂ]} M → ⋯`;
* `telCocone`, with vertex `Sing T` and legs `Sing(stgT k)`;
* **`telCoconeIsColimit`**: it is a colimit cocone in `SSet` — every singular simplex of `T` lifts to a stage
  (`exists_liftTel`, simplices are compact) and two lifts agree after shifting to a common stage (`stgT_injective`).
  Since the transition maps are injective, this sequential colimit is a homotopy colimit, i.e. `T` is the derived
  telescope of the geometric monoid along the line.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The geometric monoid `M = Σ n, G∞(n)`. -/
abbrev MSig : Type := Σ n, Ginf n

theorem stgT_shIt' {i k : ℕ} (h : i ≤ k) (p : MSig) : stgT k (shiftT^[k - i] p) = stgT i p := by
  have := stgT_shIt i p (k - i)
  rwa [Nat.add_sub_cancel' h] at this

theorem shItC_zero : shItC 0 = ContinuousMap.id MSig := ContinuousMap.ext fun _ => rfl

theorem shItC_add (a b : ℕ) : shItC (a + b) = (shItC a).comp (shItC b) :=
  ContinuousMap.ext fun p => Function.iterate_add_apply shiftT a b p

/-- **The telescope sequence** `Sing M → Sing M → ⋯` along `Sing(shiftT)`. -/
def telDiag : ℕ ⥤ SSet.{0} where
  obj _ := TopCat.toSSet.obj (TopCat.of MSig)
  map {i j} _ := TopCat.toSSet.map (TopCat.ofHom (shItC (j - i)))
  map_id i := by
    rw [Nat.sub_self, shItC_zero]
    exact TopCat.toSSet.map_id _
  map_comp {i j k} f g := by
    rw [← Functor.map_comp, ← TopCat.ofHom_comp]
    congr 2
    rw [← shItC_add]
    congr 1
    have := leOfHom f
    have := leOfHom g
    omega

/-- The cocone of stage inclusions into `Sing T`. -/
def telCocone : Cocone telDiag where
  pt := TopCat.toSSet.obj (TopCat.of Tel)
  ι :=
    { app := fun k => TopCat.toSSet.map (TopCat.ofHom (stgTCs k))
      naturality := fun i j f => by
        change TopCat.toSSet.map _ ≫ TopCat.toSSet.map _ = TopCat.toSSet.map _ ≫ 𝟙 _
        rw [← Functor.map_comp, ← TopCat.ofHom_comp, Category.comp_id]
        congr 2
        exact ContinuousMap.ext fun p => stgT_shIt' (leOfHom f) p }

theorem telSSetEquiv_map {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))
    (n : SimplexCategoryᵒᵖ) (x : (TopCat.toSSet.obj (TopCat.of A)).obj n) :
    (TopCat.of B).toSSetObjEquiv n ((TopCat.toSSet.map (TopCat.ofHom f)).app n x) =
      f.comp ((TopCat.of A).toSSetObjEquiv n x) := rfl

/-- **`Sing T` is the sequential colimit of `Sing M` along prepend-unit stabilization.** -/
def telCoconeIsColimit : IsColimit telCocone :=
  evaluationJointlyReflectsColimits _ fun n => Types.FilteredColimit.isColimitOf _ _
    (fun x => by
      obtain ⟨M, g, hg⟩ := exists_liftTel ((TopCat.of Tel).toSSetObjEquiv n x)
      refine ⟨M, ((TopCat.of MSig).toSSetObjEquiv n).symm g, ?_⟩
      apply ((TopCat.of Tel).toSSetObjEquiv n).injective
      change _ = (TopCat.of Tel).toSSetObjEquiv n ((TopCat.toSSet.map (TopCat.ofHom (stgTCs M))).app n _)
      rw [telSSetEquiv_map, Equiv.apply_symm_apply]
      exact ContinuousMap.ext fun t => (hg t).symm)
    (fun i j xi xj h => by
      refine ⟨i + j, homOfLE (Nat.le_add_right i j), homOfLE (Nat.le_add_left j i), ?_⟩
      apply ((TopCat.of MSig).toSSetObjEquiv n).injective
      change (TopCat.of MSig).toSSetObjEquiv n ((TopCat.toSSet.map (TopCat.ofHom (shItC (i + j - i)))).app n xi) =
        (TopCat.of MSig).toSSetObjEquiv n ((TopCat.toSSet.map (TopCat.ofHom (shItC (i + j - j)))).app n xj)
      have h' := congrArg ((TopCat.of Tel).toSSetObjEquiv n) h
      have h'' : ∀ t, stgT i ((TopCat.of MSig).toSSetObjEquiv n xi t) =
          stgT j ((TopCat.of MSig).toSSetObjEquiv n xj t) := fun t => by
        have := congrFun (congrArg DFunLike.coe h') t
        exact this
      refine ContinuousMap.ext fun t => ?_
      apply stgT_injective (i + j)
      change stgT (i + j) (shiftT^[i + j - i] ((TopCat.of MSig).toSSetObjEquiv n xi t)) =
        stgT (i + j) (shiftT^[i + j - j] ((TopCat.of MSig).toSSetObjEquiv n xj t))
      rw [stgT_shIt' (Nat.le_add_right i j), stgT_shIt' (Nat.le_add_left j i)]
      exact h'' t)

end StableAdams.ConnectiveComplexKTheory.KGeom
