module

public import StableAdams.Topology.Homotopy.Suspension.Basic
public import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Unreduced suspension on maps and homotopies
-/

open Topology ContinuousMap

namespace StableAdams.AlgebraicPermutativeCategories

universe u v w

variable {U : Type u} {V : Type v} {W : Type w} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace W]

/-- The map of presentations induced by `f`. -/
def suspPreMap (f : U → V) : ConePre U Unit → ConePre V Unit :=
  Sum.map id (Sum.map id (Prod.map f id))

lemma suspPreMap_respects (f : U → V) (a b : ConePre U Unit)
    (h : ConeRel (fun _ : U => ()) a b) :
    (Quot.mk _ (suspPreMap f a) : Susp V) = Quot.mk _ (suspPreMap f b) := by
  cases h with
  | tip u => exact Quot.sound (ConeRel.tip (f u))
  | base u => exact Quot.sound (ConeRel.base (f u))

/-- `Σ^u f : [u,t] ↦ [f u, t]`, the identity on both vertices. -/
noncomputable def Susp.map (f : C(U, V)) : C(Susp U, Susp V) where
  toFun := Quot.lift (fun a => Quot.mk _ (suspPreMap f a)) (suspPreMap_respects f)
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp
    (continuous_id.sumMap (continuous_id.sumMap (f.continuous.prodMap continuous_id))))

@[simp] lemma Susp.map_mk (f : C(U, V)) (u : U) (t : unitInterval) :
    Susp.map f (Susp.mk u t) = Susp.mk (f u) t := rfl
@[simp] lemma Susp.map_vminus (f : C(U, V)) : Susp.map f (Susp.vminus U) = Susp.vminus V := rfl
@[simp] lemma Susp.map_vplus (f : C(U, V)) : Susp.map f (Susp.vplus U) = Susp.vplus V := rfl

lemma Susp.map_id : Susp.map (ContinuousMap.id U) = ContinuousMap.id _ := by
  ext x
  induction x using Quot.ind with | mk a => rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> rfl

lemma Susp.map_comp (f : C(U, V)) (g : C(V, W)) :
    Susp.map (g.comp f) = (Susp.map g).comp (Susp.map f) := by
  ext x
  induction x using Quot.ind with | mk a => rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> rfl

/-- The suspension of a homotopy, fixing both vertices throughout. -/
noncomputable def Susp.mapHomotopy {f g : C(U, V)} (H : Homotopy f g) :
    HomotopyRel (Susp.map f) (Susp.map g) {Susp.vminus U, Susp.vplus U} where
  toFun p := Quot.lift (fun a => Quot.mk _ (suspPreMap (H.curry p.1) a))
    (suspPreMap_respects _) p.2
  continuous_toFun := by
    refine (isQuotientMap_quot_mk (r := ConeRel (fun _ : U => ()))).continuous_lift_prod_right ?_
    change Continuous fun p : unitInterval × ConePre U Unit =>
      (Quot.mk _ (suspPreMap (H.curry p.1) p.2) : Susp V)
    refine continuous_quot_mk.comp ?_
    let Ψ : (unitInterval × Unit) ⊕ (unitInterval × (U × unitInterval)) → ConePre V Unit :=
      Sum.elim (fun _ => .inr (.inl ())) (fun q => .inr (.inr (H (q.1, q.2.1), q.2.2)))
    let Φ : (unitInterval × Unit) ⊕ (unitInterval × (Unit ⊕ (U × unitInterval))) →
        ConePre V Unit :=
      Sum.elim (fun _ => .inl ()) (fun q => Ψ (Homeomorph.prodSumDistrib q))
    have hΨ : Continuous Ψ := continuous_sum_dom.mpr ⟨continuous_const,
      continuous_inr.comp (continuous_inr.comp ((H.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
        (continuous_snd.comp continuous_snd)))⟩
    have hΦ : Continuous Φ := continuous_sum_dom.mpr ⟨continuous_const,
      hΨ.comp (Homeomorph.prodSumDistrib).continuous⟩
    have : (fun p : unitInterval × ConePre U Unit => suspPreMap (H.curry p.1) p.2) =
        Φ ∘ Homeomorph.prodSumDistrib := by
      funext ⟨s, a⟩
      rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> rfl
    rw [this]
    exact hΦ.comp (Homeomorph.prodSumDistrib).continuous
  map_zero_left x := by
    induction x using Quot.ind with | mk a => rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> simp [suspPreMap] <;> rfl
  map_one_left x := by
    induction x using Quot.ind with | mk a => rcases a with ⟨⟩ | ⟨⟩ | ⟨u, t⟩ <;> simp [suspPreMap] <;> rfl
  prop' s x hx := by
    rcases hx with rfl | rfl <;> rfl

/-- A pointed homotopy equivalence: based maps both ways with based inverse homotopies. -/
structure PointedHomotopyEquiv (X : Type u) (Y : Type v) [TopologicalSpace X]
    [TopologicalSpace Y] (x₀ : X) (y₀ : Y) where
  /-- The forward map. -/
  toFun : C(X, Y)
  /-- The inverse map. -/
  invFun : C(Y, X)
  map_base : toFun x₀ = y₀
  inv_base : invFun y₀ = x₀
  left_inv : Nonempty (HomotopyRel (invFun.comp toFun) (ContinuousMap.id X) {x₀})
  right_inv : Nonempty (HomotopyRel (toFun.comp invFun) (ContinuousMap.id Y) {y₀})

/-- A homotopy equivalence induces
a pointed homotopy equivalence of unreduced suspensions, based at `v₋`; the inverse homotopies
fix both vertices. -/
noncomputable def Susp.homotopyEquiv (e : U ≃ₕ V) :
    PointedHomotopyEquiv (Susp U) (Susp V) (Susp.vminus U) (Susp.vminus V) where
  toFun := Susp.map e.toFun
  invFun := Susp.map e.invFun
  map_base := rfl
  inv_base := rfl
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{ toHomotopy := (Susp.mapHomotopy H).toHomotopy.cast (by rw [Susp.map_comp])
              (by rw [Susp.map_id])
             prop' := by rintro s x rfl; rfl }⟩
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    exact ⟨{ toHomotopy := (Susp.mapHomotopy H).toHomotopy.cast (by rw [Susp.map_comp])
              (by rw [Susp.map_id])
             prop' := by rintro s x rfl; rfl }⟩

end StableAdams.AlgebraicPermutativeCategories
