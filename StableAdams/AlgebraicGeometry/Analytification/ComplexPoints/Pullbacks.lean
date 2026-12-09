module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.OpenSubscheme
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Products
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of relative fibre products

* `isEmbedding_Pt_map_of_isImmersion`: an immersion of complex schemes gives a topological embedding of
  analytic point spaces (closed immersion into an open subscheme; from the closed-immersion and
  open-subscheme point theorems);
* `fibPtHomeomorph r f g : P(U ×_X V) ≃ₜ {(u, v) ∈ P(U) × P(V) | f u = g v}` for arbitrary maps
  `f : U ⟶ X`, `g : V ⟶ X` and any `r : X ⟶ Spec ℂ` (no separatedness needed: `U ×_X V ⟶ U ×_ℂ V` is
  always an immersion), the subspace topology of the product;
* `widePtHomeomorph r f n : P(U ×_X ⋯ ×_X U) ≃ₜ {p : Fin (n+1) → P(U) | ∀ i, f (p i) = f (p 0)}` for the
  `(n+1)`-fold wide pullback, the degree-`n` term of the Čech nerve of `f`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

section immersion

variable {Z W : Scheme.{0}} (s : W ⟶ SpecC) (i : Z ⟶ W) [IsImmersion i]

/-- **An immersion gives an embedding of analytic point spaces.** -/
theorem isEmbedding_Pt_map_of_isImmersion (sZ : Z ⟶ SpecC) (h : i ≫ s = sZ) :
    IsEmbedding (Pt.map sZ i h) := by
  subst h
  have hc := isClosedEmbedding_Pt_map_of_isClosedImmersion (i.coborderRange.ι ≫ s) i.liftCoborder (i ≫ s)
    (by rw [← Category.assoc, Scheme.Hom.liftCoborder_ι])
  have ho := (isOpenEmbedding_incl s i.coborderRange).1
  have e : Pt.map (i ≫ s) i rfl = Pt.incl s i.coborderRange ∘ Pt.map (i ≫ s) i.liftCoborder
      (by rw [← Category.assoc, Scheme.Hom.liftCoborder_ι]) := by
    funext x
    exact Subtype.ext (by simp [Pt.incl, Pt.map])
  rw [e]
  exact ho.isEmbedding.comp hc.isEmbedding

end immersion

/-- A point map with a point-map left inverse is an embedding. -/
lemma isEmbedding_Pt_map_of_retraction {A B : Scheme.{0}} {sA : A ⟶ SpecC} {sB : B ⟶ SpecC} (u : A ⟶ B)
    (v : B ⟶ A) (hu : u ≫ sB = sA) (hv : v ≫ sA = sB) (huv : u ≫ v = 𝟙 A) :
    IsEmbedding (Pt.map sA u hu) :=
  Function.LeftInverse.isEmbedding (f := Pt.map sB v hv)
    (fun x => Subtype.ext (by simp [Pt.map, huv])) (continuous_Pt_map _ _ _ _) (continuous_Pt_map _ _ _ _)

/-! ### Binary relative fibre products -/

section binary

variable {U V X : Scheme.{0}} (r : X ⟶ SpecC) (f : U ⟶ X) (g : V ⟶ X)

/-- The subspace `{(u, v) | f u = g v}` of `P(U) × P(V)`. -/
abbrev FibSet := {p : Pt (f ≫ r) × Pt (g ≫ r) // p.1.1 ≫ f = p.2.1 ≫ g}

lemma snd_str : pullback.snd f g ≫ g ≫ r = pullback.fst f g ≫ f ≫ r := by
  rw [← Category.assoc, ← pullback.condition, Category.assoc]

/-- The point map of a relative fibre product. -/
noncomputable def fibPt (x : Pt (pullback.fst f g ≫ f ≫ r)) : FibSet r f g :=
  ⟨(Pt.map _ (pullback.fst f g) rfl x, Pt.map _ (pullback.snd f g) (snd_str r f g) x), by
    show (x.1 ≫ pullback.fst f g) ≫ f = (x.1 ≫ pullback.snd f g) ≫ g
    rw [Category.assoc, Category.assoc, pullback.condition]⟩

/-- Its inverse, by the universal property. -/
noncomputable def fibPtInv (p : FibSet r f g) : Pt (pullback.fst f g ≫ f ≫ r) :=
  ⟨pullback.lift p.1.1.1 p.1.2.1 p.2, by rw [pullback.lift_fst_assoc]; exact p.1.1.2⟩

lemma continuous_fibPt : Continuous (fibPt r f g) :=
  ((continuous_Pt_map _ _ _ _).prodMk (continuous_Pt_map _ _ _ _)).subtype_mk _

lemma isInducing_fibPt : IsInducing (fibPt r f g) := by
  have hmd : pullback.mapDesc f g r ≫ prodStr (f ≫ r) (g ≫ r) = pullback.fst f g ≫ f ≫ r := by
    rw [prodStr, ← Category.assoc, pullback.mapDesc, pullback.lift_fst, Category.comp_id]
  have hemb := isEmbedding_Pt_map_of_isImmersion (prodStr (f ≫ r) (g ≫ r)) (pullback.mapDesc f g r) _ hmd
  have heq : Subtype.val ∘ fibPt r f g =
      prodPt (f ≫ r) (g ≫ r) ∘ Pt.map _ (pullback.mapDesc f g r) hmd := by
    funext x
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · show x.1 ≫ pullback.fst f g = (x.1 ≫ pullback.mapDesc f g r) ≫ pullback.fst _ _
      rw [Category.assoc, pullback.mapDesc, pullback.lift_fst, Category.comp_id]
    · show x.1 ≫ pullback.snd f g = (x.1 ≫ pullback.mapDesc f g r) ≫ pullback.snd _ _
      rw [Category.assoc, pullback.mapDesc, pullback.lift_snd, Category.comp_id]
  refine IsInducing.of_comp (continuous_fibPt r f g) continuous_subtype_val ?_
  rw [heq]
  exact ((prodPtHomeomorph (f ≫ r) (g ≫ r)).isEmbedding.comp hemb).isInducing

/-- **The analytic points of a relative fibre product**: `P(U ×_X V) ≃ₜ {(u, v) | f u = g v}`. -/
noncomputable def fibPtHomeomorph : Pt (pullback.fst f g ≫ f ≫ r) ≃ₜ FibSet r f g :=
  Equiv.toHomeomorphOfIsInducing
    { toFun := fibPt r f g
      invFun := fibPtInv r f g
      left_inv := fun _ => Subtype.ext (pullback.hom_ext (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _))
      right_inv := fun _ => Subtype.ext (Prod.ext (Subtype.ext (pullback.lift_fst _ _ _))
        (Subtype.ext (pullback.lift_snd _ _ _))) }
    (isInducing_fibPt r f g)

lemma fibPtHomeomorph_apply (x : Pt (pullback.fst f g ≫ f ≫ r)) : fibPtHomeomorph r f g x = fibPt r f g x := rfl

end binary

/-! ### Wide fibre powers (the Čech nerve) -/

section wide

variable {U X : Scheme.{0}} (r : X ⟶ SpecC) (f : U ⟶ X)

/-- The `(n+1)`-fold fibre power `U ×_X ⋯ ×_X U`. -/
noncomputable abbrev wPow (n : ℕ) : Scheme.{0} := widePullback X (fun _ : Fin (n + 1) => U) fun _ => f

/-- Its structure map over `Spec ℂ`. -/
noncomputable abbrev wStr (n : ℕ) : wPow f n ⟶ SpecC := WidePullback.base _ ≫ r

lemma π_str (n : ℕ) (i : Fin (n + 1)) : WidePullback.π (fun _ : Fin (n + 1) => f) i ≫ f ≫ r = wStr r f n := by
  rw [← Category.assoc, WidePullback.π_arrow]

/-- The point map of the fibre power, by the projections. -/
noncomputable def widePt (n : ℕ) (x : Pt (wStr r f n)) : Fin (n + 1) → Pt (f ≫ r) :=
  fun i => Pt.map _ (WidePullback.π _ i) (π_str r f n i) x

lemma continuous_widePt (n : ℕ) : Continuous (widePt r f n) :=
  continuous_pi fun _ => continuous_Pt_map _ _ _ _

/-- The splitting `U^{n+2}_X ⟶ U^{n+1}_X ×_X U`. -/
noncomputable def splitPow (n : ℕ) : wPow f (n + 1) ⟶ pullback (WidePullback.base (fun _ : Fin (n + 1) => f)) f :=
  pullback.lift (WidePullback.lift (WidePullback.base _) (fun i => WidePullback.π _ i.succ)
      (fun j => WidePullback.π_arrow _ _))
    (WidePullback.π _ 0) (by rw [WidePullback.lift_base, WidePullback.π_arrow])

lemma splitPow_fst_π (n : ℕ) (i : Fin (n + 1)) :
    splitPow f n ≫ pullback.fst _ _ ≫ WidePullback.π _ i = WidePullback.π _ i.succ := by
  rw [← Category.assoc, splitPow, pullback.lift_fst, WidePullback.lift_π]

lemma splitPow_snd (n : ℕ) : splitPow f n ≫ pullback.snd _ _ = WidePullback.π _ 0 := by
  rw [splitPow, pullback.lift_snd]

lemma splitPow_fst_base (n : ℕ) :
    splitPow f n ≫ pullback.fst _ _ ≫ WidePullback.base _ = WidePullback.base _ := by
  rw [← Category.assoc, splitPow, pullback.lift_fst, WidePullback.lift_base]

/-- Its inverse. -/
noncomputable def joinPow (n : ℕ) : pullback (WidePullback.base (fun _ : Fin (n + 1) => f)) f ⟶ wPow f (n + 1) :=
  WidePullback.lift (pullback.snd _ _ ≫ f)
    (fun i => Fin.cases (motive := fun _ => pullback (WidePullback.base (fun _ : Fin (n + 1) => f)) f ⟶ U)
      (pullback.snd _ _) (fun j => pullback.fst _ _ ≫ WidePullback.π _ j) i) (by
      intro i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        show (pullback.fst _ _ ≫ WidePullback.π (fun _ : Fin (n + 1) => f) j) ≫ f = pullback.snd _ _ ≫ f
        rw [Category.assoc, WidePullback.π_arrow, pullback.condition])

lemma splitPow_joinPow (n : ℕ) : splitPow f n ≫ joinPow f n = 𝟙 _ := by
  refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
  · rw [Category.assoc, joinPow, WidePullback.lift_π, Category.id_comp]
    cases j using Fin.cases with
    | zero => exact splitPow_snd f n
    | succ k => exact splitPow_fst_π f n k
  · rw [Category.assoc, joinPow, WidePullback.lift_base, Category.id_comp, ← Category.assoc, splitPow_snd,
      WidePullback.π_arrow]

lemma isInducing_widePt : ∀ n, IsInducing (widePt r f n)
  | 0 => by
    have hpi : IsEmbedding (Pt.map (wStr r f 0) (WidePullback.π (fun _ : Fin 1 => f) 0) (π_str r f 0 0)) :=
      isEmbedding_Pt_map_of_retraction _ (WidePullback.lift f (fun _ => 𝟙 U) (fun _ => Category.id_comp f)) _
        (by rw [wStr, ← Category.assoc, WidePullback.lift_base])
        (WidePullback.hom_ext _ _ _ (fun j => by
          obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp])
          (by rw [Category.assoc, WidePullback.lift_base, Category.id_comp, WidePullback.π_arrow]))
    exact IsInducing.of_comp (continuous_widePt r f 0) (continuous_apply 0) hpi.isInducing
  | n + 1 => by
    have hφ : splitPow f n ≫ pullback.fst _ _ ≫ WidePullback.base _ ≫ r = wStr r f (n + 1) := by
      rw [← Category.assoc, ← Category.assoc, Category.assoc (splitPow f n), splitPow_fst_base]
    have hψ : joinPow f n ≫ wStr r f (n + 1) = pullback.fst _ _ ≫ WidePullback.base _ ≫ r := by
      rw [wStr, ← Category.assoc, joinPow, WidePullback.lift_base, ← Category.assoc, ← pullback.condition,
        Category.assoc]
    have hsp := isEmbedding_Pt_map_of_retraction (splitPow f n) (joinPow f n) hφ hψ (splitPow_joinPow f n)
    let g : (Fin (n + 2) → Pt (f ≫ r)) → (Fin (n + 1) → Pt (f ≫ r)) × Pt (f ≫ r) :=
      fun p => (fun i => p i.succ, p 0)
    have hg : Continuous g := (continuous_pi fun i => continuous_apply _).prodMk (continuous_apply 0)
    have heq : g ∘ widePt r f (n + 1) =
        Prod.map (widePt r f n) id ∘ Subtype.val ∘ fibPt r (WidePullback.base (fun _ : Fin (n + 1) => f)) f ∘
          Pt.map _ (splitPow f n) hφ := by
      funext x
      refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
      · show x.1 ≫ WidePullback.π _ i.succ = ((x.1 ≫ splitPow f n) ≫ pullback.fst _ _) ≫ WidePullback.π _ i
        rw [Category.assoc, Category.assoc, splitPow_fst_π]
      · show x.1 ≫ WidePullback.π _ 0 = (x.1 ≫ splitPow f n) ≫ pullback.snd _ _
        rw [Category.assoc, splitPow_snd]
    refine IsInducing.of_comp (continuous_widePt r f (n + 1)) hg ?_
    rw [heq]
    exact ((isInducing_widePt n).prodMap IsInducing.id).comp
      (IsEmbedding.subtypeVal.isInducing.comp ((isInducing_fibPt r _ f).comp hsp.isInducing))

end wide

end StableAdams.AlgebraicPermutativeCategories
