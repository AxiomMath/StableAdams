module

public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Loop maps detected at the basepoint

For a based map `g : Y → Y'`, the loop map
`Ω g = pathPost g : Path y y → Path y' y'` is a weak homotopy equivalence (at *all* components)
as soon as `g` is bijective on every positive homotopy group at the basepoint
(`isWeakHomotopyEquivalence_pathPost`).

* right translation `transR γ : β ↦ β · γ` of path spaces is a weak homotopy equivalence, with
  explicit uniform homotopies `(β · γ) · γ⁻¹ ≃ β` built from Mathlib's reparametrizations
  (`homotopic_transR_symm_comp`);
* components: `π₀(Ω Y) ≃ π₁(Y, y)` naturally (`pathComponentsEquiv`);
* the constant component: `π_{k+1}(Ω Y, const) ≃ π_{k+2}(Y, y)` naturally, by the ordered
  cubical loop shift `PuncturedCellRetraction.loopShiftHomeo`;
* other components by translation and change of basepoint.
-/

open CategoryTheory
open scoped Topology Topology.Homotopy unitInterval ContinuousMap

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak

section Translation

variable {X : Type u} [TopologicalSpace X] {x y z : X}

/-- The reparametrization of a continuous family of paths. -/
def reparamFamily {P : Type v} [TopologicalSpace P] (A : C(P, Path x y)) (f : I → I)
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) : C(P, Path x y) :=
  ⟨fun p => (A p).reparam f hf h0 h1, Path.continuous_uncurry_iff.1 <| by
    have hA : Continuous ↿(fun p => A p) := Path.continuous_uncurry_iff.2 A.continuous
    exact hA.comp (continuous_fst.prodMk (hf.comp continuous_snd))⟩

/-- A reparametrization of a continuous family of paths is homotopic to the family. -/
lemma homotopic_reparam {P : Type v} [TopologicalSpace P] (A : C(P, Path x y)) (f : I → I)
    (hf : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    A.Homotopic (reparamFamily A f hf h0 h1) := by
  have hA : Continuous ↿(fun p => A p) := Path.continuous_uncurry_iff.2 A.continuous
  refine ⟨{ toFun := fun sp => (Path.Homotopy.reparam (A sp.2) f hf h0 h1).eval sp.1
            continuous_toFun := ?_
            map_zero_left := fun p => by simp
            map_one_left := fun p => by simp; rfl }⟩
  refine Path.continuous_uncurry_iff.1 ?_
  change Continuous fun q : (I × P) × I => A q.1.2 ⟨σ q.1.1 * q.2 + q.1.1 * f q.2, _⟩
  refine hA.comp (continuous_fst.snd.prodMk ?_)
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- Right translation `β ↦ β · γ` of path spaces. -/
def transR (γ : Path y z) : C(Path x y, Path x z) :=
  ⟨fun β => β.trans γ, Path.continuous_trans.comp (continuous_id.prodMk continuous_const)⟩

@[simp] lemma transR_apply (γ : Path y z) (β : Path x y) : transR γ β = β.trans γ := rfl

/-- **`(β · γ) · γ⁻¹ ≃ β`, uniformly in `β`.** -/
lemma homotopic_transR_symm_comp (γ : Path y z) :
    ((transR γ.symm).comp (transR (x := x) γ)).Homotopic (ContinuousMap.id _) := by
  -- `β · (γ · γ⁻¹)`
  let A : C(Path x y, Path x y) :=
    ⟨fun β => β.trans (γ.trans γ.symm), Path.continuous_trans.comp
      (continuous_id.prodMk continuous_const)⟩
  -- step 1: `(β · γ) · γ⁻¹ ≃ β · (γ · γ⁻¹)`
  let fA : I → I := fun t =>
    ⟨Path.Homotopy.transAssocReparamAux t, Path.Homotopy.transAssocReparamAux_mem_I t⟩
  have hfA : Continuous fA := by fun_prop
  have h1 : ((transR γ.symm).comp (transR (x := x) γ)).Homotopic A := by
    have h := homotopic_reparam A fA hfA (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
      (Subtype.ext Path.Homotopy.transAssocReparamAux_one)
    have e : reparamFamily A fA hfA (Subtype.ext Path.Homotopy.transAssocReparamAux_zero)
        (Subtype.ext Path.Homotopy.transAssocReparamAux_one) =
        (transR γ.symm).comp (transR (x := x) γ) := by
      ext β : 1
      exact (Path.Homotopy.trans_assoc_reparam β γ γ.symm).symm
    rw [e] at h
    exact h.symm
  -- step 2: `β · (γ · γ⁻¹) ≃ β · refl`
  let B : C(Path x y, Path x y) :=
    ⟨fun β => β.trans (Path.refl y), Path.continuous_trans.comp
      (continuous_id.prodMk continuous_const)⟩
  have h2 : B.Homotopic A := by
    let G := Path.Homotopy.reflTransSymm γ
    have hG : Continuous fun s : I => G.eval s :=
      Path.continuous_uncurry_iff.1 (G.continuous.comp continuous_id)
    refine ⟨{ toFun := fun sβ => sβ.2.trans (G.eval sβ.1)
              continuous_toFun := Path.continuous_trans.comp
                (continuous_snd.prodMk (hG.comp continuous_fst))
              map_zero_left := fun β => by
                change β.trans (G.eval 0) = β.trans (Path.refl y)
                rw [Path.Homotopy.eval_zero]
              map_one_left := fun β => by
                change β.trans (G.eval 1) = β.trans (γ.trans γ.symm)
                rw [Path.Homotopy.eval_one] }⟩
  -- step 3: `β ≃ β · refl`
  let fR : I → I := fun t =>
    ⟨Path.Homotopy.transReflReparamAux t, Path.Homotopy.transReflReparamAux_mem_I t⟩
  have hfR : Continuous fR := by fun_prop
  have h3 : (ContinuousMap.id (Path x y)).Homotopic B := by
    have h := homotopic_reparam (ContinuousMap.id (Path x y)) fR hfR
      (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
      (Subtype.ext Path.Homotopy.transReflReparamAux_one)
    have e : reparamFamily (ContinuousMap.id (Path x y)) fR hfR
        (Subtype.ext Path.Homotopy.transReflReparamAux_zero)
        (Subtype.ext Path.Homotopy.transReflReparamAux_one) = B := by
      ext β : 1
      exact (Path.Homotopy.trans_refl_reparam β).symm
    rw [e] at h
    exact h
  exact h1.trans (h2.symm.trans h3.symm)

/-- Right translation is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquivalence_transR (γ : Path y z) :
    IsWeakHomotopyEquivalence (transR (x := x) γ) := by
  refine IsWeakHomotopyEquivalence.of_comp_of_comp (g := transR γ.symm)
    (IsWeakHomotopyEquivalence.of_homotopic (homotopic_transR_symm_comp γ).symm
      IsWeakHomotopyEquivalence.id) ?_
  have h := homotopic_transR_symm_comp (x := x) γ.symm
  rw [Path.symm_symm] at h
  exact IsWeakHomotopyEquivalence.of_homotopic h.symm IsWeakHomotopyEquivalence.id

end Translation

/-! ### Loop maps -/

section LoopMap

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

variable {X : Type u} {Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- `hgMap` (target basepoint given by an equation) and `homotopyGroupMap` have the same
bijectivity. -/
lemma bijective_hgMap_iff {N : Type*} (g : C(X, Y)) (hg : g x = y) :
    Function.Bijective (hgMap (N := N) g hg) ↔
      Function.Bijective (homotopyGroupMap N g x) := by
  subst hg
  have : hgMap (N := N) g rfl = homotopyGroupMap N g x := by
    funext a
    induction a using Quotient.inductionOn
    rfl
  rw [this]

lemma bijective_homotopyGroupMap_congr {N : Type*} {f f' : C(X, Y)} (h : f = f') (x : X) :
    Function.Bijective (homotopyGroupMap N f x) ↔ Function.Bijective (homotopyGroupMap N f' x) := by
  subst h; rfl

/-- The path components of the loop space are the elements of `π₁` (with index `Unit`). -/
def pathComponentsEquiv (x : X) : ZerothHomotopy (Path x x) ≃ HomotopyGroup Unit X x :=
  Quotient.congr (pathGenLoopHomeo x).toEquiv fun p q => by
    change Joined p q ↔ GenLoop.Homotopic (pathGenLoopHomeo x p) (pathGenLoopHomeo x q)
    rw [homotopic_iff_joined]
    exact ⟨fun h => h.map (pathGenLoopHomeo x).continuous, fun h => by
      simpa using h.map (pathGenLoopHomeo x).symm.continuous⟩

lemma pathComponentsEquiv_natural (g : C(X, Y)) (hg : g x = y) (a : ZerothHomotopy (Path x x)) :
    pathComponentsEquiv y (zerothMap (pathPost g hg) a) =
      hgMap g hg (pathComponentsEquiv x a) := by
  induction a using Quotient.inductionOn with
  | h β => rfl

/-- Reindexing `π_1` along `Unit ≃ Fin 1`. -/
def unitFinEquiv (x : X) : HomotopyGroup Unit X x ≃ HomotopyGroup (Fin 1) X x :=
  homotopyGroupEquivOfHomeomorph (GenLoop.congr x (Equiv.ofUnique Unit (Fin 1)))

lemma unitFinEquiv_natural (g : C(X, Y)) (hg : g x = y) (a : HomotopyGroup Unit X x) :
    unitFinEquiv y (hgMap g hg a) = hgMap g hg (unitFinEquiv x a) := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg hgMk (congr_natural _ g hg p)

/-- Components: `π₀(Ω g)` is bijective when `π₁(g)` is. -/
lemma bijective_zerothMap_pathPost (g : C(X, Y)) (hg : g x = y)
    (h : Function.Bijective (homotopyGroupMap (Fin 1) g x)) :
    Function.Bijective (zerothMap (pathPost g hg)) := by
  have h1 : Function.Bijective (hgMap (N := Fin 1) g hg) := (bijective_hgMap_iff g hg).2 h
  have hcomm : (unitFinEquiv y ∘ pathComponentsEquiv y) ∘ zerothMap (pathPost g hg) =
      hgMap (N := Fin 1) g hg ∘ (unitFinEquiv x ∘ pathComponentsEquiv x) := by
    funext a
    simp only [Function.comp_apply]
    rw [pathComponentsEquiv_natural, unitFinEquiv_natural]
  have h2 : Function.Bijective ((unitFinEquiv y ∘ pathComponentsEquiv y) ∘
      zerothMap (pathPost g hg)) := by
    rw [hcomm]
    exact h1.comp ((unitFinEquiv x).bijective.comp (pathComponentsEquiv x).bijective)
  exact (Function.Bijective.of_comp_iff' ((unitFinEquiv y).bijective.comp
    (pathComponentsEquiv y).bijective) _).1 h2

/-- The constant component: `π_{k+1}(Ω g, const)` is bijective when `π_{k+2}(g)` is. -/
lemma bijective_pathPost_refl (g : C(X, Y)) (hg : g x = y) (k : ℕ)
    (h : Function.Bijective (homotopyGroupMap (Fin (k + 2)) g x)) :
    Function.Bijective (homotopyGroupMap (Fin (k + 1)) (pathPost g hg) (Path.refl x)) := by
  rw [← bijective_hgMap_iff (pathPost g hg) (pathPost_refl g hg)]
  have h1 : Function.Bijective (hgMap (N := Fin (k + 2)) g hg) := (bijective_hgMap_iff g hg).2 h
  have hcomm : (loopShiftMulEquiv k y) ∘ hgMap (pathPost g hg) (pathPost_refl g hg) =
      hgMap g hg ∘ (loopShiftMulEquiv k x) := funext (loopShiftMulEquiv_natural k g hg)
  have h2 : Function.Bijective ((loopShiftMulEquiv k y) ∘
      hgMap (pathPost g hg) (pathPost_refl g hg)) := by
    rw [hcomm]
    exact h1.comp (loopShiftMulEquiv k x).bijective
  exact (Function.Bijective.of_comp_iff' (loopShiftMulEquiv k y).bijective _).1 h2

lemma pathPost_comp_transR (g : C(X, Y)) (hg : g x = y) (γ : Path x x) :
    (pathPost g hg).comp (transR (x := x) γ) = (transR (pathPost g hg γ)).comp (pathPost g hg) := by
  ext β s
  change g ((β.trans γ) s) = ((pathPost g hg β).trans (pathPost g hg γ)) s
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs <;> rfl

/-- **Loop maps are detected at the basepoint**: if `g` is bijective on every positive homotopy
group at the basepoint, then `Ω g` is a weak homotopy equivalence at all components. -/
theorem isWeakHomotopyEquivalence_pathPost (g : C(X, Y)) (hg : g x = y)
    (h : ∀ k : ℕ, Function.Bijective (homotopyGroupMap (Fin (k + 1)) g x)) :
    IsWeakHomotopyEquivalence (pathPost g hg) := by
  refine ⟨bijective_zerothMap_pathPost g hg (h 0), fun k γ => ?_⟩
  -- at `refl · γ`
  have hT := isWeakHomotopyEquivalence_transR (x := x) γ
  have hT' := isWeakHomotopyEquivalence_transR (x := y) (pathPost g hg γ)
  have h0 := bijective_pathPost_refl g hg k (h (k + 1))
  have hC2 : Function.Bijective (homotopyGroupMap (Fin (k + 1))
      ((transR (pathPost g hg γ)).comp (pathPost g hg)) (Path.refl x)) := by
    rw [homotopyGroupMap_comp]
    exact (hT'.2 k _).comp h0
  have hC1 := (bijective_homotopyGroupMap_congr (pathPost_comp_transR g hg γ).symm _).1 hC2
  rw [homotopyGroupMap_comp] at hC1
  have hγ : Function.Bijective (homotopyGroupMap (Fin (k + 1)) (pathPost g hg)
      ((Path.refl x).trans γ)) :=
    (Function.Bijective.of_comp_iff _ (hT.2 k (Path.refl x))).1 hC1
  -- move to `γ`
  let F := Path.Homotopy.reflTrans γ
  have hF : Continuous fun s : I => F.eval s :=
    Path.continuous_uncurry_iff.1 (F.continuous.comp continuous_id)
  let p : Path ((Path.refl x).trans γ) γ :=
    { toFun := fun s => F.eval s
      continuous_toFun := hF
      source' := Path.Homotopy.eval_zero F
      target' := Path.Homotopy.eval_one F }
  exact bijective_homotopyGroupMap_of_path (k + 1) (pathPost g hg) p hγ

end LoopMap

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.LoopWeak
