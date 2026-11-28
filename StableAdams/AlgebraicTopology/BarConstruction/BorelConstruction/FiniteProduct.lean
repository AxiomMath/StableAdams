module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.Product
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.BorelGeneralLinear
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite products of action bars

For finitely many continuous right actions `α t` of `H t` on `X t` (`t : Fin n`), the factorwise action
of `∀ t, H t` on `∀ t, X t` is `piAction α`.  Given a second family `β t` of `G t` on the same spaces
and continuous homomorphisms `φ t : H t →* G t` along which the identity is equivariant, the
product comparison `B(∀ H, ∀ X) ⟶ B(∀ G, ∀ X)` is a rational homology isomorphism as soon as every
factor comparison is (`isIso_piComparison`), for every `n`, including the empty product `n = 0`.
The proof splits off the first factor (`piSplitHomeo`, `piSplitMulEquiv`) and applies the Künneth
comparison `isIso_homologyMap_actMap_prod`.
-/

noncomputable section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory

/-! ### Splitting off the first coordinate -/

section Split

variable {n : ℕ} (A : Fin (n + 1) → Type)

/-- `(∀ t, A t) ≃ A 0 × ∀ t, A t.succ`. -/
def piSplit : (∀ t, A t) ≃ A 0 × ∀ t : Fin n, A t.succ where
  toFun f := (f 0, fun t => f t.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := Prod.ext (Fin.cons_zero (α := A) p.1 p.2) (funext fun t => Fin.cons_succ (α := A) p.1 p.2 t)

theorem continuous_fin_cons {Y : Type} [TopologicalSpace Y] [∀ t, TopologicalSpace (A t)]
    {f : Y → A 0} {g : Y → ∀ t : Fin n, A t.succ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun y => (Fin.cons (f y) (g y) : ∀ t, A t) := by
  refine continuous_pi fun t => ?_
  refine Fin.cases ?_ (fun t => ?_) t
  · simp only [Fin.cons_zero]; exact hf
  · simp only [Fin.cons_succ]; exact (continuous_apply t).comp hg

/-- The homeomorphism splitting off the first factor. -/
def piSplitHomeo [∀ t, TopologicalSpace (A t)] : (∀ t, A t) ≃ₜ A 0 × ∀ t : Fin n, A t.succ where
  toEquiv := piSplit A
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun t => continuous_apply t.succ)
  continuous_invFun := continuous_fin_cons A continuous_fst continuous_snd

/-- The group isomorphism splitting off the first factor. -/
def piSplitMulEquiv [∀ t, Group (A t)] : (∀ t, A t) ≃* A 0 × ∀ t : Fin n, A t.succ where
  toEquiv := piSplit A
  map_mul' _ _ := rfl

end Split

/-! ### The product action -/

section PiAction

variable {ι : Type} [Fintype ι] {H : ι → Type} [∀ t, Group (H t)] [∀ t, TopologicalSpace (H t)]
  [∀ t, IsTopologicalGroup (H t)] [∀ t, TopologicalSpace.MetrizableSpace (H t)]
  {X : ι → Type} [∀ t, TopologicalSpace (X t)] [∀ t, TopologicalSpace.MetrizableSpace (X t)]

theorem continuous_piAct {α : ∀ t, ContRightAction (X t) (H t)}
    (hα : ∀ t, Continuous fun p : X t × H t => (α t).act p.1 p.2) :
    Continuous fun p : (∀ t, X t) × (∀ t, H t) => fun t => (α t).act (p.1 t) (p.2 t) :=
  continuous_pi fun t => (hα t).comp
    (((continuous_apply t).comp continuous_fst).prodMk ((continuous_apply t).comp continuous_snd))

/-- The factorwise action of `∀ t, H t` on `∀ t, X t`. -/
def piAction (α : ∀ t, ContRightAction (X t) (H t))
    (hα : ∀ t, Continuous fun p : X t × H t => (α t).act p.1 p.2) :
    ContRightAction (∀ t, X t) (∀ t, H t) where
  act x h t := (α t).act (x t) (h t)
  act_one _ := funext fun t => (α t).act_one _
  act_mul _ _ _ := funext fun t => (α t).act_mul _ _ _
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction (∀ t, H t)).continuous_mul
  continuous_act := (continuous_piAct hα).comp continuous_kspace_val

theorem continuous_piAction (α : ∀ t, ContRightAction (X t) (H t))
    (hα : ∀ t, Continuous fun p : X t × H t => (α t).act p.1 p.2) :
    Continuous fun p : (∀ t, X t) × (∀ t, H t) => (piAction α hα).act p.1 p.2 :=
  continuous_piAct hα

end PiAction

/-! ### Product comparisons -/

section Comparison

/-- The data of a family of comparisons: actions of `H t` and `G t` on `X t`, and continuous
homomorphisms `φ t : H t →* G t` along which the identity of `X t` is equivariant. -/
structure CompFamily (n : ℕ) where
  H : Fin n → Type
  G : Fin n → Type
  X : Fin n → Type
  [grpH : ∀ t, Group (H t)]
  [topH : ∀ t, TopologicalSpace (H t)]
  [tgH : ∀ t, IsTopologicalGroup (H t)]
  [metH : ∀ t, TopologicalSpace.MetrizableSpace (H t)]
  [grpG : ∀ t, Group (G t)]
  [topG : ∀ t, TopologicalSpace (G t)]
  [tgG : ∀ t, IsTopologicalGroup (G t)]
  [metG : ∀ t, TopologicalSpace.MetrizableSpace (G t)]
  [topX : ∀ t, TopologicalSpace (X t)]
  [metX : ∀ t, TopologicalSpace.MetrizableSpace (X t)]
  α : ∀ t, ContRightAction (X t) (H t)
  β : ∀ t, ContRightAction (X t) (G t)
  hα : ∀ t, Continuous fun p : X t × H t => (α t).act p.1 p.2
  hβ : ∀ t, Continuous fun p : X t × G t => (β t).act p.1 p.2
  φ : ∀ t, H t →* G t
  hφ : ∀ t, Continuous (φ t)
  compat : ∀ t x h, (α t).act x h = (β t).act x (φ t h)

attribute [instance] CompFamily.grpH CompFamily.topH CompFamily.tgH CompFamily.metH
  CompFamily.grpG CompFamily.topG CompFamily.tgG CompFamily.metG CompFamily.topX CompFamily.metX

namespace CompFamily

variable {n : ℕ} (F : CompFamily n)

/-- The comparison of the `t`-th factor. -/
abbrev factorMap (t : Fin n) : (F.α t).actionCat.singNerve ⟶ (F.β t).actionCat.singNerve :=
  actMap (F.α t) (F.β t) id continuous_id (F.φ t) (F.hφ t) (F.compat t)

/-- The product homomorphism. -/
def piHom : (∀ t, F.H t) →* ∀ t, F.G t :=
  MonoidHom.pi fun t => (F.φ t).comp (Pi.evalMonoidHom F.H t)

theorem continuous_piHom : Continuous F.piHom :=
  continuous_pi fun t => (F.hφ t).comp (continuous_apply t)

/-- The source product action. -/
abbrev piα : ContRightAction (∀ t, F.X t) (∀ t, F.H t) := piAction F.α F.hα

/-- The target product action. -/
abbrev piβ : ContRightAction (∀ t, F.X t) (∀ t, F.G t) := piAction F.β F.hβ

theorem piCompat (x : ∀ t, F.X t) (h : ∀ t, F.H t) :
    id (F.piα.act x h) = F.piβ.act (id x) (F.piHom h) :=
  funext fun t => F.compat t (x t) (h t)

/-- **The product comparison** `B(∀ H, ∀ X) ⟶ B(∀ G, ∀ X)`. -/
abbrev piMap : F.piα.actionCat.singNerve ⟶ F.piβ.actionCat.singNerve :=
  actMap F.piα F.piβ id continuous_id F.piHom F.continuous_piHom F.piCompat

/-- The family without its first factor. -/
def tail (F : CompFamily (n + 1)) : CompFamily n where
  H t := F.H t.succ
  G t := F.G t.succ
  X t := F.X t.succ
  α t := F.α t.succ
  β t := F.β t.succ
  hα t := F.hα t.succ
  hβ t := F.hβ t.succ
  φ t := F.φ t.succ
  hφ t := F.hφ t.succ
  compat t := F.compat t.succ

end CompFamily

open CompFamily

/-- The empty product: all groups are trivial, so the comparison is a rational isomorphism. -/
theorem isIso_piMap_zero (F : CompFamily 0) (N : ℕ) :
    IsIso (SSet.homologyMap F.piMap ratCoeff N) :=
  isIso_homologyMap_actMap_of_group_homotopyEquiv _ _ _ _ _
    (Homeomorph.homeomorphOfUnique (∀ t, F.H t) (∀ t, F.G t)).toHomotopyEquiv
    (fun _ => Subsingleton.elim _ _) N

/-- The splitting of the source action. -/
theorem isIso_splitα {n : ℕ} (F : CompFamily (n + 1)) :
    IsIso (actMap F.piα (prodAction (F.α 0) F.tail.piα (F.hα 0) (continuous_piAction _ _))
      (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.H).toMonoidHom
      (piSplitHomeo F.H).continuous (fun _ _ => rfl)) :=
  isIso_actMap _ _ (piSplitHomeo F.X) (piSplitMulEquiv F.H) (piSplitHomeo F.H).continuous
    (piSplitHomeo F.H).symm.continuous (fun _ _ => rfl)

theorem isIso_splitβ {n : ℕ} (F : CompFamily (n + 1)) :
    IsIso (actMap F.piβ (prodAction (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _))
      (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.G).toMonoidHom
      (piSplitHomeo F.G).continuous (fun _ _ => rfl)) :=
  isIso_actMap _ _ (piSplitHomeo F.X) (piSplitMulEquiv F.G) (piSplitHomeo F.G).continuous
    (piSplitHomeo F.G).symm.continuous (fun _ _ => rfl)

/-- **Finite products of rational comparisons of action bars**, for every `n` including `0`. -/
theorem isIso_piComparison {n : ℕ} (F : CompFamily n)
    (hF : ∀ t N, IsIso (SSet.homologyMap (F.factorMap t) ratCoeff N)) (N : ℕ) :
    IsIso (SSet.homologyMap F.piMap ratCoeff N) := by
  induction n generalizing N with
  | zero => exact isIso_piMap_zero F N
  | succ n ih =>
    have htail := fun N => ih F.tail (fun t => hF t.succ) N
    have hprod := isIso_homologyMap_actMap_prod (F.α 0) F.tail.piα (F.hα 0)
      (continuous_piAction _ _) (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _)
      id continuous_id (F.φ 0) (F.hφ 0) (F.compat 0) id continuous_id F.tail.piHom
      F.tail.continuous_piHom F.tail.piCompat (hF 0) htail N
    have h1 := isIso_splitα F
    have h2 := isIso_splitβ F
    refine isIso_of_comp_iso F.piMap
      (actMap F.piβ (prodAction (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _))
        (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.G).toMonoidHom
        (piSplitHomeo F.G).continuous (fun _ _ => rfl))
      (actMap F.piα (prodAction (F.α 0) F.tail.piα (F.hα 0) (continuous_piAction _ _))
        (piSplitHomeo F.X) (piSplitHomeo F.X).continuous (piSplitMulEquiv F.H).toMonoidHom
        (piSplitHomeo F.H).continuous (fun _ _ => rfl)) (prodActMapOf (F.α 0) F.tail.piα (F.hα 0)
      (continuous_piAction _ _) (F.β 0) F.tail.piβ (F.hβ 0) (continuous_piAction _ _)
      id continuous_id (F.φ 0) (F.hφ 0) (F.compat 0) id continuous_id F.tail.piHom
      F.tail.continuous_piHom F.tail.piCompat) ?_ N
    exact actBar_ext _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

end Comparison

end StableAdams.ConnectiveComplexKTheory
