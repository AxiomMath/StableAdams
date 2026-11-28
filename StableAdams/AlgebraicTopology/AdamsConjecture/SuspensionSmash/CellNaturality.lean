module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.QuotientMap
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Label maps of suspensions and smash powers

A map of labels `f : G → G'` induces maps of quotients `suspLabelMap f : S_G → S_{G'}` and
`smashLabelMap n f : S_G^{∧ n} → S_{G'}^{∧ n}`, continuous when `f` is
(`continuous_suspLabelMap`, `continuous_smashLabelMap`). The suspension map preserves the vertices
`v₋` and `v₊`. The smash map is functorial (`smashLabelMap_id`, `smashLabelMap_comp`), preserves
the basepoint (`smashLabelMap_base`) and commutes with the quotient maps `smashQ` by applying `f`
labelwise (`smashLabelMap_smashQ`).
-/

open Topology Set unitInterval StableAdams.SectionedFibrationClassification

universe u

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.SuspensionSmash

/-! ### Label maps -/

section LabelMap

variable {G G' G'' : Type u} [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace G'']

/-- The map of suspensions induced by a map of labels, `[g, t] ↦ [f g, t]`. -/
def suspLabelMap (f : G → G') : Susp G → Susp G' :=
  Quotient.map (fun x : G × I => (f x.1, x.2)) (by
    rintro x y (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩))

@[simp]
lemma suspLabelMap_mk (f : G → G') (x : G × I) :
    suspLabelMap f (Susp.mk G x) = Susp.mk G' (f x.1, x.2) := rfl

lemma continuous_suspLabelMap {f : G → G'} (hf : Continuous f) :
    Continuous (suspLabelMap f) :=
  (Susp.isQuotientMap_mk G).continuous_iff.2
    ((Susp.continuous_mk G').comp (by fun_prop : Continuous fun x : G × I => (f x.1, x.2)))

variable [One G] [One G'] [One G'']

@[simp]
lemma suspLabelMap_vMinus (f : G → G') : suspLabelMap f (vMinus G) = vMinus G' :=
  Susp.mk_zero _

@[simp]
lemma suspLabelMap_vPlus (f : G → G') : suspLabelMap f (vPlus G) = vPlus G' :=
  Susp.mk_one _

variable (n : ℕ)

/-- **The map of smash powers induced by a map of labels**, coordinatewise `suspLabelMap f`. -/
def smashLabelMap (f : G → G') : Smash (Susp G) (vMinus G) n → Smash (Susp G') (vMinus G') n :=
  Quotient.map (fun x : KPi (Susp G) n => KPi.ofPi _ n fun i => suspLabelMap f (KPi.toPi _ n x i))
    (by
      rintro x z (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i, show suspLabelMap f (x i) = vMinus G' by
          rw [show x i = vMinus G from hi, suspLabelMap_vMinus]⟩,
          ⟨j, show suspLabelMap f (z j) = vMinus G' by
          rw [show z j = vMinus G from hj, suspLabelMap_vMinus]⟩⟩)

lemma smashLabelMap_mk (f : G → G') (x : KPi (Susp G) n) :
    smashLabelMap n f (Smash.mk _ _ n x) =
      Smash.mk _ _ n (KPi.ofPi _ n fun i => suspLabelMap f (KPi.toPi _ n x i)) := rfl

/-- The induced map of smash powers is continuous for continuous `f`. -/
theorem continuous_smashLabelMap {f : G → G'} (hf : Continuous f) :
    Continuous (smashLabelMap n f) := by
  refine (Smash.isQuotientMap_mk _ _ n).continuous_iff.2 ((Smash.continuous_mk _ _ n).comp ?_)
  refine (KPi.continuous_iff (Susp G') n (T := KPi (Susp G) n) _).2 ?_
  exact continuous_pi fun i => (continuous_suspLabelMap hf).comp
    ((continuous_apply i).comp (KPi.continuous_toPi _ n))

lemma smashLabelMap_id : smashLabelMap n (id : G → G) = id := by
  funext q
  obtain ⟨x, rfl⟩ := Smash.mk_surjective _ _ n q
  refine congrArg (Smash.mk _ _ n) (funext fun i => ?_)
  obtain ⟨y, hy⟩ := Susp.mk_surjective G (x i)
  change suspLabelMap id (x i) = x i
  rw [← hy]; rfl

lemma smashLabelMap_comp (f : G → G') (f' : G' → G'') :
    smashLabelMap n (f' ∘ f) = smashLabelMap n f' ∘ smashLabelMap n f := by
  funext q
  obtain ⟨x, rfl⟩ := Smash.mk_surjective _ _ n q
  refine congrArg (Smash.mk _ _ n) (funext fun i => ?_)
  obtain ⟨y, hy⟩ := Susp.mk_surjective G (x i)
  change suspLabelMap (f' ∘ f) (x i) = suspLabelMap f' (suspLabelMap f (x i))
  rw [← hy]; rfl

@[simp]
lemma smashLabelMap_base (f : G → G') :
    smashLabelMap n f (Smash.base _ _ n) = Smash.base (Susp G') (vMinus G') n := by
  refine congrArg (Smash.mk _ _ n) (funext fun i => ?_)
  exact suspLabelMap_vMinus f

end LabelMap

section LabelMapCells

variable {G G' : Type u} [TopologicalSpace G] [TopologicalSpace G'] [Group G] [Group G']
  [LocallyCompactSpace G] [T2Space G] [LocallyCompactSpace G'] [T2Space G'] {n : ℕ}

lemma smashLabelMap_smashQ (f : G → G') (g : Fin n → G) (t : Fin n → I) :
    smashLabelMap n f (smashQ G n (g, t)) = smashQ G' n (f ∘ g, t) := rfl

end LabelMapCells

end StableAdams.ArithmeticFractureSquare.SuspensionSmash
