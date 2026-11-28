module

public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.UnitInterval
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Homotopy.MappingPathSpace.Presentations
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whiskering a basepoint

For a space `X` with a point `x₀`, `Wh X x₀` glues the interval `I` to `X` along `1 ~ x₀`; its basepoint is the free
end `0`.

* `WhRel`, `Wh`, `whI`, `whEnd`: the gluing relation, the whiskered space, the whisker and its free
  end;
* `whEmb`, `continuous_whEmb`, `whEmb_injective`, **`wh_t2`**: for `T2 X` the whiskered space is Hausdorff (continuous
  injection into `X × I`);
* **`wh_cg`**: it is compactly generated when `X` is.
-/

open unitInterval Topology Set

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {X : Type} [TopologicalSpace X] (x₀ : X)

/-- The gluing relation `x₀ ~ 1`. -/
inductive WhRel : X ⊕ I → X ⊕ I → Prop
  | glue : WhRel (.inl x₀) (.inr 1)

/-- **The whiskered space.** -/
def Wh : Type := Quot (WhRel x₀)

instance : TopologicalSpace (Wh x₀) := inferInstanceAs (TopologicalSpace (Quot (WhRel x₀)))

variable {x₀}

/-- The inclusion of the whisker. -/
def whI (s : I) : Wh x₀ := Quot.mk _ (.inr s)

variable (x₀) in
/-- The free end, the new basepoint. -/
def whEnd : Wh x₀ := whI 0

variable (x₀) in
/-- The comparison with `X × I`. -/
def whEmb : Wh x₀ → X × I :=
  Quot.lift (Sum.elim (fun x => (x, 1)) fun s => (x₀, s)) fun _ _ r => by cases r; rfl

theorem continuous_whEmb : Continuous (whEmb x₀) :=
  continuous_quot_lift _ (continuous_sum_dom.2 ⟨continuous_id.prodMk continuous_const,
    continuous_const.prodMk continuous_id⟩)

omit [TopologicalSpace X] in
theorem whEmb_injective : Function.Injective (whEmb x₀) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Quot.exists_rep a
  obtain ⟨b, rfl⟩ := Quot.exists_rep b
  rcases a with x | s <;> rcases b with y | t
  · have : x = y := congrArg Prod.fst hab
    rw [this]
  · have h1 : x = x₀ := congrArg Prod.fst hab
    have h2 : (1 : I) = t := congrArg Prod.snd hab
    subst h1; subst h2
    exact Quot.sound WhRel.glue
  · have h1 : x₀ = y := congrArg Prod.fst hab
    have h2 : s = 1 := congrArg Prod.snd hab
    subst h1; subst h2
    exact (Quot.sound WhRel.glue).symm
  · have : s = t := congrArg Prod.snd hab
    rw [this]

/-- **The whiskered space of a Hausdorff space is Hausdorff.** -/
theorem wh_t2 [T2Space X] : T2Space (Wh x₀) := T2Space.of_injective_continuous whEmb_injective continuous_whEmb

/-- **The whiskered space of a compactly generated space is compactly generated.** -/
theorem wh_cg [UCompactlyGeneratedSpace.{0} X] : UCompactlyGeneratedSpace.{0} (Wh x₀) :=
  uCompactlyGeneratedSpace_of_coinduced (X := X ⊕ I) continuous_quot_mk rfl

end StableAdams.ArithmeticFractureSquare.Coherent
