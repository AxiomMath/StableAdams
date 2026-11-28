module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.SizeBound
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplicial sets on subsets of a fixed carrier

A `Carrier C` is a simplicial structure whose `n`-simplices form a subset of a fixed type `C`, with
underlying simplicial set `Carrier.toSSet`. Every simplicial set of size at most `#C` is isomorphic
to the simplicial set of such a structure (`exists_carrier_iso`).
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty Cardinal

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet

/-- A simplicial structure on subsets of a fixed carrier. -/
structure Carrier (C : Type u) where
  S : ℕ → Set C
  map : ∀ {m n : ℕ}, (⦋m⦌ ⟶ ⦋n⦌) → S n → S m
  map_id : ∀ (n : ℕ) (x : S n), map (𝟙 ⦋n⦌) x = x
  map_comp : ∀ {k m n : ℕ} (f : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n⦌) (x : S n), map (f ≫ g) x = map f (map g x)

variable {C : Type u}

/-- The simplicial set of a carrier structure. -/
def Carrier.toSSet (X : Carrier C) : SSet.{u} where
  obj U := X.S U.unop.len
  map θ := ↾(X.map θ.unop)
  map_id U := ConcreteCategory.hom_ext _ _ fun x => X.map_id _ x
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x => X.map_comp θ'.unop θ.unop x

/-- Every simplicial set of size at most `#C` has an isomorphic carrier structure. -/
lemma exists_carrier_iso (Y : SSet.{u}) (hY : size Y ≤ #C) : ∃ X : Carrier C, Nonempty (Y ≅ X.toSSet) := by
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hY
  let en : ∀ n : ℕ, Y _⦋n⦌ ≃ Set.range (fun y : Y _⦋n⦌ => e ⟨n, y⟩) := fun n =>
    Equiv.ofInjective _ fun y y' h => eq_of_heq (Sigma.mk.inj (e.injective h)).2
  let X : Carrier C :=
    { S := fun n => Set.range (fun y : Y _⦋n⦌ => e ⟨n, y⟩)
      map := fun {m n} f x => en m (Y.map f.op ((en n).symm x))
      map_id := fun n x => by
        change en n (Y.map (𝟙 _) ((en n).symm x)) = x
        rw [Functor.map_id_apply, Equiv.apply_symm_apply]
      map_comp := fun {k m n} f g x => by
        change en k (Y.map (f ≫ g).op ((en n).symm x)) = en k (Y.map f.op ((en m).symm (en m (Y.map g.op ((en n).symm x)))))
        rw [Equiv.symm_apply_apply, op_comp, Functor.map_comp_apply] }
  refine ⟨X, ⟨NatIso.ofComponents (fun U => (en U.unop.len).toIso) fun {U V} θ => ?_⟩⟩
  ext y
  change en V.unop.len (Y.map θ y) = en V.unop.len (Y.map θ.unop.op ((en U.unop.len).symm (en U.unop.len y)))
  rw [Equiv.symm_apply_apply]
  rfl

variable {B : Type u} [SmallCategory B]

end KanFill

end StableAdams.SectionedFibrationClassification
