module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Naturality
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectBarColumns
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels of the componentwise localization as explicit coproducts; levelwise weak equivalences

Generic:

* **`fibSigmaIso r X : A(X) ≅ ∐_v fib r X v`** (explicit coproduct `TwoSidedGrothendieckInvariance.FixedObj.SigmaSS`): every level of
  a rank-graded Γ-space is the disjoint union of its rank fibres;
* `locFam r L X : Option (NZ X) → SSet` (`none ↦` the point, `some v ↦ L(fib r X v)`) and
  **`locSigmaIso r L X : A_L(X) ≅ ∐_o locFam r L X o`**;
* **`locHom_sigma`**: through these isomorphisms `locHom φ` is the coproduct of the identity of the point and the maps
  `L(fibHom φ X v)`; hence **`locHom_weak`**: if `L` preserves weak equivalences and `φ` is a weak equivalence on every
  nonzero-rank fibre, then `locHom φ` is a levelwise weak equivalence.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M]

section Fibres

variable {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (X : FinPt)

lemma sigma_fib_eq {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) (w w' : Vec M X) (h : rk r σ = w)
    (h' : rk r σ = w') : (⟨w, ⟨σ, h⟩⟩ : Σ v, (fib r X v).obj K) = ⟨w', ⟨σ, h'⟩⟩ := by
  subst h
  subst h'
  rfl

/-- **Every level is the disjoint union of its rank fibres.** -/
def fibSigmaIso : PtSSet.toSSet.obj (A.obj.obj X) ≅ SigmaSS (fib r X) :=
  NatIso.ofComponents (fun K => Equiv.toIso
    { toFun := fun σ => ⟨rk r σ, ⟨σ, rfl⟩⟩
      invFun := fun e => e.2.1
      left_inv := fun _ => rfl
      right_inv := fun e => by
        obtain ⟨v, σ, hσ⟩ := e
        subst hσ
        rfl })
    fun {K K'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun σ => ?_
      change (⟨rk r (((A.obj.obj X).map θ).toFun σ), ⟨((A.obj.obj X).map θ).toFun σ, rfl⟩⟩ :
          Σ v, (fib r X v).obj K') = ⟨rk r σ, ⟨((A.obj.obj X).map θ).toFun σ, rk_map r θ σ⟩⟩
      exact sigma_fib_eq r X _ _ _ rfl (rk_map r θ σ)

end Fibres

/-- The point. -/
abbrev ptSS : SSet.{u} := (Functor.const _).obj PUnit.{u + 1}

variable {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M) (L : SSet.{u} ⥤ SSet.{u})

/-- The family of pieces of `A_L(X)`. -/
def locFam (X : FinPt) (o : Option (NZ (M := M) X)) : SSet.{u} :=
  match o with
  | Option.none => ptSS
  | Option.some v => L.obj (fib r X v.1)

/-- **`A_L(X)` as an explicit coproduct**: the point and the localized nonzero-rank fibres. -/
def locSigmaIso (X : FinPt) : PtSSet.toSSet.obj ((loc r L).obj.obj X) ≅ SigmaSS (locFam r L X) :=
  NatIso.ofComponents (fun K => Equiv.toIso
    { toFun := fun e => match e with
        | Option.none => ⟨Option.none, PUnit.unit⟩
        | Option.some ⟨v, τ⟩ => ⟨Option.some v, τ⟩
      invFun := fun e => match e with
        | ⟨Option.none, _⟩ => Option.none
        | ⟨Option.some v, τ⟩ => Option.some ⟨v, τ⟩
      left_inv := fun e => by rcases e with _ | ⟨v, τ⟩ <;> rfl
      right_inv := fun e => by rcases e with ⟨_ | v, τ⟩ <;> rfl })
    fun {K K'} θ => by
      refine ConcreteCategory.hom_ext _ _ fun e => ?_
      rcases e with _ | ⟨v, τ⟩ <;> rfl

section Hom

variable {B : GammaSpace.{u}} {rA : A ⟶ gammaSpace M} {rB : B ⟶ gammaSpace M}

/-- The pieces of `locHom φ`. -/
def locHomFam (φ : A ⟶ B) (hφ : φ ≫ rB = rA) (X : FinPt) :
    (o : Option (NZ (M := M) X)) → (locFam rA L X o ⟶ locFam rB L X o) := fun o =>
  match o with
  | Option.none => 𝟙 ptSS
  | Option.some v => L.map (fibHom φ hφ X v.1)

/-- **`locHom φ` is a coproduct of fibrewise maps.** -/
theorem locHom_sigma (φ : A ⟶ B) (hφ : φ ≫ rB = rA) (X : FinPt) :
    PtSSet.toSSet.map ((locHom L φ hφ).hom.app X) ≫ (locSigmaIso rB L X).hom =
      (locSigmaIso rA L X).hom ≫ sigmaMapSS (locHomFam L φ hφ X) := by
  ext K e
  rcases e with _ | ⟨v, τ⟩ <;> rfl

/-- **`locHom φ` is a levelwise weak equivalence** when `L` preserves weak equivalences and `φ` is a weak equivalence
on every nonzero-rank fibre. -/
theorem locHom_weak (hL : ∀ {F G : SSet.{u}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))
    (φ : A ⟶ B) (hφ : φ ≫ rB = rA)
    (hf : ∀ X (v : Vec M X), v ≠ zv X → SSetW.IsWeakEquivalence (fibHom φ hφ X v)) (X : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((locHom L φ hφ).hom.app X)) := by
  refine weak_of_conj (locSigmaIso rA L X) (locSigmaIso rB L X) (locHom_sigma L φ hφ X)
    (weak_sigmaMapSS _ fun o => ?_)
  rcases o with _ | v
  · exact SSetW.isWeakEquivalence_of_isIso (𝟙 ptSS)
  · exact hL _ (hf X v.1 v.2)

end Hom

end StableAdams.AlgebraicPermutativeCategories.RankLocal
