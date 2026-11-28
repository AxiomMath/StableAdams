module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fat wedges `S × Y ∪ X × T` and weak equivalences

Generic, for simplicial sets in `SSet.{u}` and Mathlib's `Subcomplex.unionProd`
(`S.unionProd T = X × T ∪ S × Y ⊆ X × Y`):

* `unionProd_le`: `f ⊗ g` carries `S.unionProd T` into `S'.unionProd T'`;
* **`unionProd_weak`**: if `f`, `g` and their restrictions `S ⟶ S'`, `T ⟶ T'` are weak, the
  restriction of `f ⊗ g` to the fat wedges is weak (gluing lemma along the Mathlib pushout
  `unionProd.isPushout`, products of weak maps
  `StableAdams.SectionedFibrationClassification.ProdWeak.weq_tensorHom`).
-/

open CategoryTheory Limits Simplicial MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization

open StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.SectionedFibrationClassification.ProdWeak

section Wedge

variable {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y') {S : X.Subcomplex}
  {T : Y.Subcomplex} {S' : X'.Subcomplex} {T' : Y'.Subcomplex}

lemma unionProd_le (hS : S ≤ S'.preimage f) (hT : T ≤ T'.preimage g) :
    S.unionProd T ≤ (S'.unionProd T').preimage (f ⊗ₘ g) := by
  rw [SSet.Subcomplex.preimage_unionProd]
  intro n x hx
  rcases hx with hx | hx
  · exact Or.inl ⟨trivial, hT n hx.2⟩
  · exact Or.inr ⟨hS n hx.1, trivial⟩

instance mono_whiskerRight_ι (S : X.Subcomplex) (Z : SSet.{u}) : Mono (S.ι ▷ Z) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext (Subtype.ext h1) h2

instance mono_whiskerLeft_ι (Z : SSet.{u}) (T : Y.Subcomplex) : Mono (Z ◁ T.ι) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  exact Prod.ext h1 (Subtype.ext h2)

/-- **Fat wedges of weak maps are weak.** -/
theorem unionProd_weak (hS : S ≤ S'.preimage f) (hT : T ≤ T'.preimage g)
    (wf : SSetW.IsWeakEquivalence f) (wg : SSetW.IsWeakEquivalence g)
    (wS : SSetW.IsWeakEquivalence (res f S S' hS)) (wT : SSetW.IsWeakEquivalence (res g T T' hT)) :
    SSetW.IsWeakEquivalence (res (f ⊗ₘ g) (S.unionProd T) (S'.unionProd T')
      (unionProd_le f g hS hT)) :=
  SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout (SSet.Subcomplex.unionProd.isPushout S T)
    (SSet.Subcomplex.unionProd.isPushout S' T') (res f S S' hS ⊗ₘ res g T T' hT)
    (f ⊗ₘ res g T T' hT) (res f S S' hS ⊗ₘ g) _ rfl rfl rfl rfl
    (weq_tensorHom _ _ wS wT) (weq_tensorHom _ _ wf wT) (weq_tensorHom _ _ wS wg)

end Wedge

end StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization
