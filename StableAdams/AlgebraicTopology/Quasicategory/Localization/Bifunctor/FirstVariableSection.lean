module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.WeakEquivalenceClass

@[expose] public section

/-!
# Transport of `J`-homotopies and evaluation of vertices of function complexes

* `jCast`: transport of a `J`-homotopy along equalities of its two ends;
* `evalAt_eq_lift`: the evaluation at a vertex `k` of `K` of a vertex `v : K ⊗ Δ[0] ⟶ E` of
  `Fun(K, E)` is the value at `k` of the corresponding map `K ⟶ E`;
* `lift_toV`: the map `K ⟶ E` corresponding to the vertex `fst ≫ g` of `Fun(K, E)` is `g`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

/-- Transport of a `J`-homotopy along equalities of its ends. -/
def jCast {K X : SSet.{u}} {a b a' b' : K ⟶ X} (H : JHomotopy a b) (ha : a = a') (hb : b = b') :
    JHomotopy a' b' :=
  ⟨H.H, H.h₀.trans ha, H.h₁.trans hb⟩

/-- Evaluation of a vertex of `Fun(K, E)` at a vertex of `K`. -/
lemma evalAt_eq_lift {K E : SSet.{u}} (k : K _⦋0⦌) (v : K ⊗ Δ[0] ⟶ E) :
    (evalAt k).app (op ⦋0⦌) v = (lift (𝟙 K) (RelNerve.toPt K) ≫ v).app _ k := by
  change SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _) ≫ v) = _
  rw [show lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm k) (𝟙 _) =
      SSet.yonedaEquiv.symm k ≫ lift (𝟙 K) (RelNerve.toPt K) from
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp; exact SSet.stdSimplex.ext₀),
    Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

lemma lift_toV {K E : SSet.{u}} (g : K ⟶ E) :
    lift (𝟙 K) (RelNerve.toPt K) ≫ (fst K Δ[0] ≫ g) = g := by
  simp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab
  StableAdams.SymmetricMonoidalLocalization.StableMonoid

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
