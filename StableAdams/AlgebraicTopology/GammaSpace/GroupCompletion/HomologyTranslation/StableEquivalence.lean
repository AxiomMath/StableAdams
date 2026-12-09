module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.Recognition
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.Grouplike
import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.IntegerSequentialLocalization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Segal's group-completion step, reduced to homological stabilization

Kitchloo, proof of Theorem 5.12: "On stabilization the above map
(\cite{Se}, Section 4), we see that it is an equivalence on topological group completion and hence induces an
equivalence of the underlying spectra." The McDuff–Segal criterion
`StableAdams.McDuffSegalGroupCompletion.nabla_stable_of_integral_seqData` formalizes exactly that step for a map of special
Γ-spaces into a grouplike one. Its homology hypothesis `SeqData` has four clauses; two of them hold for every such
map and are discharged here:

* commutation of the fold actions with `φ` (`actH_natural`);
* bijectivity of the target fold action (`actH_bijective`, from grouplikeness of the target).

What remains is the genuine stabilization content, stated as `translationSurjective` and `translationInjective`:
every integral homology class of `B(𝟏)` is, after translation by `φ(v)`, the image of a class of `A(𝟏)`, and two
classes of `A(𝟏)` with the same image agree after translation by `v`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.McDuffSegalGroupCompletion

namespace StableAdams.McDuffSegalGroupCompletion

variable {A B : GammaSpace.{1}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
  (v : (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) _⦋0⦌)

/-- The image of the translating vertex in `B(𝟏)`. -/
abbrev imageVertex : (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) _⦋0⦌ :=
  (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))).app _ v

/-- **Stabilization, surjective half.** In every degree, every class of `H_q(B(𝟏))` becomes, after enough
translations by `φ(v)`, the image of a class of `H_q(A(𝟏))`. -/
def translationSurjective : Prop :=
  ∀ q (y : ↥(SSet.homology (PtSSet.toSSet.obj (B.obj.obj (FinPt.of 1))) liftedIntegerCoefficient q)),
    ∃ (k : ℕ) (x : ↥(SSet.homology (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) liftedIntegerCoefficient q)),
      ((actH (ULift.{1} ℤ) B hB (imageVertex φ v) q).hom ^ k) y =
        (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom x

/-- **Stabilization, injective half.** In every degree, two classes of `H_q(A(𝟏))` with the same image in
`H_q(B(𝟏))` agree after enough translations by `v`. -/
def translationInjective : Prop :=
  ∀ q (x x' : ↥(SSet.homology (PtSSet.toSSet.obj (A.obj.obj (FinPt.of 1))) liftedIntegerCoefficient q)),
    (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom x =
      (SSet.homologyMap (PtSSet.toSSet.map (φ.hom.app (FinPt.of 1))) liftedIntegerCoefficient q).hom x' →
    ∃ k : ℕ, ((actH (ULift.{1} ℤ) A hA v q).hom ^ k) x = ((actH (ULift.{1} ℤ) A hA v q).hom ^ k) x'

/-- **Group-completion recognition from the two stabilization halves.** For special `A`, grouplike special `B`
and `φ : A ⟶ B` that is the group completion on components, `∇(φ)` is a stable weak equivalence as soon as the
fold action of one vertex `v` stabilizes homology in the sense of `translationSurjective` and
`translationInjective`. -/
theorem nabla_stable_of_translation
    (hg : SegalSpectrification.CoherentGamma.IsGrouplike (GrouplikeOmegaSpectrum.spB B hB))
    (hπ : Pi0GroupCompletion hA hB φ)
    (hsurj : translationSurjective hB φ v) (hinj : translationInjective hA φ v) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) := by
  refine nabla_stable_of_integral_seqData hA hB hg φ hπ v fun q => ?_
  refine (seqData_integral_iff hA hB φ v q).1 ⟨?_, ?_, hsurj q, hinj q⟩
  · have h := congrArg ModuleCat.Hom.hom (actH_natural (ULift.{1} ℤ) hA hB φ v q)
    simpa only [ModuleCat.hom_comp] using h
  · exact actH_bijective (ULift.{1} ℤ) B hB (imageVertex φ v) q hg

end StableAdams.McDuffSegalGroupCompletion
