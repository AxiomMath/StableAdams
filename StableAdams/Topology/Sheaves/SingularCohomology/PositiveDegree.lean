module

public import StableAdams.Topology.Sheaves.Cohomology.SectionComplex
public import StableAdams.Topology.Sheaves.SingularCohomology.SmallCochain
public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.MvPolynomial
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.SemialgebraicWindow.AcyclicNeighborhood
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sheaf cohomology of the singular 0-cocycle sheaf is singular cohomology, positive degrees

On a space all of whose opens are paracompact normal, if every point
has arbitrarily small open neighbourhoods with vanishing positive-degree singular cohomology, then for every open `U`
and `n : ℕ`,
`Ext^{n+1}(ℤ_U, zSheaf0) ≃+ ConstCoh.H k (Sing U) (n + 1)`. Assembly of the flasque singular coresolution, sections,
small cochains and `concHEquivConstCoh`.

* `secHEquivConcH`, `concHCongr`, `qCx_d_app`, `qSecHEquiv`: bookkeeping identifying the section cohomology of `Q^•` with `concH`;
* **`singExtConstCohSucc`**;
* `isEmbedding_coordMap`, **`metrizableSpace_affPt`**, `paraNormal_affPt`, `hloc_affPt` (`exists_acyclic_open_nbhd`):
  the hypotheses hold for the actual point space `AffPt A` of a finite-type `ℂ`-algebra;
* **`affPtExtConstCohSucc`**: the unconditional comparison on `AffPt A`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- `concH` depends on the differentials only through their equality. -/
def concHCongr {A : ℕ → Type u} [∀ m, AddCommGroup (A m)] {d d' : ∀ m, A m →+ A (m + 1)} (h : d = d')
    (n : ℕ) : Resolution.concH A d n ≃+ Resolution.concH A d' n := by
  subst h; exact AddEquiv.refl _

variable {X : TopCat.{u}}

/-- The cohomology of sections is the concrete cohomology of the section complex. -/
def secHEquivConcH (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) ℕ)
    (U : Opens X) : (n : ℕ) → secH R U n ≃+
      Resolution.concH (fun m => (R.X m).obj.obj (op U)) (fun m => ((R.d m (m + 1)).hom.app (op U)).hom) n
  | 0 => AddEquiv.refl _
  | _ + 1 => AddEquiv.refl _

variable (k : Type u) [Field k] (hX : OpensParaNormal X)

lemma qCx_d_app (U : Opens X) (m : ℕ) :
    ((qCx k hX).d m (m + 1)).hom.app (op U) = (qD k m).app (op U) := by
  rw [qCx_d]; rfl

/-- The section cohomology of `Q^•` as the concrete cohomology of `qD`. -/
def qSecHEquiv (U : Opens X) (n : ℕ) : secH (qCx k hX) U n ≃+
    Resolution.concH (fun m => (qPre (X := X) k m).obj (op U)) (fun m => ((qD k m).app (op U)).hom) n :=
  (secHEquivConcH (qCx k hX) U n).trans
    (concHCongr (A := fun m => (qPre (X := X) k m).obj (op U))
      (d := fun m => (((qCx k hX).d m (m + 1)).hom.app (op U)).hom)
      (funext fun m => congrArg AddCommGrpCat.Hom.hom (qCx_d_app k hX U m)) n)

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

include hloc in
/-- **Sheaf cohomology of the singular 0-cocycle sheaf is singular cohomology**, in positive degrees. -/
def singExtConstCohSucc (U : Opens X) (n : ℕ) :
    Ext.{u} (freeOpen U) (zSheaf0 k hX) (n + 1) ≃+ ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (n + 1) :=
  ((singExtSecEquiv U k hX hloc (n + 1)).trans (qSecHEquiv k hX U (n + 1))).trans
    ((qCohEquiv k U n).symm.trans (concHEquivConstCoh k (TopCat.toSSet.obj (TopCat.of U)) (n + 1)))

/-! ### The actual analytic point spaces -/

section affPt

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **The coordinate map of a presentation is a topological embedding.** -/
theorem isEmbedding_coordMap {n : ℕ} (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hq : Function.Surjective q) :
    Topology.IsEmbedding (coordMap q) := by
  classical
  have hc : Continuous (coordMap q) :=
    continuous_pi fun i => AffPt.continuous_apply (q (MvPolynomial.X i))
  let Φ : (Fin n → ℂ) → A → ℂ := fun z a => MvPolynomial.eval z (hq a).choose
  have hΦ : Continuous Φ := continuous_pi fun a => MvPolynomial.continuous_eval _
  have hcomp : Φ ∘ coordMap q = AffPt.eval := by
    funext x a
    change MvPolynomial.eval (coordMap q x) (hq a).choose = x a
    rw [← apply_q_eq_eval, (hq a).choose_spec]
  refine ⟨Topology.IsInducing.of_comp hc hΦ ?_, coordMap_injective q hq⟩
  rw [hcomp]
  exact isEmbedding_eval.isInducing

/-- **Point spaces of finite-type `ℂ`-algebras are metrizable.** -/
theorem metrizableSpace_affPt [Algebra.FiniteType ℂ A] : TopologicalSpace.MetrizableSpace (AffPt A) := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 (inferInstance : Algebra.FiniteType ℂ A)
  exact (isEmbedding_coordMap q hq).metrizableSpace

/-- Every open of the point space is paracompact and normal. -/
theorem paraNormal_affPt [Algebra.FiniteType ℂ A] : OpensParaNormal (TopCat.of (AffPt A)) := by
  have := metrizableSpace_affPt (A := A)
  exact paraNormal_of_metrizable (TopCat.of (AffPt A))

/-- **Arbitrarily small acyclic open neighbourhoods**, in the `Opens` form used by the sheaf comparison. -/
theorem hloc_affPt (k : Type) [Field k] [Algebra.FiniteType ℂ A] (n : ℕ) (x : TopCat.of (AffPt A))
    (O : Opens (TopCat.of (AffPt A))) (hx : x ∈ O) : ∃ N : Opens (TopCat.of (AffPt A)), x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0 := by
  obtain ⟨N, hN, hxN, hNO, hac⟩ := HigherKilling.exists_acyclic_open_nbhd k (A := A) x O O.isOpen hx
  exact ⟨⟨N, hN⟩, hxN, hNO, hac n⟩

/-- **Sheaf cohomology of the singular 0-cocycle sheaf on an actual point space is singular cohomology**, in positive
degrees, for every open `U`, with no further hypotheses. -/
def affPtExtConstCohSucc (k : Type) [Field k] [Algebra.FiniteType ℂ A] (U : Opens (TopCat.of (AffPt A))) (n : ℕ) :
    Ext.{0} (freeOpen U) (zSheaf0 k (paraNormal_affPt (A := A))) (n + 1) ≃+
      ConstCoh.H k (TopCat.toSSet.obj (TopCat.of U)) (n + 1) :=
  singExtConstCohSucc k paraNormal_affPt (fun n x O hx => hloc_affPt k n x O hx) U n

end affPt

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
