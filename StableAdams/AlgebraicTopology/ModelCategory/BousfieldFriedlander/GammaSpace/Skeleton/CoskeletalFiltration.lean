module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.SkeletalFiltration
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.QuotientFormula
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.QuotientMatching
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative coskeletal filtration (fibration half)

Record `bf-gamma-skeletal-coskeletal-relative-filtrations`, dual assertions: if every
`μ_j(f)`, `1 ≤ j ≤ m`, is an underlying Kan fibration then every
`csk_m A(n₊) → csk_m B(n₊)` is a fibration, trivial if all those relative arrows are trivial
fibrations. For every rank `n`. (`μ_0(f)` is automatically an isomorphism for reduced
diagrams.)

The proof is the record's: the quotient formula presents `csk_m A(n₊)` as a limit over
equivalence relations on `n₊` with at most `m+1` classes; adjoining the relations one at a time
(finest first) the relative map is built from base changes of the local relative matching maps,
which are the `μ_{|n₊/ρ|-1}(f)` (`relMatchP_mem_iff`); fibrations and trivial fibrations are
`rlp` classes.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open SSet SSet.modelCategoryQuillen PointedSimplicialSetModel.PointedModel

attribute [local instance] KanQuillen.modelCategory

lemma fibP_eq_rlp : fibP.{u} = tcofP.{u}.rlp := by
  have := wfs_of (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
  exact (rlp_eq_of_wfs _ _).symm

/-- Underlying trivial fibrations. -/
abbrev tfibP : MorphismProperty PtSSet.{u} :=
  (trivialFibrations SSet.{u}).inverseImage PtSSet.toSSet

lemma tfibP_iff {X Y : PtSSet.{u}} (g : X ⟶ Y) : tfibP g ↔ fibP g ∧ weP g := Iff.rfl

lemma tfibP_eq_rlp : tfibP.{u} = cofP.{u}.rlp := by
  have := wfs_of (cofibrations SSet.{u}) (trivialFibrations SSet.{u})
  exact (rlp_eq_of_wfs _ _).symm

lemma hom_ext_to_subsingleton {X W : PtSSet.{u}} (hX : ∀ K, Subsingleton (X.obj K))
    (φ ψ : W ⟶ X) : φ = ψ := by
  ext K x
  exact Subsingleton.elim _ _

lemma pullback_subsingleton {X Y Z : PtSSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : ∀ K, Subsingleton (X.obj K)) (hY : ∀ K, Subsingleton (Y.obj K))
    (K : SimplexCategoryᵒᵖ) : Subsingleton ((pullback f g).obj K) := by
  have hc : IsLimit (PullbackCone.mk (f := f) (g := g) (fromPtPt X) (fromPtPt Y)
      (hom_ext_of_subsingleton subsingleton_ptPt _ _)) :=
    PullbackCone.IsLimit.mk _ (fun s => toPtPt s.pt)
      (fun s => hom_ext_to_subsingleton hX _ _) (fun s => hom_ext_to_subsingleton hY _ _)
      (fun s m _ _ => hom_ext_to_subsingleton subsingleton_ptPt _ _)
  have : Subsingleton ((PointedSimplicialSetModel.PointedModel.ptPt.{u}).obj K) := subsingleton_ptPt.{u} K
  exact @subsingleton_of_iso _ PointedSimplicialSetModel.PointedModel.ptPt.{u}
    ((limit.isLimit _).conePointUniqueUpToIso hc) K this

/-- For reduced diagrams, `μ_0(f)` is an isomorphism (of points). -/
lemma isIso_relMatch_zero {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) : IsIso (relMatch 0 f) :=
  isIso_of_subsingleton hA (pullback_subsingleton _ _ hB (matchObj_zero_subsingleton A)) _

instance finite_setoid (n : ℕ) : Finite (Setoid (Fin (n + 1))) :=
  Finite.of_injective (fun s : Setoid (Fin (n + 1)) => s.r) (fun a b h => by
    ext x y
    exact iff_of_eq (congrFun (congrFun h x) y))

noncomputable instance (n b : ℕ) : Fintype (QuotIdx n b) := Fintype.ofFinite _

/-- Generic form: for an `rlp` class, if every `μ_j(f)` with `1 ≤ j < b` lies in it, then
`(csk_{<b} f)(n₊)` does. -/
theorem csk_mem_of_relMatch {R : MorphismProperty PtSSet.{u}} {A B : FinPt ⥤ PtSSet.{u}}
    (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B) (b : ℕ)
    (h : ∀ j, 1 ≤ j → j < b → R.rlp (relMatch j f)) (n : ℕ) :
    R.rlp (((cskLT b).map ((resLT b).map f)).app (FinPt.of n)) := by
  classical
  rw [R.rlp.arrow_mk_iso_iff (univArrowIsoQ n b f)]
  have key := limF_mem R.rlp (fun g _ => rlp_of_isIso _ g) (QAmap n b f)
    (Finset.univ : Finset (QuotIdx n b)) (fun _ _ _ _ => Finset.mem_univ _) (fun t _ => by
      rw [← relMatchP_mem_iff t R.rlp f]
      rcases Nat.eq_zero_or_pos t.rank with h0 | hpos
      · have := isIso_relMatch_zero hA hB f
        rw [h0]
        exact rlp_of_isIso _ _
      · exact h t.rank hpos t.rank_lt)
  rw [Finset.coe_univ] at key
  exact key

/-- **Relative coskeletal filtration, fibrations.** If every `μ_j(f)`, `1 ≤ j ≤ m`, is an
underlying Kan fibration, then every `csk_m A(n₊) → csk_m B(n₊)` is a fibration. -/
theorem csk_fibP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B)
    (m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → fibP (relMatch j f)) (n : ℕ) :
    fibP (((csk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) := by
  rw [fibP_eq_rlp]
  refine csk_mem_of_relMatch hA hB f (m + 1) (fun j h1 h2 => ?_) n
  rw [← fibP_eq_rlp]
  exact h j h1 (by omega)

/-- **Relative coskeletal filtration, trivial fibrations.** -/
theorem csk_tfibP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B)
    (m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → fibP (relMatch j f) ∧ weP (relMatch j f)) (n : ℕ) :
    fibP (((csk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) ∧
      weP (((csk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) := by
  rw [← tfibP_iff, tfibP_eq_rlp]
  refine csk_mem_of_relMatch hA hB f (m + 1) (fun j h1 h2 => ?_) n
  rw [← tfibP_eq_rlp, tfibP_iff]
  exact h j h1 (by omega)

end StableAdams.SectionedFibrationClassification.BFGamma
