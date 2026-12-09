module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.SubsetLatching
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative skeletal filtration (cofibration half)

Record `bf-gamma-skeletal-coskeletal-relative-filtrations`, first two assertions: if every
`λ_j(f)`, `1 ≤ j ≤ m`, is a pointed `Σ_j`-cofibration then every
`sk_m A(n₊) → sk_m B(n₊)` is an underlying pointed cofibration; if moreover all those relative
arrows are weak, these maps are trivial cofibrations. For every rank `n`.

The proof is the record's: the subset formula presents `sk_m A(n₊)` as a colimit over pointed
subsets `S ⊆ n₊` with `|S| ≤ m+1`; adjoining the subsets one at a time (never using a wedge of
cells) the relative map is built from cobase changes of the local relative latching maps, which
are the `λ_{|S|-1}(f)` (`relLatchP_mem_iff`); cofibrations and trivial cofibrations of pointed
simplicial sets are `llp` classes, hence stable under cobase change and composition. No claim
that latching colimits preserve weak maps is used.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open SSet SSet.modelCategoryQuillen PointedSimplicialSetModel.PointedModel

attribute [local instance] KanQuillen.modelCategory

/-! ### Cofibrations and trivial cofibrations as `llp` classes -/

lemma cofP_eq_llp : cofP.{u} = ((trivialFibrations SSet.{u}).inverseImage PtSSet.toSSet).llp := by
  have := wfs_of (cofibrations SSet.{u}) (trivialFibrations SSet.{u})
  exact (llp_eq_of_wfs _ _).symm

/-- Underlying trivial cofibrations. -/
abbrev tcofP : MorphismProperty PtSSet.{u} :=
  (trivialCofibrations SSet.{u}).inverseImage PtSSet.toSSet

lemma tcofP_iff {X Y : PtSSet.{u}} (g : X ⟶ Y) : tcofP g ↔ cofP g ∧ weP g := Iff.rfl

lemma tcofP_eq_llp : tcofP.{u} = fibP.{u}.llp := by
  have := wfs_of (trivialCofibrations SSet.{u}) (fibrations SSet.{u})
  exact (llp_eq_of_wfs _ _).symm

lemma cofP_of_mono {X Y : PtSSet.{u}} (g : X ⟶ Y) [Mono g] : cofP g := by
  rw [cofP_iff, NatTrans.mono_iff_mono_app]
  intro K
  rw [CategoryTheory.mono_iff_injective]
  exact (PtSSet.mono_iff_injective g).mp inferInstance K

/-! ### Rank zero -/

lemma hom_ext_of_subsingleton {X W : PtSSet.{u}} (hX : ∀ K, Subsingleton (X.obj K))
    (φ ψ : X ⟶ W) : φ = ψ := by
  ext K x
  have : x = (X.obj K).point := Subsingleton.elim _ _
  subst this
  exact ((φ.app K).map_point).trans ((ψ.app K).map_point).symm

/-- The map to the point. -/
def toPtPt (X : PtSSet.{u}) : X ⟶ PointedSimplicialSetModel.PointedModel.ptPt.{u} :=
  isTerminalPtPt.from X

lemma isIso_of_subsingleton {X Y : PtSSet.{u}} (hX : ∀ K, Subsingleton (X.obj K))
    (hY : ∀ K, Subsingleton (Y.obj K)) (g : X ⟶ Y) : IsIso g :=
  ⟨⟨toPtPt Y ≫ fromPtPt X, hom_ext_of_subsingleton hX _ _, hom_ext_of_subsingleton hY _ _⟩⟩

lemma pushout_subsingleton {X Y Z : PtSSet.{u}} (f : Z ⟶ X) (g : Z ⟶ Y)
    (hX : ∀ K, Subsingleton (X.obj K)) (hY : ∀ K, Subsingleton (Y.obj K))
    (hZ : ∀ K, Subsingleton (Z.obj K)) (K : SimplexCategoryᵒᵖ) :
    Subsingleton ((pushout f g).obj K) := by
  have hc : IsColimit (PushoutCocone.mk (f := f) (g := g) (toPtPt X) (toPtPt Y)
      (hom_ext_of_subsingleton hZ _ _)) :=
    PushoutCocone.IsColimit.mk _ (fun s => fromPtPt s.pt)
      (fun s => hom_ext_of_subsingleton hX _ _) (fun s => hom_ext_of_subsingleton hY _ _)
      (fun s m _ _ => hom_ext_of_subsingleton subsingleton_ptPt _ _)
  have : Subsingleton ((PointedSimplicialSetModel.PointedModel.ptPt.{u}).obj K) := subsingleton_ptPt.{u} K
  exact @subsingleton_of_iso _ PointedSimplicialSetModel.PointedModel.ptPt.{u}
    ((colimit.isColimit _).coconePointUniqueUpToIso hc) K this

/-- For reduced diagrams, `λ_0(f)` is an isomorphism (of points). -/
lemma isIso_relLatch_zero {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) : IsIso (relLatch 0 f) :=
  isIso_of_subsingleton (pushout_subsingleton _ _ hA (latchObj_zero_subsingleton B)
    (latchObj_zero_subsingleton A)) hB _

/-! ### The filtration theorem -/

/-- Generic form: for an `llp` class `T`, if every `λ_j(f)` with `1 ≤ j < b` lies in `T`, then
`(sk_{<b} f)(n₊) ∈ T`. -/
theorem sk_mem_of_relLatch {R : MorphismProperty PtSSet.{u}} {A B : FinPt ⥤ PtSSet.{u}}
    (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B) (b : ℕ)
    (h : ∀ j, 1 ≤ j → j < b → R.llp (relLatch j f)) (n : ℕ) :
    R.llp (((skLT b).map ((resLT b).map f)).app (FinPt.of n)) := by
  classical
  rw [← R.llp.arrow_mk_iso_iff (univArrowIso n b f)]
  have key := colF_mem R.llp (fun g _ => llp_of_isIso _ g) (DAmap n b f)
    (Finset.univ : Finset (SubIdx n b)) (fun _ _ _ _ => Finset.mem_univ _) (fun t _ => by
      rw [relLatchP_mem_iff t R.llp f]
      rcases Nat.eq_zero_or_pos t.rank with h0 | hpos
      · have := isIso_relLatch_zero hA hB f
        rw [h0]
        exact llp_of_isIso _ _
      · exact h t.rank hpos t.rank_lt)
  rw [Finset.coe_univ] at key
  exact key

/-- **Relative skeletal filtration, cofibrations.** If `λ_j(f)` is a pointed
`Σ_j`-cofibration for all `1 ≤ j ≤ m`, then every `sk_m A(n₊) → sk_m B(n₊)` is an underlying
pointed cofibration. -/
theorem sk_cofP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B)
    (m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → IsPtGCof (actOf B j) (relLatch j f)) (n : ℕ) :
    cofP (((sk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) := by
  rw [cofP_eq_llp]
  refine sk_mem_of_relLatch hA hB f (m + 1) (fun j h1 h2 => ?_) n
  rw [← cofP_eq_llp]
  have := (h j h1 (by omega)).1
  exact cofP_of_mono _

/-- **Relative skeletal filtration, trivial cofibrations.** If moreover all those relative
arrows are weak, the maps `sk_m A(n₊) → sk_m B(n₊)` are trivial cofibrations. -/
theorem sk_tcofP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B) (f : A ⟶ B)
    (m : ℕ) (h : ∀ j, 1 ≤ j → j ≤ m → IsPtGCof (actOf B j) (relLatch j f) ∧ weP (relLatch j f))
    (n : ℕ) :
    cofP (((sk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) ∧
      weP (((sk.{u} m).map ((resLT (m + 1)).map f)).app (FinPt.of n)) := by
  rw [← tcofP_iff, tcofP_eq_llp]
  refine sk_mem_of_relLatch hA hB f (m + 1) (fun j h1 h2 => ?_) n
  rw [← tcofP_eq_llp, tcofP_iff]
  obtain ⟨⟨hm, -⟩, hw⟩ := h j h1 (by omega)
  exact ⟨cofP_of_mono _, hw⟩

end StableAdams.SectionedFibrationClassification.BFGamma
