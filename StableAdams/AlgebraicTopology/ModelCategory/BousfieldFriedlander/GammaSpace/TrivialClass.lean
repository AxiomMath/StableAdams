module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.CoskeletalFiltration
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identification of the trivial relative classes

Record `bf-gamma-trivial-relative-class-identification`:

* `f ∈ Cof_BF ∩ W ↔ ∀ n ≥ 1, λ_n(f)` is a trivial pointed `Σₙ`-cofibration
  (`IsPtGCof` and underlying weak);
* `f ∈ Fib_BF ∩ W ↔ ∀ n ≥ 1, μ_n(f)` is an underlying trivial Kan fibration;
* BF cofibrations are objectwise underlying monos, BF fibrations objectwise Kan fibrations.

The proof is the record's: the skeletal (coskeletal) filtration at `m = n` evaluated at `n₊`
together with the identity-value comparison gives the forward/backward implications; for the
converse, induction on the rank using the filtration at `m = n - 1` (the latching resp.
matching map is a trivial (co)fibration), cobase (base) change and two-out-of-three. It never
assumes that latching colimits or matching limits preserve weak maps.
-/

open CategoryTheory Limits HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

open SSet SSet.modelCategoryQuillen PointedSimplicialSetModel.PointedModel

attribute [local instance] KanQuillen.modelCategory

/-! ### Identity-value comparison of `sk_n f` and `csk_n f` at `n₊` -/

/-- `(sk_n f)(n₊)` is isomorphic, as an arrow, to `f(n₊)`. -/
noncomputable def skArrowIso {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (n : ℕ) :
    Arrow.mk (f.app (FinPt.of n)) ≅
      Arrow.mk (((sk.{u} n).map ((resLT (n + 1)).map f)).app (FinPt.of n)) :=
  Arrow.isoMk (asIso (((skAdj.{u} (n + 1)).unit.app ((resLT (n + 1)).obj A)).app
      (tobj (n + 1) n (Nat.lt_succ_self n))))
    (asIso (((skAdj.{u} (n + 1)).unit.app ((resLT (n + 1)).obj B)).app
      (tobj (n + 1) n (Nat.lt_succ_self n))))
    (congrArg (fun φ => NatTrans.app φ (tobj (n + 1) n (Nat.lt_succ_self n)))
      ((skAdj.{u} (n + 1)).unit.naturality ((resLT (n + 1)).map f))).symm

/-- `(csk_n f)(n₊)` is isomorphic, as an arrow, to `f(n₊)`. -/
noncomputable def cskArrowIso {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (n : ℕ) :
    Arrow.mk (((csk.{u} n).map ((resLT (n + 1)).map f)).app (FinPt.of n)) ≅
      Arrow.mk (f.app (FinPt.of n)) :=
  Arrow.isoMk (asIso (((cskAdj.{u} (n + 1)).counit.app ((resLT (n + 1)).obj A)).app
      (tobj (n + 1) n (Nat.lt_succ_self n))))
    (asIso (((cskAdj.{u} (n + 1)).counit.app ((resLT (n + 1)).obj B)).app
      (tobj (n + 1) n (Nat.lt_succ_self n))))
    (congrArg (fun φ => NatTrans.app φ (tobj (n + 1) n (Nat.lt_succ_self n)))
      ((cskAdj.{u} (n + 1)).counit.naturality ((resLT (n + 1)).map f))).symm

lemma weP_respectsIso : (weP.{u}).RespectsIso := by
  have := weP_twoOutOfThree.{u}
  refine MorphismProperty.respectsIso_of_isStableUnderComposition (fun X Y g (hg : IsIso g) => ?_)
  change weakEquivalences _ _
  exact (weakEquivalences SSet).of_isIso _

lemma weP_of_arrowIso {X Y X' Y' : PtSSet.{u}} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : Arrow.mk g ≅ Arrow.mk g') (h : weP g) : weP g' := by
  have := weP_respectsIso.{u}
  exact (weP.arrow_mk_iso_iff e).1 h

lemma weP_of_arrowIso' {X Y X' Y' : PtSSet.{u}} {g : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : Arrow.mk g ≅ Arrow.mk g') (h : weP g') : weP g :=
  weP_of_arrowIso e.symm h

/-! ### Cofibration side -/

/-- If `λ_j(f)` is a trivial pointed `Σ_j`-cofibration for `1 ≤ j < n`, then `L_n f` is an
underlying trivial cofibration. -/
lemma latchFunctor_tcofP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) (m : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ m → IsPtGCof (actOf B j) (relLatch j f) ∧ weP (relLatch j f)) :
    tcofP (latchFunctor (m + 1) A f).hom := by
  rw [tcofP_iff]
  exact sk_tcofP hA hB f m h (m + 1)

/-- The cobase change `A(n₊) → A(n₊) ⨿_{L_n A} L_n B` of a trivial cofibration `L_n f`. -/
lemma pushout_inl_tcofP {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (n : ℕ)
    (h : tcofP (latchFunctor n A f).hom) :
    tcofP (pushout.inl (latchMap n A).hom (latchFunctor n A f).hom) := by
  rw [tcofP_eq_llp] at h ⊢
  exact (fibP.{u}.llp).of_isPushout (IsPushout.of_hasPushout _ _) h

/-- **Cof ∩ W, forward.** -/
theorem relLatch_weak_of_cof_weak {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A)
    (hB : IsReduced B) (f : A ⟶ B)
    (hc : ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B n) (relLatch n f))
    (hw : ∀ X : FinPt, weP (f.app X)) :
    ∀ n : ℕ, 1 ≤ n → weP (relLatch n f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hL : tcofP (latchFunctor (m + 1) A f).hom :=
      latchFunctor_tcofP hA hB f m (fun j h1 h2 => ⟨hc j h1, ih j (by omega) h1⟩)
    have hinl := pushout_inl_tcofP f (m + 1) hL
    rw [tcofP_iff] at hinl
    have hfac : pushout.inl (latchMap (m + 1) A).hom (latchFunctor (m + 1) A f).hom ≫
        relLatch (m + 1) f = f.app (FinPt.of (m + 1)) := inl_relLatch _ _
    exact weP_twoOutOfThree.of_precomp _ _ hinl.2 (hfac ▸ hw _)

/-- **Cof ∩ W, backward (weakness).** -/
theorem weak_of_relLatch_trivial {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A)
    (hB : IsReduced B) (f : A ⟶ B)
    (h : ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B n) (relLatch n f) ∧ weP (relLatch n f)) :
    ∀ X : FinPt, weP (f.app X) := by
  intro X
  have := (sk_tcofP hA hB f X.n (fun j h1 _ => h j h1) X.n).2
  exact weP_of_arrowIso' (skArrowIso f X.n) this

/-- BF cofibrations are objectwise underlying cofibrations (monos). -/
theorem cofP_app_of_cof {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) (hc : ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B n) (relLatch n f)) (X : FinPt) :
    cofP (f.app X) := by
  have := sk_cofP hA hB f X.n (fun j h1 _ => hc j h1) X.n
  rw [cofP_eq_llp] at this ⊢
  have hr : ((trivialFibrations SSet.{u}).inverseImage PtSSet.toSSet).llp.RespectsIso :=
    llp_respectsIso _
  exact (((trivialFibrations SSet.{u}).inverseImage PtSSet.toSSet).llp.arrow_mk_iso_iff
    (skArrowIso f X.n)).2 this

/-! ### Fibration side -/

lemma matchFunctor_tfibP {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) (m : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ m → fibP (relMatch j f) ∧ weP (relMatch j f)) :
    tfibP (matchFunctor (m + 1) A f).hom := by
  rw [tfibP_iff]
  exact csk_tfibP hA hB f m h (m + 1)

lemma pullback_fst_tfibP {A B : FinPt ⥤ PtSSet.{u}} (f : A ⟶ B) (n : ℕ)
    (h : tfibP (matchFunctor n A f).hom) :
    tfibP (pullback.fst (matchMap n B).hom (matchFunctor n A f).hom) := by
  rw [tfibP_eq_rlp] at h ⊢
  exact (cofP.{u}.rlp).of_isPullback (IsPullback.of_hasPullback _ _).flip h

/-- **Fib ∩ W, forward.** -/
theorem relMatch_weak_of_fib_weak {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A)
    (hB : IsReduced B) (f : A ⟶ B) (hc : ∀ n : ℕ, fibP (relMatch n f))
    (hw : ∀ X : FinPt, weP (f.app X)) :
    ∀ n : ℕ, 1 ≤ n → weP (relMatch n f) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hM : tfibP (matchFunctor (m + 1) A f).hom :=
      matchFunctor_tfibP hA hB f m (fun j h1 h2 => ⟨hc j, ih j (by omega) h1⟩)
    have hfst := pullback_fst_tfibP f (m + 1) hM
    rw [tfibP_iff] at hfst
    have hfac : relMatch (m + 1) f ≫ pullback.fst (matchMap (m + 1) B).hom
        (matchFunctor (m + 1) A f).hom = f.app (FinPt.of (m + 1)) := relMatch_fst _ _
    exact weP_twoOutOfThree.of_postcomp _ _ hfst.2 (hfac ▸ hw _)

theorem weak_of_relMatch_trivial {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A)
    (hB : IsReduced B) (f : A ⟶ B)
    (h : ∀ n : ℕ, 1 ≤ n → fibP (relMatch n f) ∧ weP (relMatch n f)) :
    ∀ X : FinPt, weP (f.app X) := by
  intro X
  have := (csk_tfibP hA hB f X.n (fun j h1 _ => h j h1) X.n).2
  exact weP_of_arrowIso (cskArrowIso f X.n) this

theorem fibP_app_of_fib {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) (hc : ∀ n : ℕ, fibP (relMatch n f)) (X : FinPt) :
    fibP (f.app X) := by
  have := csk_fibP hA hB f X.n (fun j _ _ => hc j) X.n
  rw [fibP_eq_rlp] at this ⊢
  have hr : tcofP.{u}.rlp.RespectsIso := rlp_respectsIso _
  exact (tcofP.{u}.rlp.arrow_mk_iso_iff (cskArrowIso f X.n)).1 this

lemma fibP_relMatch_zero {A B : FinPt ⥤ PtSSet.{u}} (hA : IsReduced A) (hB : IsReduced B)
    (f : A ⟶ B) : fibP (relMatch 0 f) := by
  have := isIso_relMatch_zero hA hB f
  rw [fibP_eq_rlp]
  exact MorphismProperty.rlp_of_isIso _ _

/-! ### The record -/

/-- **bf-gamma-trivial-relative-class-identification**. -/
theorem trivClass_cof {A B : GammaSpace.{u}} (f : A ⟶ B) :
    (BFCof f ∧ BFWeak f) ↔
      ∀ n : ℕ, 1 ≤ n → IsPtGCof (actOf B.obj n) (relLatch n f.hom) ∧ weP (relLatch n f.hom) :=
  ⟨fun ⟨hc, hw⟩ n hn => ⟨hc n hn, relLatch_weak_of_cof_weak A.property B.property f.hom hc hw n hn⟩,
    fun h => ⟨fun n hn => (h n hn).1, weak_of_relLatch_trivial A.property B.property f.hom h⟩⟩

theorem trivClass_fib {A B : GammaSpace.{u}} (f : A ⟶ B) :
    (BFFib f ∧ BFWeak f) ↔ ∀ n : ℕ, 1 ≤ n → fibP (relMatch n f.hom) ∧ weP (relMatch n f.hom) :=
  ⟨fun ⟨hc, hw⟩ n hn => ⟨hc n, relMatch_weak_of_fib_weak A.property B.property f.hom hc hw n hn⟩,
    fun h => ⟨fun n => by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact fibP_relMatch_zero A.property B.property f.hom
        · exact (h n hn).1,
      weak_of_relMatch_trivial A.property B.property f.hom h⟩⟩

end StableAdams.SectionedFibrationClassification.BFGamma
