module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.PullbackResolution
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Localization.FirstAxioms
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The second `Q`-factorization and `Q`-fibrancy of homotopy-cartesian fibrations

In the setting `PuncturedCellRetraction.QLocalData`:

* Assume (A4), (A5) and the *pullback half* of (A6)
  (`A6Pullback`; the pushout half is not assumed). For `f : X ⟶ Y`, with the actual resolution
  `Q X --u--> Z --v--> Q Y`, `T = Y ×_{QY} Z`, `p, a` its projections and `c : X ⟶ T` the
  comparison, the maps `a` and `c` are `Q`-weak, and for the
  old (cofibration, trivial fibration) factorization `c = k ∘ i`, `i` is an old cofibration and
  `Q`-weak, `k` an old trivial fibration, `p` the pullback of the old fibration `v` between local
  objects, `p ∘ k` is `Q`-fibrant and `f = (p ∘ k) ∘ i`.
* Assume (A4), (A5). An old fibration whose unit
  square is old homotopy cartesian is a `Q`-fibration.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison

variable {C : Type u} [Category.{v} C] [ModelCategory C] [IsLeftProper C] [IsRightProper C]
  (D : QLocalData C)

/-- The pullback half of (A6): `W_Q` is preserved by pullback along `Fib_Q`. -/
def A6Pullback : Prop :=
  ∀ ⦃P X Y B : C⦄ ⦃fst : P ⟶ X⦄ ⦃snd : P ⟶ Y⦄ ⦃f : X ⟶ B⦄ ⦃g : Y ⟶ B⦄,
    IsPullback fst snd f g → D.WQ f → D.FibQ g → D.WQ snd

lemma A6Pullback_of_A6 (h6 : D.A6) : A6Pullback D := h6.1

/-- Old weak maps are `Q`-weak under (A4). -/
lemma wQ_of_weak (h4 : D.A4) {X Y : C} {f : X ⟶ Y} (hf : weakEquivalences C f) : D.WQ f := h4 f hf

/-- Old trivial fibrations are `Q`-fibrations (first-axioms theorem), under (A4). -/
lemma fibQ_of_trivialFibration (h4 : D.A4) {X Y : C} {f : X ⟶ Y} (hf : trivialFibrations C f) :
    D.FibQ f := by
  rw [← QLocalData.fibQ_inf_wQ_eq D h4] at hf
  exact hf.1

/-- **The second `Q`-factorization** (for the actual resolution `u, v` and any old
(cofibration, trivial fibration) factorization `c = k ∘ i` of its comparison). -/
theorem q_local_second_factorization_of (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D)
    {X Y Z : C} (f : X ⟶ Y) (u : D.Q.obj X ⟶ Z) (v : Z ⟶ D.Q.obj Y)
    (hu : trivialCofibrations C u) (hv : fibrations C v) (huv : u ≫ v = D.Q.map f)
    (c : X ⟶ pullback (D.η.app Y) v) (hc₁ : c ≫ pullback.fst _ _ = f)
    (hc₂ : c ≫ pullback.snd _ _ = D.η.app X ≫ u)
    {U : C} (i : X ⟶ U) (k : U ⟶ pullback (D.η.app Y) v) (hik : i ≫ k = c)
    (hi : cofibrations C i) (hk : trivialFibrations C k) :
    D.WQ (pullback.snd (D.η.app Y) v) ∧ D.WQ c ∧
    cofibrations C i ∧ D.WQ i ∧ trivialFibrations C k ∧
    fibrations C v ∧ D.IsLocal Z ∧ D.IsLocal (D.Q.obj Y) ∧
    IsPullback (pullback.fst (D.η.app Y) v) (pullback.snd (D.η.app Y) v) (D.η.app Y) v ∧
    D.FibQ (pullback.fst (D.η.app Y) v) ∧ D.FibQ (k ≫ pullback.fst (D.η.app Y) v) ∧
    i ≫ k ≫ pullback.fst (D.η.app Y) v = f := by
  obtain ⟨hZ, hQY, -, hvQ, -, hpQ, -⟩ := q_old_model_pullback_resolution D h4 h5 f u v hu hv huv
  have := QLocalData.wQ_hasTwoOutOfThree D
  -- `a` is `Q`-weak by the pullback half of (A6)
  have ha : D.WQ (pullback.snd (D.η.app Y) v) :=
    h6 (IsPullback.of_hasPullback _ _) (h5 Y).1 hvQ
  -- `c` is `Q`-weak by two-out-of-three
  have hca : D.WQ (c ≫ pullback.snd _ _) := by
    rw [hc₂]
    exact D.WQ.comp_mem _ _ (h5 X).1 (wQ_of_weak D h4 hu.2)
  have hcQ : D.WQ c := D.WQ.of_postcomp _ _ ha hca
  -- the factorization of `c`
  have hkQ : D.WQ k := wQ_of_weak D h4 hk.2
  have hiQ : D.WQ i := D.WQ.of_postcomp _ _ hkQ (by rw [hik]; exact hcQ)
  have hkF : D.FibQ k := fibQ_of_trivialFibration D h4 hk
  refine ⟨ha, hcQ, hi, hiQ, hk, hv, hZ, hQY, IsPullback.of_hasPullback _ _, hpQ,
    QLocalData.fibQ_comp D hkF hpQ, ?_⟩
  rw [reassoc_of% hik, hc₁]

/-- **The second `Q`-factorization** (existence, with the chosen factorizations of `D`): every
`f` factors as `f = (p ∘ k) ∘ i` with `i` an old cofibration and `Q`-weak, `k` an old trivial
fibration, `p` a pullback of an old fibration `v` between local objects, and `p ∘ k`
`Q`-fibrant; moreover `a` and `c` are `Q`-weak and `c = k ∘ i`. -/
theorem q_local_second_factorization (h4 : D.A4) (h5 : D.A5) (h6 : A6Pullback D)
    {X Y : C} (f : X ⟶ Y) :
    ∃ (Z : C) (u : D.Q.obj X ⟶ Z) (v : Z ⟶ D.Q.obj Y) (c : X ⟶ pullback (D.η.app Y) v)
      (U : C) (i : X ⟶ U) (k : U ⟶ pullback (D.η.app Y) v),
      trivialCofibrations C u ∧ fibrations C v ∧ u ≫ v = D.Q.map f ∧
      c ≫ pullback.fst _ _ = f ∧ c ≫ pullback.snd _ _ = D.η.app X ≫ u ∧ i ≫ k = c ∧
      D.WQ (pullback.snd (D.η.app Y) v) ∧ D.WQ c ∧
      cofibrations C i ∧ D.WQ i ∧ trivialFibrations C k ∧
      D.IsLocal Z ∧ D.IsLocal (D.Q.obj Y) ∧
      IsPullback (pullback.fst (D.η.app Y) v) (pullback.snd (D.η.app Y) v) (D.η.app Y) v ∧
      D.FibQ (pullback.fst (D.η.app Y) v) ∧ D.FibQ (k ≫ pullback.fst (D.η.app Y) v) ∧
      i ≫ k ≫ pullback.fst (D.η.app Y) v = f := by
  let fu := D.factTrivCof.factorizationData (D.Q.map f)
  have hw : f ≫ D.η.app Y = (D.η.app X ≫ fu.i) ≫ fu.p := by
    rw [Category.assoc, fu.fac, unit_square]
  let c : X ⟶ pullback (D.η.app Y) fu.p := pullback.lift f (D.η.app X ≫ fu.i) hw
  let fc := D.factCof.factorizationData c
  obtain ⟨h1, h2, h3, h4', h5', h6', h7, h8, h9, h10, h11, h12⟩ :=
    q_local_second_factorization_of D h4 h5 h6 f fu.i fu.p fu.hi fu.hp fu.fac c
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) fc.i fc.p fc.fac fc.hi fc.hp
  exact ⟨fu.Z, fu.i, fu.p, c, fc.Z, fc.i, fc.p, fu.hi, fu.hp, fu.fac, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _, fc.fac, h1, h2, h3, h4', h5', h7, h8, h9, h10, h11, h12⟩

/-- **`Q`-fibrancy of homotopy-cartesian fibrations.** Under (A4), (A5): an old fibration whose unit square
is old homotopy cartesian is a `Q`-fibration. -/
theorem q_cartesian_old_fibrations_lift (h4 : D.A4) (h5 : D.A5) {X Y : C} (f : X ⟶ Y)
    (hf : fibrations C f)
    (hcart : D.IsHomotopyCartesian (D.η.app Y) (D.Q.map f) f (D.η.app X) (unit_square D f)) :
    D.FibQ f := by
  let fu := D.factTrivCof.factorizationData (D.Q.map f)
  obtain ⟨-, -, -, -, -, hpQ, c, hc₁, -, -, hcw⟩ :=
    q_old_model_pullback_resolution D h4 h5 f fu.i fu.p fu.hi fu.hp fu.fac
  have hc : weakEquivalences C c := hcw hcart
  let fc := D.factCof.factorizationData c
  have hiw : weakEquivalences C fc.i :=
    (weakEquivalences C).of_postcomp _ _ fc.hp.2 (by rw [fc.fac]; exact hc)
  have hkF : D.FibQ fc.p := fibQ_of_trivialFibration D h4 fc.hp
  have hpk : D.FibQ (fc.p ≫ pullback.fst _ _) := QLocalData.fibQ_comp D hkF hpQ
  have hfac : fc.i ≫ fc.p ≫ pullback.fst _ _ = f := by rw [reassoc_of% fc.fac, hc₁]
  -- the lift `r : U ⟶ X` with `r i = 1` and `f r = p k`
  have : HasLiftingProperty fc.i f :=
    ((QLocalData.fibrations_eq_rlp (C := C) ▸ hf : (trivialCofibrations C).rlp f)) fc.i ⟨fc.hi, hiw⟩
  have sq : CommSq (𝟙 X) fc.i f (fc.p ≫ pullback.fst _ _) := ⟨by rw [Category.id_comp, hfac]⟩
  let R : RetractArrow f (fc.p ≫ pullback.fst _ _) :=
    { i := Arrow.homMk fc.i (𝟙 Y) (by simp [hfac])
      r := Arrow.homMk sq.lift (𝟙 Y) (by simp)
      retract := by ext <;> simp }
  have := QLocalData.fibQ_isStableUnderRetracts D
  exact D.FibQ.of_retract R hpk

end StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
