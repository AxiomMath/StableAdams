module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.LevelOneBar
public import Mathlib.CategoryTheory.Monoidal.Mon
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Detecting strict trivial cofibrations of sequential spectra

For a map of sequential spectra `f : E ⟶ F` write `λ₀(f) = f₀` and
`λ_{n+1}(f) : E_{n+1} ⊔_{Σ ∧ E_n} (Σ ∧ F_n) ⟶ F_{n+1}` (`Spectrum.latchingMap`).

* Every strict cofibration is levelwise a monomorphism (`Spectrum.IsStrictCofibration.mono_f`).
* **`f` is a strict cofibration and a level weak equivalence iff every `λ_n(f)` is a pointed
  trivial cofibration** (`isStrictCofibration_and_isLevelWeakEquivalence_iff`).
* Strict cofibrations, level fibrations and level weak equivalences are closed under retracts in
  the arrow category (`isStrictCofibration_of_retract`, `isLevelFibration_of_retract`,
  `isLevelWeakEquivalence_of_retract`); level weak equivalences satisfy two-out-of-three
  (`isLevelWeakEquivalence_twoOutOfThree`).

The suspension step uses that `Σ ∧ -` preserves pointed trivial cofibrations
(`isPtTrivCof_smashMap`), obtained from the smash pushout-product theorem
`PointedSimplicialSetModel.PointedModel.smashPP_cofibration` applied to the basepoint inclusion `* ⟶ S¹`.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.StrictDet

open PtSSet Spectrum PointedSimplicialSetModel.PointedModel

/-- A pointed trivial cofibration: an underlying monomorphism and weak equivalence. -/
def IsPtTrivCof {X Y : PtSSet.{u}} (g : X ⟶ Y) : Prop :=
  Mono (toSSet.map g) ∧ SSetW.IsWeakEquivalence (toSSet.map g)

lemma mono_toSSet_iff {X Y : PtSSet.{u}} (g : X ⟶ Y) : Mono (toSSet.map g) ↔ Mono g := by
  rw [NatTrans.mono_iff_mono_app, PtSSet.mono_iff_injective]
  refine forall_congr' fun K => ?_
  rw [CategoryTheory.mono_iff_injective]
  rfl

/-! ### The point and `Σ ∧ -` -/

/-- The one-point pointed simplicial set. -/
def pt : PtSSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj ⟨PUnit, PUnit.unit⟩

instance (n : SimplexCategoryᵒᵖ) : Subsingleton (pt.{u}.obj n) :=
  inferInstanceAs (Subsingleton PUnit)

/-- The basepoint inclusion `* ⟶ X`. -/
def basept (X : PtSSet.{u}) : pt ⟶ X where
  app n := ⟨fun _ => (X.obj n).point, rfl⟩
  naturality _ _ θ := by
    ext x
    exact ((X.map θ).map_point).symm

lemma subsingleton_smash_pt (K : PtSSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((smash pt K).obj n) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨x, y, rfl⟩ := PointedSmash.mk_surjective a
  obtain ⟨x', y', rfl⟩ := PointedSmash.mk_surjective b
  exact Quot.sound ⟨Or.inl (Subsingleton.elim _ _), Or.inl (Subsingleton.elim _ _)⟩

/-- A map between pointed simplicial sets that are degreewise points is an isomorphism. -/
lemma isIso_of_subsingleton {X Y : PtSSet.{u}} (g : X ⟶ Y) (hX : ∀ n, Subsingleton (X.obj n))
    (hY : ∀ n, Subsingleton (Y.obj n)) : IsIso g := by
  let h : Y ⟶ X :=
    { app := fun n => ⟨fun _ => (X.obj n).point, rfl⟩
      naturality := fun _ _ θ => by
        ext y
        exact ((X.map θ).map_point).symm }
  refine ⟨h, ?_, ?_⟩
  · ext n x
    exact (hX n).elim _ _
  · ext n y
    exact (hY n).elim _ _

/-- **`Σ ∧ -` preserves pointed trivial cofibrations.** -/
theorem isPtTrivCof_smashMap {K L : PtSSet.{u}} (j : K ⟶ L) (hj : IsPtTrivCof j) :
    IsPtTrivCof (smashMap (𝟙 ptCircle) j) := by
  have hjm : Mono j := (mono_toSSet_iff j).1 hj.1
  refine ⟨(mono_toSSet_iff _).2 inferInstance, ?_⟩
  have hi : Mono (toSSet.map (basept ptCircle)) := by
    rw [mono_toSSet_iff, PtSSet.mono_iff_injective]
    intro n a b _
    exact Subsingleton.elim _ _
  have hPP := (smashPP_cofibration (basept ptCircle) j hi hj.1).2 (Or.inr hj.2)
  have hiso : IsIso (smashMap (𝟙 pt) j) :=
    isIso_of_subsingleton _ (subsingleton_smash_pt K) (subsingleton_smash_pt L)
  have hinl : SSetW.IsWeakEquivalence (toSSet.map
      (pushout.inl (smashMap (basept ptCircle) (𝟙 K)) (smashMap (𝟙 pt) j))) :=
    SSetW.isWeakEquivalence_of_isIso _
  rw [← inl_smashPP, Functor.map_comp]
  exact hinl.comp hPP

/-! ### The detection theorem -/

section Detection

attribute [local instance] modelCategory

variable {E F : Spectrum.{u}}

lemma trivialCofibrations_iff {X Y : PtSSet.{u}} (g : X ⟶ Y) :
    trivialCofibrations PtSSet.{u} g ↔ IsPtTrivCof g :=
  ⟨fun h => ⟨(cofP_iff g).1 h.1, (weP_iff g).1 h.2⟩,
    fun h => ⟨(cofP_iff g).2 h.1, (weP_iff g).2 h.2⟩⟩

/-- The first factor `E_{n+1} ⟶ L_n(f)` is a pointed trivial cofibration when `f_n` is. -/
lemma isPtTrivCof_inl (f : E ⟶ F) (n : ℕ) (h : IsPtTrivCof (f.f n)) :
    IsPtTrivCof (pushout.inl (E.σ n) (smashMap (𝟙 ptCircle) (f.f n))) := by
  rw [← trivialCofibrations_iff]
  exact (trivialCofibrations PtSSet.{u}).pushout_inl _ _
    ((trivialCofibrations_iff _).2 (isPtTrivCof_smashMap _ h))

/-- `λ_n(f)`. -/
noncomputable def lam (f : E ⟶ F) : (n : ℕ) → CategoryTheory.Arrow PtSSet.{u}
  | 0 => CategoryTheory.Arrow.mk (f.f 0)
  | n + 1 => CategoryTheory.Arrow.mk (latchingMap f n)

/-- **`f` is a strict cofibration and a level weak equivalence iff every `λ_n(f)` is a pointed
trivial cofibration.** -/
theorem isStrictCofibration_and_isLevelWeakEquivalence_iff (f : E ⟶ F) :
    IsStrictCofibration f ∧ IsLevelWeakEquivalence f ↔ ∀ n, IsPtTrivCof (lam f n).hom := by
  constructor
  · rintro ⟨hc, hw⟩ n
    cases n with
    | zero => exact ⟨(mono_toSSet_iff _).2 hc.1, hw 0⟩
    | succ n =>
      change Mono (toSSet.map (latchingMap f n)) ∧ SSetW.IsWeakEquivalence (toSSet.map (latchingMap f n))
      refine ⟨(mono_toSSet_iff _).2 (hc.2 n), ?_⟩
      have hfn : IsPtTrivCof (f.f n) := ⟨(mono_toSSet_iff _).2 (hc.mono_f n), hw n⟩
      have h1 := (isPtTrivCof_inl f n hfn).2
      have h2 : SSetW.IsWeakEquivalence (toSSet.map
          (pushout.inl (E.σ n) (smashMap (𝟙 ptCircle) (f.f n)) ≫ latchingMap f n)) := by
        rw [inl_latchingMap]; exact hw (n + 1)
      erw [Functor.map_comp] at h2
      exact SSetW.IsWeakEquivalence.of_comp_right h1 h2
  · intro h
    have hc : IsStrictCofibration f :=
      ⟨(mono_toSSet_iff _).1 (h 0).1, fun n => (mono_toSSet_iff _).1 (h (n + 1)).1⟩
    refine ⟨hc, fun n => ?_⟩
    induction n with
    | zero => exact (h 0).2
    | succ n ih =>
      have hfn : IsPtTrivCof (f.f n) := ⟨(mono_toSSet_iff _).2 (hc.mono_f n), ih⟩
      rw [← inl_latchingMap]
      erw [Functor.map_comp]
      exact (isPtTrivCof_inl f n hfn).2.comp (h (n + 1)).2

end Detection

/-! ### Retracts and two-out-of-three -/

section Retracts

variable {E F E' F' : Spectrum.{u}}

/-- Level weak equivalences satisfy two-out-of-three. -/
theorem isLevelWeakEquivalence_twoOutOfThree {E₁ E₂ E₃ : Spectrum.{u}} (f : E₁ ⟶ E₂)
    (g : E₂ ⟶ E₃) :
    (IsLevelWeakEquivalence f → IsLevelWeakEquivalence g → IsLevelWeakEquivalence (f ≫ g)) ∧
    (IsLevelWeakEquivalence g → IsLevelWeakEquivalence (f ≫ g) → IsLevelWeakEquivalence f) ∧
    (IsLevelWeakEquivalence f → IsLevelWeakEquivalence (f ≫ g) → IsLevelWeakEquivalence g) := by
  refine ⟨fun hf hg n => ?_, fun hg hfg n => ?_, fun hf hfg n => ?_⟩
  · change SSetW.IsWeakEquivalence (toSSet.map (f.f n ≫ g.f n))
    rw [Functor.map_comp]; exact (hf n).comp (hg n)
  · have := hfg n
    change SSetW.IsWeakEquivalence (toSSet.map (f.f n ≫ g.f n)) at this
    rw [Functor.map_comp] at this
    exact SSetW.IsWeakEquivalence.of_comp_left (hg n) this
  · have := hfg n
    change SSetW.IsWeakEquivalence (toSSet.map (f.f n ≫ g.f n)) at this
    rw [Functor.map_comp] at this
    exact SSetW.IsWeakEquivalence.of_comp_right (hf n) this

/-- A retract of arrows of spectra gives levelwise retracts. -/
def retractLevel {f : E ⟶ F} {g : E' ⟶ F'} (R : Retract (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)) (n : ℕ) :
    Retract (CategoryTheory.Arrow.mk (f.f n)) (CategoryTheory.Arrow.mk (g.f n)) :=
  R.map (Functor.mapArrow (level n))

attribute [local instance] modelCategory in
theorem isLevelWeakEquivalence_of_retract {f : E ⟶ F} {g : E' ⟶ F'}
    (R : Retract (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)) (hg : IsLevelWeakEquivalence g) :
    IsLevelWeakEquivalence f := fun n =>
  (weP_iff _).1 ((weakEquivalences PtSSet.{u}).of_retract (retractLevel R n)
    ((weP_iff _).2 (hg n)))

attribute [local instance] modelCategory in
theorem isLevelFibration_of_retract {f : E ⟶ F} {g : E' ⟶ F'}
    (R : Retract (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)) (hg : IsLevelFibration g) :
    IsLevelFibration f := fun n =>
  (fibP_iff _).1 ((fibrations PtSSet.{u}).of_retract (retractLevel R n) ((fibP_iff _).2 (hg n)))

/-- The latching map, with its source displayed as the pushout. -/
noncomputable def lm (f : E ⟶ F) (n : ℕ) :
    pushout (E.σ n) (smashMap (𝟙 ptCircle) (f.f n)) ⟶ F.E (n + 1) :=
  pushout.desc (f.f (n + 1)) (F.σ n) (f.comm n)

@[reassoc]
lemma inl_lm (f : E ⟶ F) (n : ℕ) : pushout.inl _ _ ≫ lm f n = f.f (n + 1) :=
  pushout.inl_desc _ _ _

@[reassoc]
lemma inr_lm (f : E ⟶ F) (n : ℕ) : pushout.inr _ _ ≫ lm f n = F.σ n :=
  pushout.inr_desc _ _ _

/-- The map of latching objects induced by a square of spectra. -/
noncomputable def latchMap {f : E ⟶ F} {g : E' ⟶ F'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (n : ℕ) :
    pushout (E.σ n) (smashMap (𝟙 ptCircle) (f.f n)) ⟶
      pushout (E'.σ n) (smashMap (𝟙 ptCircle) (g.f n)) :=
  pushout.map _ _ _ _ (φ.left.f (n + 1)) (smashMap (𝟙 ptCircle) (φ.right.f n))
    (smashMap (𝟙 ptCircle) (φ.left.f n)) (φ.left.comm n) (by
      rw [smashMap_comp, smashMap_comp]
      have := congrArg (fun ψ => Spectrum.Hom.f ψ n) φ.w
      simp only [CategoryTheory.Arrow.mk_hom, Spectrum.comp_f] at this
      rw [← this])

@[reassoc]
lemma inl_latchMap {f : E ⟶ F} {g : E' ⟶ F'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (n : ℕ) :
    pushout.inl _ _ ≫ latchMap φ n = φ.left.f (n + 1) ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc]
lemma inr_latchMap {f : E ⟶ F} {g : E' ⟶ F'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (n : ℕ) :
    pushout.inr _ _ ≫ latchMap φ n = smashMap (𝟙 ptCircle) (φ.right.f n) ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma latchMap_comm {f : E ⟶ F} {g : E' ⟶ F'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (n : ℕ) :
    latchMap φ n ≫ lm g n = lm f n ≫ φ.right.f (n + 1) := by
  apply pushout.hom_ext
  · simp only [inl_latchMap_assoc, inl_lm, inl_lm_assoc]
    exact congrArg (fun ψ => Spectrum.Hom.f ψ (n + 1)) φ.w
  · simp only [inr_latchMap_assoc, inr_lm, inr_lm_assoc]
    exact (φ.right.comm n).symm

/-- The square of latching maps. -/
noncomputable def latchArrow {f : E ⟶ F} {g : E' ⟶ F'}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g) (n : ℕ) :
    CategoryTheory.Arrow.mk (lm f n) ⟶ CategoryTheory.Arrow.mk (lm g n) :=
  CategoryTheory.Arrow.homMk (latchMap φ n) (φ.right.f (n + 1)) (latchMap_comm φ n)

lemma latchMap_comp {E'' F'' : Spectrum.{u}} {f : E ⟶ F} {g : E' ⟶ F'} {h : E'' ⟶ F''}
    (φ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk g)
    (ψ : CategoryTheory.Arrow.mk g ⟶ CategoryTheory.Arrow.mk h) (n : ℕ) :
    latchMap φ n ≫ latchMap ψ n = latchMap (φ ≫ ψ) n := by
  apply pushout.hom_ext
  · rw [inl_latchMap_assoc, inl_latchMap, inl_latchMap, ← Category.assoc]
    rfl
  · rw [inr_latchMap_assoc, inr_latchMap, inr_latchMap, ← Category.assoc, smashMap_comp,
      Category.comp_id]
    rfl

lemma latchMap_id {f : E ⟶ F} (n : ℕ) : latchMap (𝟙 (CategoryTheory.Arrow.mk f)) n = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [inl_latchMap, Category.comp_id]
    exact Category.id_comp _
  · rw [inr_latchMap, Category.comp_id]
    have : smashMap (𝟙 ptCircle)
        ((𝟙 (CategoryTheory.Arrow.mk f) : CategoryTheory.Arrow.mk f ⟶ _).right.f n) = 𝟙 _ :=
      NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ _ => rfl
    rw [this, Category.id_comp]

/-- A retract of arrows of spectra gives retracts of the latching maps. -/
noncomputable def retractLatch {f : E ⟶ F} {g : E' ⟶ F'}
    (R : Retract (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)) (n : ℕ) :
    Retract (CategoryTheory.Arrow.mk (lm f n)) (CategoryTheory.Arrow.mk (lm g n)) where
  i := latchArrow R.i n
  r := latchArrow R.r n
  retract := by
    refine CategoryTheory.Arrow.hom_ext _ _ ?_ ?_
    · change latchMap R.i n ≫ latchMap R.r n = 𝟙 _
      rw [latchMap_comp, R.retract, latchMap_id]
    · change R.i.right.f (n + 1) ≫ R.r.right.f (n + 1) = 𝟙 _
      have := congrArg (fun ψ : CategoryTheory.Arrow.mk f ⟶ CategoryTheory.Arrow.mk f =>
        Spectrum.Hom.f ψ.right (n + 1)) R.retract
      exact this

/-- **Strict cofibrations are closed under retracts.** -/
theorem isStrictCofibration_of_retract {f : E ⟶ F} {g : E' ⟶ F'}
    (R : Retract (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)) (hg : IsStrictCofibration g) :
    IsStrictCofibration f :=
  ⟨(monomorphisms PtSSet.{u}).of_retract (retractLevel R 0) hg.1,
    fun n => (monomorphisms PtSSet.{u}).of_retract (retractLatch R n) (show Mono (lm g n) from hg.2 n)⟩

end Retracts

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.StrictDet
