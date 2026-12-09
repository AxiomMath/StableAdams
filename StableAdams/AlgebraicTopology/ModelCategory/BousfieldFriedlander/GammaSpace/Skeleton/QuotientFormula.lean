module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The quotient formula for `csk_{<b}`


For every `n`, `(csk_{<b} A)(n₊)` is the limit over the poset `QuotIdx n b` of equivalence
relations `ρ` on `n₊` with at most `b` classes (rank `|n₊/ρ| - 1 < b`), ordered by further
quotient, of `A(n₊/ρ)`; the quotient `n₊/ρ` is identified with its rank skeleton by the least
representatives of its classes in increasing order (the class of `0` first), see
`QuotIdx.qlabel`, `QuotIdx.quot`.

Proof: `toStrFunctor : QuotIdx ⥤ (n₊ → k₊)` is left adjoint to the kernel
relation functor, hence initial.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

open Classical in
/-- The least representative of the class of `x`. -/
def minRep {n : ℕ} (ρ : Setoid (Fin (n + 1))) (x : Fin (n + 1)) : Fin (n + 1) :=
  (Finset.univ.filter (fun y => ρ x y)).min' ⟨x, by simp [ρ.refl' x]⟩

open Classical in
/-- The set of least representatives of the classes of `ρ`. -/
def reps {n : ℕ} (ρ : Setoid (Fin (n + 1))) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun x => minRep ρ x = x)

section Rep

variable {n : ℕ} (ρ : Setoid (Fin (n + 1)))

open Classical in
lemma minRep_rel (x : Fin (n + 1)) : ρ x (minRep ρ x) := by
  have := Finset.min'_mem (Finset.univ.filter (fun y => ρ x y)) ⟨x, by simp [ρ.refl' x]⟩
  exact (Finset.mem_filter.mp this).2

open Classical in
lemma minRep_le (x y : Fin (n + 1)) (h : ρ x y) : minRep ρ x ≤ y :=
  Finset.min'_le _ _ (by simpa using h)

lemma minRep_eq_of_rel {x y : Fin (n + 1)} (h : ρ x y) : minRep ρ x = minRep ρ y := by
  apply le_antisymm
  · exact minRep_le ρ x _ (ρ.trans' h (minRep_rel ρ y))
  · exact minRep_le ρ y _ (ρ.trans' (ρ.symm' h) (minRep_rel ρ x))

lemma minRep_eq_iff (x y : Fin (n + 1)) : minRep ρ x = minRep ρ y ↔ ρ x y := by
  refine ⟨fun h => ?_, minRep_eq_of_rel ρ⟩
  have h1 := minRep_rel ρ x
  have h2 := minRep_rel ρ y
  rw [h] at h1
  exact ρ.trans' h1 (ρ.symm' h2)

lemma minRep_minRep (x : Fin (n + 1)) : minRep ρ (minRep ρ x) = minRep ρ x :=
  (minRep_eq_of_rel ρ (minRep_rel ρ x)).symm

lemma minRep_zero : minRep ρ 0 = 0 :=
  le_antisymm (minRep_le ρ 0 0 (ρ.refl' 0)) (Fin.zero_le _)

open Classical in
lemma mem_reps (x : Fin (n + 1)) : x ∈ reps ρ ↔ minRep ρ x = x := by simp [reps]

lemma minRep_mem_reps (x : Fin (n + 1)) : minRep ρ x ∈ reps ρ :=
  (mem_reps ρ _).mpr (minRep_minRep ρ x)

lemma zero_mem_reps : (0 : Fin (n + 1)) ∈ reps ρ := (mem_reps ρ 0).mpr (minRep_zero ρ)

/-- The number of classes is at most the size of any target of a function constant on
classes... in the form: `reps (ker p)` injects into the target of `p`. -/
lemma card_reps_ker_le {k : ℕ} (p : Fin (n + 1) → Fin (k + 1)) :
    (reps (Setoid.ker p)).card ≤ k + 1 := by
  have : (reps (Setoid.ker p)).card ≤ (Finset.univ : Finset (Fin (k + 1))).card := by
    apply Finset.card_le_card_of_injOn p (fun _ _ => Finset.mem_univ _)
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_reps] at hx hy
    rw [← hx, ← hy]
    exact minRep_eq_of_rel _ (Setoid.ker_def.mpr hxy)
  simpa using this

end Rep

/-- Equivalence relations on `n₊` with at most `b` classes, ordered by further quotient. -/
abbrev QuotIdx (n b : ℕ) : Type := {ρ : Setoid (Fin (n + 1)) // (reps ρ).card ≤ b}

namespace QuotIdx

variable {n b : ℕ}

lemma le_iff (ρ ρ' : QuotIdx n b) : ρ ≤ ρ' ↔ ∀ x y, ρ.1 x y → ρ'.1 x y :=
  ⟨fun h _ _ hxy => Setoid.le_def.mp h hxy, fun h => Setoid.le_def.mpr (h _ _)⟩

/-- The rank `|n₊/ρ| - 1`. -/
def rank (ρ : QuotIdx n b) : ℕ := (reps ρ.1).card - 1

lemma card_eq (ρ : QuotIdx n b) : (reps ρ.1).card = ρ.rank + 1 := by
  have := Finset.card_pos.mpr ⟨0, zero_mem_reps ρ.1⟩
  unfold rank; omega

lemma rank_lt (ρ : QuotIdx n b) : ρ.rank < b := by
  have := ρ.2; have := card_eq ρ; omega

/-- The labelling of the classes by their least representatives, in increasing order. -/
def qlabel (ρ : QuotIdx n b) : Fin (ρ.rank + 1) ↪o Fin (n + 1) :=
  (reps ρ.1).orderEmbOfFin (card_eq ρ)

lemma qlabel_mem (ρ : QuotIdx n b) (j : Fin (ρ.rank + 1)) : ρ.qlabel j ∈ reps ρ.1 :=
  Finset.orderEmbOfFin_mem _ _ _

lemma qlabel_zero (ρ : QuotIdx n b) : ρ.qlabel 0 = 0 := by
  rw [show (0 : Fin (ρ.rank + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, qlabel,
    Finset.orderEmbOfFin_zero]
  exact le_antisymm (Finset.min'_le _ _ (zero_mem_reps ρ.1)) (Fin.zero_le _)

/-- The label of a class (index of its least representative). -/
def classIdx (ρ : QuotIdx n b) (x : Fin (n + 1)) : Fin (ρ.rank + 1) :=
  ((reps ρ.1).orderIsoOfFin (card_eq ρ)).symm ⟨minRep ρ.1 x, minRep_mem_reps ρ.1 x⟩

@[simp] lemma qlabel_classIdx (ρ : QuotIdx n b) (x : Fin (n + 1)) :
    ρ.qlabel (ρ.classIdx x) = minRep ρ.1 x := by
  change ((((reps ρ.1).orderIsoOfFin (card_eq ρ)) (((reps ρ.1).orderIsoOfFin (card_eq ρ)).symm
    ⟨minRep ρ.1 x, minRep_mem_reps ρ.1 x⟩) : reps ρ.1) : Fin (n + 1)) = _
  simp

lemma classIdx_eq_iff (ρ : QuotIdx n b) (x y : Fin (n + 1)) :
    ρ.classIdx x = ρ.classIdx y ↔ ρ.1 x y := by
  rw [← minRep_eq_iff, ← qlabel_classIdx, ← qlabel_classIdx]
  exact ρ.qlabel.injective.eq_iff.symm

lemma classIdx_qlabel (ρ : QuotIdx n b) (j : Fin (ρ.rank + 1)) :
    ρ.classIdx (ρ.qlabel j) = j := by
  apply ρ.qlabel.injective
  rw [qlabel_classIdx]
  exact (mem_reps ρ.1 _).mp (ρ.qlabel_mem j)

lemma classIdx_zero (ρ : QuotIdx n b) : ρ.classIdx 0 = 0 := by
  rw [← ρ.qlabel_zero, classIdx_qlabel]

/-- The pointed quotient map `n₊ → (|n₊/ρ|-1)₊`. -/
def quot (ρ : QuotIdx n b) : FinPt.of n ⟶ FinPt.of ρ.rank := ⟨ρ.classIdx, ρ.classIdx_zero⟩

/-- The truncation object `n₊/ρ`. -/
abbrev obj' (ρ : QuotIdx n b) : FinPtLT b := tobj b ρ.rank ρ.rank_lt

/-- `ρ` as an object of the comma category `(n₊ → k₊)`. -/
def toStr (ρ : QuotIdx n b) : StructuredArrow (FinPt.of n) (incl b) :=
  StructuredArrow.mk (Y := ρ.obj') ρ.quot

/-- Descend a map constant on `ρ`-classes along the quotient. -/
def descend (ρ : QuotIdx n b) (X : FinPtLT b) (p : FinPt.of n ⟶ X.obj)
    (hp : ∀ x y, ρ.1 x y → p.toFun x = p.toFun y) : ρ.obj' ⟶ X :=
  ObjectProperty.homMk ⟨fun j => p.toFun (ρ.qlabel j), by rw [qlabel_zero, p.map_zero]⟩

@[simp] lemma descend_w (ρ : QuotIdx n b) (X : FinPtLT b) (p : FinPt.of n ⟶ X.obj)
    (hp : ∀ x y, ρ.1 x y → p.toFun x = p.toFun y) :
    ρ.quot ≫ (incl b).map (ρ.descend X p hp) = p :=
  FinPt.hom_ext fun x => by
    change p.toFun (ρ.qlabel (ρ.classIdx x)) = p.toFun x
    rw [qlabel_classIdx]
    exact hp _ _ (ρ.1.symm' (minRep_rel ρ.1 x))

lemma hom_ext_toStr (ρ : QuotIdx n b) {X : StructuredArrow (FinPt.of n) (incl b)}
    (φ ψ : ρ.toStr ⟶ X) : φ = ψ := by
  apply StructuredArrow.hom_ext
  apply ObjectProperty.hom_ext
  refine FinPt.hom_ext fun j => ?_
  have h1 := congrArg (fun g => FinPt.Hom.toFun g (ρ.qlabel j)) (StructuredArrow.w φ)
  have h2 := congrArg (fun g => FinPt.Hom.toFun g (ρ.qlabel j)) (StructuredArrow.w ψ)
  have e : ρ.quot.toFun (ρ.qlabel j) = j := ρ.classIdx_qlabel j
  change φ.right.hom.toFun (ρ.quot.toFun (ρ.qlabel j)) = _ at h1
  change ψ.right.hom.toFun (ρ.quot.toFun (ρ.qlabel j)) = _ at h2
  rw [e] at h1 h2
  exact h1.trans h2.symm

/-- The comma-category arrow for `ρ ≤ ρ'`. -/
def toStrMap {ρ ρ' : QuotIdx n b} (h : ρ ≤ ρ') : ρ.toStr ⟶ ρ'.toStr :=
  StructuredArrow.homMk (ρ.descend ρ'.obj' ρ'.quot (fun x y hxy =>
    (ρ'.classIdx_eq_iff x y).mpr ((le_iff ρ ρ').mp h x y hxy))) (ρ.descend_w _ _ _)

end QuotIdx

open QuotIdx

variable (n b : ℕ)

/-- Quotients as objects of the comma category `(n₊ → k₊)`, `k < b`. -/
def toStrFunctor : QuotIdx n b ⥤ StructuredArrow (FinPt.of n) (incl b) where
  obj ρ := ρ.toStr
  map h := toStrMap (leOfHom h)
  map_id _ := hom_ext_toStr _ _ _
  map_comp _ _ := hom_ext_toStr _ _ _

/-- The kernel relation of an outgoing map. -/
def kerQuot (X : StructuredArrow (FinPt.of n) (incl b)) : QuotIdx n b :=
  ⟨Setoid.ker X.hom.toFun, (card_reps_ker_le _).trans X.right.property⟩

lemma kerQuot_mono {X Y : StructuredArrow (FinPt.of n) (incl b)} (φ : X ⟶ Y) :
    kerQuot n b X ≤ kerQuot n b Y := by
  rw [le_iff]
  intro x y hxy
  change Y.hom.toFun x = Y.hom.toFun y
  have w := StructuredArrow.w φ
  rw [← w]
  change φ.right.hom.toFun (X.hom.toFun x) = φ.right.hom.toFun (X.hom.toFun y)
  rw [Setoid.ker_def.mp hxy]

/-- The kernel functor. -/
def kerFunctor : StructuredArrow (FinPt.of n) (incl b) ⥤ QuotIdx n b where
  obj := kerQuot n b
  map φ := homOfLE (kerQuot_mono n b φ)

lemma le_ker_of_hom {ρ : QuotIdx n b} {X : StructuredArrow (FinPt.of n) (incl b)}
    (φ : ρ.toStr ⟶ X) : ρ ≤ kerQuot n b X := by
  rw [le_iff]
  intro x y hxy
  change X.hom.toFun x = X.hom.toFun y
  rw [← StructuredArrow.w φ]
  change φ.right.hom.toFun (ρ.classIdx x) = φ.right.hom.toFun (ρ.classIdx y)
  rw [(ρ.classIdx_eq_iff x y).mpr hxy]

/-- Quotients are left adjoint to the kernel relation. -/
def quotAdj : toStrFunctor n b ⊣ kerFunctor n b :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun ρ X =>
        { toFun := fun φ => homOfLE (le_ker_of_hom n b φ)
          invFun := fun h => StructuredArrow.homMk
            (ρ.descend X.right X.hom (fun x y hxy => (le_iff _ _).mp (leOfHom h) x y hxy))
            (ρ.descend_w _ _ _)
          left_inv := fun _ => hom_ext_toStr _ _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := fun _ _ => hom_ext_toStr _ _ _
      homEquiv_naturality_right := fun _ _ => Subsingleton.elim _ _ }

instance : (toStrFunctor n b).Initial := Functor.initial_of_adjunction (quotAdj n b)

/-- The quotient diagram `ρ ↦ A(n₊/ρ)` with the induced maps of further quotients. -/
abbrev quotDiagram (A : FinPtLT b ⥤ PtSSet.{u}) : QuotIdx n b ⥤ PtSSet.{u} :=
  toStrFunctor n b ⋙ (StructuredArrow.proj (FinPt.of n) (incl b) ⋙ A)

lemma quotDiagram_obj (A : FinPtLT b ⥤ PtSSet.{u}) (ρ : QuotIdx n b) :
    (quotDiagram n b A).obj ρ = A.obj ρ.obj' := rfl

/-- The actual leg `(csk_{<b} A)(n₊) → A(n₊/ρ)`. -/
def quotLeg (A : FinPtLT b ⥤ PtSSet.{u}) (ρ : QuotIdx n b) :
    ((cskLT b).obj A).obj (FinPt.of n) ⟶ A.obj ρ.obj' :=
  ((cskLT b).obj A).map ρ.quot ≫ ((cskAdj.{u} b).counit.app A).app ρ.obj'

/-- The quotient cone on `(csk_{<b} A)(n₊)`. -/
def quotCone (A : FinPtLT b ⥤ PtSSet.{u}) : Cone (quotDiagram n b A) :=
  ((Functor.RightExtension.mk _ ((incl b).ranCounit.app A)).coneAt
    (FinPt.of n)).whisker (toStrFunctor n b)

lemma quotCone_pt (A : FinPtLT b ⥤ PtSSet.{u}) :
    (quotCone n b A).pt = ((cskLT b).obj A).obj (FinPt.of n) := rfl

lemma quotCone_π_app (A : FinPtLT b ⥤ PtSSet.{u}) (ρ : QuotIdx n b) :
    (quotCone n b A).π.app ρ = quotLeg n b A ρ := by
  rw [quotLeg, Functor.ranAdjunction_counit]
  rfl

/-- **Quotient formula**: `(csk_{<b} A)(n₊) = lim_{ρ, |n₊/ρ|-1 < b} A(n₊/ρ)`. -/
def isLimitQuotCone (A : FinPtLT b ⥤ PtSSet.{u}) : IsLimit (quotCone n b A) :=
  (Functor.Initial.isLimitWhiskerEquiv (toStrFunctor n b) _).symm
    ((incl b).isPointwiseRightKanExtensionRanCounit A (FinPt.of n))

/-- Naturality of the quotient formula in the diagram. -/
lemma quotLeg_naturality {A A' : FinPtLT b ⥤ PtSSet.{u}} (φ : A ⟶ A') (ρ : QuotIdx n b) :
    ((cskLT b).map φ).app (FinPt.of n) ≫ quotLeg n b A' ρ =
      quotLeg n b A ρ ≫ φ.app ρ.obj' := by
  unfold quotLeg
  rw [← Category.assoc, ← ((cskLT b).map φ).naturality, Category.assoc, Category.assoc]
  congr 1
  exact congrArg (fun ψ => NatTrans.app ψ ρ.obj') ((cskAdj.{u} b).counit.naturality φ)

/-! ### The `Σₙ` action on quotients -/

lemma card_reps_le_iff_ne_bot (ρ : Setoid (Fin (n + 1))) : (reps ρ).card ≤ n ↔ ρ ≠ ⊥ := by
  constructor
  · rintro h rfl
    have : reps (⊥ : Setoid (Fin (n + 1))) = Finset.univ := by
      ext x
      simp only [mem_reps, Finset.mem_univ, iff_true]
      have := minRep_rel (⊥ : Setoid (Fin (n + 1))) x
      exact (Setoid.bot_def ▸ this).symm
    rw [this] at h
    simp at h
  · intro h
    by_contra hc
    rw [not_le] at hc
    apply h
    have hu : reps ρ = Finset.univ := by
      apply Finset.eq_univ_of_card
      have := Finset.card_le_univ (reps ρ)
      simp only [Fintype.card_fin] at this ⊢
      omega
    apply le_antisymm _ bot_le
    rw [Setoid.le_def]
    intro x y hxy
    have hx := (mem_reps ρ x).mp (hu ▸ Finset.mem_univ x)
    have hy := (mem_reps ρ y).mp (hu ▸ Finset.mem_univ y)
    rw [← hx, ← hy]
    exact minRep_eq_of_rel ρ hxy

end

end StableAdams.SectionedFibrationClassification.BFGamma
