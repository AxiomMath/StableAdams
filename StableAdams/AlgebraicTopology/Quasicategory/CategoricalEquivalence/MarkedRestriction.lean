module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JHomotopyOfEdge
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverse
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Functor.MarkedCurry
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorizationProperties
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All-target class tests give full functor equivalences

Let `u : A → B` with `B` a quasicategory send `W ⊆ A₁` to equivalence edges, and suppose that for every
quasicategory `D` precomposition induces a bijection `[B, D]_J → [A, D]_{J,W}`. Then for every
quasicategory `E` the restriction `u^* : E^B → E^A_W` has a `J`-inverse, hence is a categorical
equivalence. The tests used are `D = E^K` for `K = E^A_W` (surjectivity) and `K = E^B` (injectivity),
transported by the exchange and marked currying isomorphisms.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CTest

open SSet FunComplex QCat PW MarkedFun Core

/-! ### Equivalence-edge relation -/

/-- Two vertices joined by an equivalence edge. -/
def EqRel (X : SSet.{u}) [X.Quasicategory] (a b : X _⦋0⦌) : Prop := ∃ e : X.Edge a b, IsEquivEdge e

lemma eqRel_map {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (φ : X ⟶ Y) {a b : X _⦋0⦌}
    (h : EqRel X a b) : EqRel Y (φ.app _ a) (φ.app _ b) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.map φ, isEquivEdge_map φ he⟩

lemma eqRel_cast {X : SSet.{u}} [X.Quasicategory] {a b a' b' : X _⦋0⦌} (h : EqRel X a b) (ha : a = a')
    (hb : b = b') : EqRel X a' b' := by
  subst ha hb; exact h

lemma jClass_eq_iff_eqRel (K D : SSet.{u}) [D.Quasicategory] (x y : (Fun K D) _⦋0⦌) :
    jClass K D x = jClass K D y ↔ EqRel (Fun K D) x y := by
  constructor
  · intro h
    obtain ⟨φ⟩ := Quotient.exact h
    obtain ⟨f, hf⟩ := cls_surjective φ.hom
    refine ⟨f, ?_⟩
    change IsIso (cls f); rw [hf]; infer_instance
  · rintro ⟨e, he⟩
    exact Quotient.sound ⟨@asIso _ _ _ _ (cls e) he⟩

/-- Equivalence edges between vertices of a full subquasicategory lie in it. -/
lemma eqRel_full {X : SSet.{u}} [X.Quasicategory] {S : X.Subcomplex} [(S : SSet.{u}).Quasicategory]
    (hS : IsFull S) (a b : (S : SSet.{u}) _⦋0⦌) (h : EqRel X a.1 b.1) : EqRel (S : SSet.{u}) a b := by
  obtain ⟨e, he⟩ := h
  have c0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1 := by
    ext k : 3; fin_cases k; rfl
  have c1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0 := by
    ext k : 3; fin_cases k; rfl
  have hmem : e.edge ∈ S.obj (op ⦋1⦌) := by
    apply hS
    intro k
    fin_cases k
    · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e.edge ∈ _
      rw [c0]
      change X.δ 1 e.edge ∈ _
      rw [e.src_eq]; exact a.2
    · change X.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e.edge ∈ _
      rw [c1]
      change X.δ 0 e.edge ∈ _
      rw [e.tgt_eq]; exact b.2
  let s : (S : SSet.{u}) _⦋1⦌ := ⟨e.edge, hmem⟩
  let eS : (S : SSet.{u}).Edge a b := SSet.Edge.mk s (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq)
  refine ⟨eS, ?_⟩
  have h1 : EqE (SSet.yonedaEquiv.symm s ≫ S.ι) := by
    refine (isEquivEdge_congr e _ ?_).1 he
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h2 := eqE_of_full hS _ h1
  exact (isEquivEdge_congr _ eS (Equiv.apply_symm_apply _ _)).1 h2

/-! ### `J`-homotopies give equivalence edges -/

lemma whisker_const {K Z : SSet.{u}} (z : Z _⦋0⦌) :
    (K ◁ (SSet.const z : (Δ[0] : SSet.{u}) ⟶ Z)) = fst K Δ[0] ≫ lift (𝟙 K) (SSet.const z) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [whiskerLeft_snd, Category.assoc, lift_snd, comp_const, comp_const]

lemma δ_ΔJ (i : Fin 2) : SSet.stdSimplex.δ (1 - i) ≫ ΔJ.{u} = SSet.const (jVertex i) := by
  rw [← PfProps.ΔJ_vertex (Δ[0] : SSet.{u}) i, const_eq_toPt]
  congr 1
  rw [ProductCone.toPt_ext (RelNerve.toPt _) (𝟙 _), Category.id_comp]

/-- **A `J`-homotopy `a ≃ b : K → Z` gives an equivalence edge of `Z^K` from `a` to `b`.** -/
theorem eqRel_of_jHomotopy {K Z : SSet.{u}} [Z.Quasicategory] {a b : K ⟶ Z} (H : JHomotopy a b) :
    EqRel (Fun K Z) (toV a) (toV b) := by
  let e : (Δ[1] : SSet.{u}) ⟶ Fun K Z := ΔJ ≫ curryM H.H
  have he : EqE e := by
    have := isEquivEdge_map (curryM H.H) isEquivEdge_ΔJ
    exact (isEquivEdge_congr ((SSet.Edge.mk' (SSet.yonedaEquiv ΔJ.{u})).map (curryM H.H))
      (SSet.Edge.mk' (SSet.yonedaEquiv (ΔJ.{u} ≫ curryM H.H))) (SSet.yonedaEquiv_comp ΔJ.{u} (curryM H.H)).symm).1 this
  have hend : ∀ i : Fin 2, (Fun K Z).δ (1 - i) (SSet.yonedaEquiv e) =
      toV (lift (𝟙 K) (SSet.const (jVertex i)) ≫ H.H) := by
    intro i
    refine (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 - i)) e).symm.trans ?_
    change SSet.yonedaEquiv (SSet.stdSimplex.δ (1 - i) ≫ ΔJ ≫ curryM H.H) = _
    rw [← Category.assoc, curryM_edge, δ_ΔJ, whisker_const, Category.assoc]
  have s0 : (Fun K Z).δ 1 (SSet.yonedaEquiv e) = toV a := by have := hend 0; rw [H.h₀] at this; exact this
  have s1 : (Fun K Z).δ 0 (SSet.yonedaEquiv e) = toV b := by have := hend 1; rw [H.h₁] at this; exact this
  let eE : (Fun K Z).Edge (toV a) (toV b) := SSet.Edge.mk (SSet.yonedaEquiv e) s0 s1
  exact ⟨eE, (isEquivEdge_congr (SSet.Edge.mk' _) eE rfl).1 he⟩

/-- Precomposition of a `J`-homotopy. -/
def JHomotopy.pre {K K' Z : SSet.{u}} {a b : K ⟶ Z} (H : JHomotopy a b) (p : K' ⟶ K) :
    JHomotopy (p ≫ a) (p ≫ b) where
  H := (p ▷ J.{u}) ≫ H.H
  h₀ := by
    have : lift (𝟙 K') (SSet.const (jVertex 0)) ≫ (p ▷ J.{u}) = p ≫ lift (𝟙 K) (SSet.const (jVertex 0)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, this, Category.assoc, H.h₀]
  h₁ := by
    have : lift (𝟙 K') (SSet.const (jVertex 1)) ≫ (p ▷ J.{u}) = p ≫ lift (𝟙 K) (SSet.const (jVertex 1)) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [← Category.assoc, this, Category.assoc, H.h₁]

/-- Postcomposition of a `J`-homotopy. -/
def JHomotopy.post {K Z Z' : SSet.{u}} {a b : K ⟶ Z} (H : JHomotopy a b) (q : Z ⟶ Z') :
    JHomotopy (a ≫ q) (b ≫ q) where
  H := H.H ≫ q
  h₀ := by rw [← Category.assoc, H.h₀]
  h₁ := by rw [← Category.assoc, H.h₁]

/-! ### Exchange and restriction -/

lemma curryM_restr {K K' X E : SSet.{u}} (v : K' ⟶ K) (G : K ⊗ X ⟶ E) :
    curryM G ≫ ProductCone.restr (X := E) v = curryM ((v ▷ X) ≫ G) := by
  ext U x
  change (v ▷ _) ≫ (K ◁ SSet.yonedaEquiv.symm x) ≫ G = (K' ◁ SSet.yonedaEquiv.symm x) ≫ (v ▷ X) ≫ G
  rw [← Category.assoc, ← whisker_exchange, Category.assoc]

lemma σx_natural_left {K K' Y D : SSet.{u}} (v : K' ⟶ K) :
    σx K' Y D ≫ (Y ◁ (v ▷ D)) = (v ▷ (Y ⊗ D)) ≫ σx K Y D := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [σx]
  · apply CartesianMonoidalCategory.hom_ext <;> simp [σx]

/-- **The exchange turns restriction into postcomposition with restriction.** -/
lemma swapMap_pre {K K' Y E D : SSet.{u}} (v : K' ⟶ K) (F : K ⊗ D ⟶ mapObj Y E) :
    swapMap ((v ▷ D) ≫ F) = swapMap F ≫ ProductCone.restr (X := E) v := by
  unfold swapMap
  rw [curryM_restr, uncurry_comp, ← Category.assoc, σx_natural_left, Category.assoc]

lemma pre_swapMap {K K' Y E D : SSet.{u}} (v : K' ⟶ K) (p : Y ⊗ D ⟶ mapObj K E) :
    (v ▷ D) ≫ swapMap p = swapMap (p ≫ ProductCone.restr (X := E) v) := by
  have := swapMap_pre (E := E) v (swapMap p)
  rw [swapMap_swapMap] at this
  rw [← this, swapMap_swapMap]

/-- A map out of `Y × Δ[0]` factors through the projection. -/
lemma eq_fst_comp {Y Z : SSet.{u}} (h : Y ⊗ Δ[0] ⟶ Z) : h = fst Y Δ[0] ≫ lift (𝟙 Y) (RelNerve.toPt Y) ≫ h := by
  conv_lhs => rw [← Category.id_comp h]
  rw [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact ProductCone.toPt_ext _ _

/-! ### The restriction `u^* : E^B → E^A_W` and the class map -/

variable {A B : SSet.{u}} [B.Quasicategory] (u : A ⟶ B) (W : Set (A _⦋1⦌))

omit [B.Quasicategory] in
lemma onEdge_eq {D : SSet.{u}} [D.Quasicategory] (x : (Fun B D) _⦋0⦌) (v : B _⦋1⦌) :
    onEdge B D x v = (lift (𝟙 B) (RelNerve.toPt B) ≫ (x : B ⊗ Δ[0] ⟶ D)).app _ v := by
  change (x : B ⊗ Δ[0] ⟶ D).app _ (pairS v _) = (x : B ⊗ Δ[0] ⟶ D).app _ (pairS v ((RelNerve.toPt B).app _ v))
  congr 2

variable (hW : ∀ w ∈ W, IsEquivEdge (SSet.Edge.mk' (u.app _ w)))

include hW in
lemma pre_marked (D : SSet.{u}) [D.Quasicategory] (x : (Fun B D) _⦋0⦌) :
    IsMarked A W D ((JInv.pre D u).app _ x) := by
  intro w hw
  change IsEquivEdge (SSet.Edge.mk' (onEdge B D x (u.app _ w)))
  rw [onEdge_eq]
  let φ : B ⟶ D := lift (𝟙 B) (RelNerve.toPt B) ≫ (x : B ⊗ Δ[0] ⟶ D)
  exact (isEquivEdge_congr ((SSet.Edge.mk' (u.app _ w)).map φ) (SSet.Edge.mk' (φ.app _ (u.app _ w))) rfl).1
    (isEquivEdge_map φ (hW w hw))

/-- **The restriction `u^* : E^B → E^A_W`.** -/
noncomputable def resW (E : SSet.{u}) [E.Quasicategory] : Fun B E ⟶ (markedFun A W E : SSet.{u}) :=
  Subcomplex.lift (JInv.pre E u) (by
    rintro U _ ⟨x, rfl⟩
    exact (lift_cond_iff A W E _).2 (pre_marked u W hW E) U x)

lemma resW_ι (E : SSet.{u}) [E.Quasicategory] : resW u W hW E ≫ (markedFun A W E).ι = JInv.pre E u := rfl

/-- Precomposition on classes, `[B, D]_J → [A, D]_J`. -/
noncomputable def classRestr (D : SSet.{u}) [D.Quasicategory] : JClasses B D → JClasses A D :=
  Quotient.map (hMap (JInv.pre D u)).obj (fun _ _ ⟨i⟩ => ⟨(hMap _).mapIso i⟩)

omit [B.Quasicategory] in
lemma classRestr_jClass (D : SSet.{u}) [D.Quasicategory] (x : (Fun B D) _⦋0⦌) :
    classRestr u D (jClass B D x) = jClass A D ((JInv.pre D u).app _ x) := rfl

/-- **The class map `[B, D]_J → [A, D]_{J,W}`.** -/
noncomputable def classRestrW (D : SSet.{u}) [D.Quasicategory] : JClasses B D → JClassesW A W D :=
  fun c => ⟨classRestr u D c, Quotient.inductionOn c fun a =>
    ⟨_, pre_marked u W hW D a.pt, (classRestr_jClass u D a.pt).symm⟩⟩

lemma classRestrW_jClass (D : SSet.{u}) [D.Quasicategory] (x : (Fun B D) _⦋0⦌) :
    (classRestrW u W hW D (jClass B D x)).1 = jClass A D ((JInv.pre D u).app _ x) := rfl

end CTest

end StableAdams.SectionedFibrationClassification
