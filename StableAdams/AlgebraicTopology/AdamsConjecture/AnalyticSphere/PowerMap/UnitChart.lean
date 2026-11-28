module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.SimplicialScheme.Evaluation
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticNormalizerCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticSphereCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereModel
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section

namespace StableAdams.SectionedFibrationClassification.CBar

/-- A decomposition with finite labels and finitely many complex units on each label. -/
structure AnalyticUnitChart (X : Type) [TopologicalSpace X] where
  Label : Type
  Slot : Label → Type
  finiteLabel : Finite Label
  finiteSlot : ∀ l, Finite (Slot l)
  homeo : X ≃ₜ Σ l, Slot l → ℂˣ

namespace AnalyticUnitChart

/-- Power fixes the label and acts on each unit in its fibre. -/
def power {L : Type} {A : L → Type} (k : ℕ) (z : Σ l, A l → ℂˣ) :
    Σ l, A l → ℂˣ :=
  ⟨z.1, fun i ↦ z.2 i ^ k⟩

private abbrev Carr (L : Type) (A : L → Type) := Σ l, A l → ℂˣ

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private def pull (D : AnalyticUnitChart Y) (e : X ≃ₜ Y) : AnalyticUnitChart X :=
  ⟨D.Label, D.Slot, D.finiteLabel, D.finiteSlot, e.trans D.homeo⟩

private def point (e : X ≃ PUnit) : AnalyticUnitChart X := by
  letI : Subsingleton X := e.injective.subsingleton
  let eqv : X ≃ Carr PUnit (fun _ ↦ Fin 0) :=
    { toFun := fun _ ↦ ⟨PUnit.unit, Fin.elim0⟩
      invFun := fun _ ↦ e.symm PUnit.unit
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := by
        rintro ⟨⟨⟩, f⟩
        exact congrArg (Sigma.mk PUnit.unit) (funext fun i ↦ i.elim0) }
  exact ⟨PUnit, fun _ ↦ Fin 0, inferInstance, fun _ ↦ inferInstance,
    { toEquiv := eqv
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_const }⟩

private theorem point_law (e : X ≃ PUnit) (k : ℕ) (x y : X) :
    (point e).homeo y = power k ((point e).homeo x) :=
  congrArg (Sigma.mk PUnit.unit) (funext fun i ↦ i.elim0)

private def labelled (L A : Type) [Finite L] [Finite A] [TopologicalSpace L]
    [DiscreteTopology L] : AnalyticUnitChart (L × (A → ℂˣ)) where
  Label := L
  Slot := fun _ ↦ A
  finiteLabel := inferInstance
  finiteSlot := fun _ ↦ inferInstance
  homeo :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨z.1, z.2⟩
          invFun := fun z ↦ (z.1, z.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      continuous_toFun := continuous_prod_of_discrete_left.2 fun l ↦ by
        change Continuous (@Sigma.mk L (fun _ ↦ A → ℂˣ) l)
        exact continuous_sigmaMk
      continuous_invFun := continuous_sigma fun _ ↦ continuous_const.prodMk continuous_id }

private abbrev sumSlot {L M : Type} (A : L → Type) (B : M → Type) : L ⊕ M → Type :=
  Sum.elim A B

private def sum (D : AnalyticUnitChart X) (E : AnalyticUnitChart Y) :
    AnalyticUnitChart (X ⊕ Y) := by
  letI := D.finiteLabel
  letI := E.finiteLabel
  let U := sumSlot D.Slot E.Slot
  let eqv := Equiv.sumSigmaDistrib (fun l ↦ U l → ℂˣ)
  let e : Carr D.Label D.Slot ⊕ Carr E.Label E.Slot ≃ₜ Carr (D.Label ⊕ E.Label) U :=
    { toEquiv := eqv.symm
      continuous_toFun := continuous_sum_dom.2
        ⟨continuous_sigma fun l ↦ by
          change Continuous (@Sigma.mk (D.Label ⊕ E.Label) (fun j ↦ U j → ℂˣ) (.inl l))
          exact continuous_sigmaMk,
          continuous_sigma fun l ↦ by
            change Continuous (@Sigma.mk (D.Label ⊕ E.Label) (fun j ↦ U j → ℂˣ) (.inr l))
            exact continuous_sigmaMk⟩
      continuous_invFun := continuous_sigma fun l ↦ by
        cases l
        · exact continuous_inl.comp continuous_sigmaMk
        · exact continuous_inr.comp continuous_sigmaMk }
  exact ⟨D.Label ⊕ E.Label, U, inferInstance,
    Sum.rec D.finiteSlot E.finiteSlot, (D.homeo.sumCongr E.homeo).trans e⟩

private theorem sum_left_law (D : AnalyticUnitChart X) (E : AnalyticUnitChart Y)
    (k : ℕ) {x y : X} (h : D.homeo y = power k (D.homeo x)) :
    (sum D E).homeo (.inl y) = power k ((sum D E).homeo (.inl x)) := by
  change (⟨Sum.inl (D.homeo y).1, (D.homeo y).2⟩ :
    Carr (D.Label ⊕ E.Label) (sumSlot D.Slot E.Slot)) = _
  exact (congrArg (fun z : Carr D.Label D.Slot ↦
    (⟨Sum.inl z.1, z.2⟩ : Carr (D.Label ⊕ E.Label) (sumSlot D.Slot E.Slot))) h).trans rfl

private theorem sum_right_law (D : AnalyticUnitChart X) (E : AnalyticUnitChart Y)
    (k : ℕ) {x y : Y} (h : E.homeo y = power k (E.homeo x)) :
    (sum D E).homeo (.inr y) = power k ((sum D E).homeo (.inr x)) := by
  change (⟨Sum.inr (E.homeo y).1, (E.homeo y).2⟩ :
    Carr (D.Label ⊕ E.Label) (sumSlot D.Slot E.Slot)) = _
  exact (congrArg (fun z : Carr E.Label E.Slot ↦
    (⟨Sum.inr z.1, z.2⟩ : Carr (D.Label ⊕ E.Label) (sumSlot D.Slot E.Slot))) h).trans rfl

private def prodPack {L M : Type} {A : L → Type} {B : M → Type}
    (x : Carr L A) (y : Carr M B) : Carr (L × M) (fun l ↦ A l.1 ⊕ B l.2) :=
  ⟨(x.1, y.1), Sum.elim x.2 y.2⟩

private def prod (D : AnalyticUnitChart X) (E : AnalyticUnitChart Y) :
    AnalyticUnitChart (X × Y) := by
  letI := D.finiteLabel
  letI := E.finiteLabel
  let eqv : Carr (D.Label × E.Label) (fun l ↦ D.Slot l.1 ⊕ E.Slot l.2) ≃
      Carr D.Label D.Slot × Carr E.Label E.Slot :=
    { toFun := fun z ↦ (⟨z.1.1, z.2 ∘ Sum.inl⟩, ⟨z.1.2, z.2 ∘ Sum.inr⟩)
      invFun := fun z ↦ prodPack z.1 z.2
      left_inv := by
        rintro ⟨⟨a, b⟩, z⟩
        exact congrArg (Sigma.mk (a, b)) (funext fun i ↦ by cases i <;> rfl)
      right_inv := by rintro ⟨⟨a, x⟩, ⟨b, y⟩⟩; rfl }
  let e := (eqv.toHomeomorphOfContinuousOpen
    (continuous_sigma fun l ↦ by
      let h : (D.Slot l.1 ⊕ E.Slot l.2 → ℂˣ) ≃ₜ
          (D.Slot l.1 → ℂˣ) × (E.Slot l.2 → ℂˣ) :=
        Homeomorph.sumArrowHomeomorphProdArrow
      change Continuous (fun z ↦
        ((⟨l.1, (h z).1⟩ : Carr D.Label D.Slot), (⟨l.2, (h z).2⟩ : Carr E.Label E.Slot)))
      exact (continuous_sigmaMk.comp h.continuous.fst).prodMk
        (continuous_sigmaMk.comp h.continuous.snd))
    (isOpenMap_sigma.2 fun l ↦ by
      change IsOpenMap (Prod.map
        (@Sigma.mk D.Label (fun a ↦ D.Slot a → ℂˣ) l.1)
        (@Sigma.mk E.Label (fun b ↦ E.Slot b → ℂˣ) l.2) ∘
          Homeomorph.sumArrowHomeomorphProdArrow)
      exact (isOpenMap_sigmaMk.prodMap isOpenMap_sigmaMk).comp
        Homeomorph.sumArrowHomeomorphProdArrow.isOpenMap)).symm
  exact ⟨D.Label × E.Label, fun l ↦ D.Slot l.1 ⊕ E.Slot l.2, inferInstance,
    fun l ↦ by
      letI := D.finiteSlot l.1
      letI := E.finiteSlot l.2
      infer_instance,
    (D.homeo.prodCongr E.homeo).trans e⟩

private theorem prod_law (D : AnalyticUnitChart X) (E : AnalyticUnitChart Y)
    (k : ℕ) {x y : X × Y}
    (hx : D.homeo y.1 = power k (D.homeo x.1))
    (hy : E.homeo y.2 = power k (E.homeo x.2)) :
    (prod D E).homeo y = power k ((prod D E).homeo x) := by
  change prodPack (D.homeo y.1) (E.homeo y.2) =
    power k (prodPack (D.homeo x.1) (E.homeo x.2))
  rw [hx, hy] <;> exact congrArg (Sigma.mk _) (funext fun i ↦ by cases i <;> rfl)

private def piPack {ι : Type} {L : ι → Type} {A : ∀ i, L i → Type}
    (x : ∀ i, Carr (L i) (A i)) : Carr (∀ i, L i) (fun l ↦ Σ i, A i (l i)) :=
  ⟨fun i ↦ (x i).1, fun j ↦ (x j.1).2 j.2⟩

private def pi {ι : Type} [Finite ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
    (D : ∀ i, AnalyticUnitChart (Z i)) : AnalyticUnitChart (∀ i, Z i) := by
  letI : ∀ i, Finite (D i).Label := fun i ↦ (D i).finiteLabel
  let L := ∀ i, (D i).Label
  let A (l : L) := Σ i, (D i).Slot (l i)
  let eqv : Carr L A ≃ (∀ i, Carr (D i).Label (D i).Slot) :=
    { toFun := fun z i ↦ ⟨z.1 i, fun j ↦ z.2 ⟨i, j⟩⟩
      invFun := piPack
      left_inv := by rintro ⟨l, z⟩; rfl
      right_inv := by
        intro z
        funext i
        change (⟨(z i).1, (z i).2⟩ : Carr (D i).Label (D i).Slot) = z i
        cases z i
        rfl }
  have hopen (l : L) : IsOpenEmbedding
      (fun z : A l → ℂˣ ↦ fun i ↦
        (⟨l i, fun j ↦ z ⟨i, j⟩⟩ : Carr (D i).Label (D i).Slot)) := by
    let e : (A l → ℂˣ) ≃ₜ (∀ i, (D i).Slot (l i) → ℂˣ) :=
      { toEquiv := Equiv.piCurry (fun _ _ ↦ ℂˣ)
        continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
          continuous_apply (⟨i, j⟩ : A l)
        continuous_invFun := continuous_pi fun j ↦
          (continuous_apply j.2).comp (continuous_apply j.1) }
    exact (IsOpenEmbedding.piMap fun i ↦
      (IsOpenEmbedding.sigmaMk : IsOpenEmbedding
        (@Sigma.mk (D i).Label (fun m ↦ (D i).Slot m → ℂˣ) (l i)))).comp e.isOpenEmbedding
  let e := (eqv.toHomeomorphOfContinuousOpen
    (continuous_sigma fun l ↦ (hopen l).continuous)
    (isOpenMap_sigma.2 fun l ↦ (hopen l).isOpenMap)).symm
  exact ⟨L, A, inferInstance,
    fun l ↦ by
      letI : ∀ i, Finite ((D i).Slot (l i)) := fun i ↦ (D i).finiteSlot _
      infer_instance,
    (Homeomorph.piCongrRight fun i ↦ (D i).homeo).trans e⟩

private theorem pi_law {ι : Type} [Finite ι] {Z : ι → Type} [∀ i, TopologicalSpace (Z i)]
    (D : ∀ i, AnalyticUnitChart (Z i)) (k : ℕ) {x y : ∀ i, Z i}
    (h : ∀ i, (D i).homeo (y i) = power k ((D i).homeo (x i))) :
    (pi D).homeo y = power k ((pi D).homeo x) := by
  change piPack (fun i ↦ (D i).homeo (y i)) = power k (piPack fun i ↦ (D i).homeo (x i))
  rw [funext h] <;> rfl

private def sphereInner (s : SimplexCategory) : AnalyticUnitChart (Comp ℂˣ s) := by
  letI : Finite (TeichFrob.Mixed s) := Finite.of_injective TeichFrob.Mixed.a fun x y h ↦ by
    cases x
    cases y
    cases h
    rfl
  exact sum (point (Equiv.refl PUnit))
    (pull (labelled (TeichFrob.Mixed s) PUnit)
      ((Homeomorph.refl _).prodCongr (Homeomorph.funUnique PUnit ℂˣ).symm))

private theorem sphereInner_law (s : SimplexCategory) (k : ℕ) (x : Comp ℂˣ s) :
    (sphereInner s).homeo (compLab (powMonoidHom k) x) =
      power k ((sphereInner s).homeo x) := by
  rcases x with p | ⟨l, u⟩
  · exact sum_left_law _ _ _ (point_law _ _ _ _)
  · exact sum_right_law _ _ _
      (congrArg (Sigma.mk l) (funext fun _ : PUnit ↦ rfl))

private def spherePow (i : ℕ) (s : SimplexCategory) : AnalyticUnitChart (Pow ℂˣ i s) :=
  sum (point (Equiv.refl PUnit)) (pi fun _ : Fin i ↦ sphereInner s)

private theorem spherePow_law (i k : ℕ) (s : SimplexCategory) (z : Pow ℂˣ i s) :
    (spherePow i s).homeo (powLab i (powMonoidHom k) z) =
      power k ((spherePow i s).homeo z) := by
  rcases z with p | z
  · exact sum_left_law _ _ _ (point_law _ _ _ _)
  · exact sum_right_law _ _ _ (pi_law _ _ (fun j ↦ sphereInner_law s k (z j)))

private def sphere (s : SimplexCategoryᵒᵖ) :
    (i : ℕ) → AnalyticUnitChart (fixedSN.XP i s) := by
  intro i
  cases i with
  | zero => exact point (pX 0 s)
  | succ m => exact pull (spherePow (m + 1) s.unop) (sphXHomeo m s)

private theorem sphere_law (i k : ℕ) (s : SimplexCategoryᵒᵖ) {x y : fixedSN.XP i s}
    (h : pX i s y = mLabU (powMonoidHom k) i s (pX i s x)) :
    (sphere s i).homeo y = power k ((sphere s i).homeo x) := by
  cases i with
  | zero => exact point_law (pX 0 s) k x y
  | succ m =>
    change (spherePow (m + 1) s.unop).homeo (sphXHomeo m s y) =
      power k ((spherePow (m + 1) s.unop).homeo (sphXHomeo m s x))
    rw [← pX_eq, ← pX_eq, h]
    exact spherePow_law (m + 1) k s.unop (pX (m + 1) s x)

private def normHomeo (m : ℕ) :
    fixedSN.GP (m + 1) ≃ₜ Equiv.Perm (Fin (m + 1)) × (Fin (m + 1) → ℂˣ) :=
  let e : fixedSN.GP (m + 1) ≃ₜ NC m :=
    { toEquiv := (normCEquiv m).toEquiv
      continuous_toFun := continuous_normCEquiv m
      continuous_invFun := continuous_normCEquiv_symm m }
  let q : NC m ≃ₜ (Fin (m + 1) → ℂˣ) × Equiv.Perm (Fin (m + 1)) :=
    { toEquiv := SemidirectProduct.equivProd
      continuous_toFun := continuous_tsCoord _
      continuous_invFun := (continuous_ts_iff _ _).2 ⟨continuous_fst, continuous_snd⟩ }
  e.trans (q.trans (Homeomorph.prodComm _ _))

private def normalizerZero : (fixedSN.GP 0) ≃ PUnit.{1} := by
  haveI : Subsingleton (fixedSN.GP 0) := BlockPres.subsingleton_GP_zero (P := fixedSN)
  exact
    { toFun := fun _ ↦ PUnit.unit
      invFun := fun _ ↦ 1
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

private def normalizer : (i : ℕ) → AnalyticUnitChart (fixedSN.GP i) := by
  intro i
  cases i with
  | zero => exact point normalizerZero
  | succ m => exact pull (labelled (Equiv.Perm (Fin (m + 1))) (Fin (m + 1))) (normHomeo m)

private theorem normalizer_law (i k : ℕ) {x y : fixedSN.GP i}
    (h : pG i y = normalizerMap (powMonoidHom k) (pG i x)) :
    (normalizer i).homeo y = power k ((normalizer i).homeo x) := by
  cases i with
  | zero => exact point_law normalizerZero k x y
  | succ m =>
    change (⟨(pG (m + 1) y).right, (pG (m + 1) y).left⟩ :
      Carr (Equiv.Perm (Fin (m + 1))) (fun _ ↦ Fin (m + 1))) =
      power k ⟨(pG (m + 1) x).right, (pG (m + 1) x).left⟩
    rw [h] <;> rfl

variable {n : ℕ}

private def comparisonChart (J : Fin n → ℕ) : AnalyticUnitChart (KHsn J) :=
  pi fun c ↦ normalizer (muI J (compEnum n c).1)

private def arrowsChart (J : Fin n → ℕ) : AnalyticUnitChart (Pt (fixedSN.KI J).hom) :=
  pull (prod (pi fun t ↦ normalizer (J t)) (comparisonChart J)) (kiPt J)

private theorem arrows_law (J : Fin n → ℕ) (k : ℕ) {x y : Pt (fixedSN.KI J).hom}
    (h : pK J y = kLabU (powMonoidHom k) J (pK J x)) :
    (arrowsChart J).homeo y = power k ((arrowsChart J).homeo x) := by
  refine prod_law (pi fun t ↦ normalizer (J t)) (comparisonChart J) k
    (x := kiPt J x) (y := kiPt J y) (pi_law _ k fun t ↦ ?_) (pi_law _ k fun c ↦ ?_)
  · apply normalizer_law
    exact congrArg (fun z ↦ z.1 t) h
  · apply normalizer_law
    exact congrArg (fun z ↦ z.2 c) h

/-- The sphere labels, comparison labels, and one arrow-label family per outer nerve slot. -/
def nerve (J : Fin n → ℕ) (T : Finset (Fin n)) (s : SimplexCategoryᵒᵖ) :
    AnalyticUnitChart ((topDiag (anAct J T)).obj s) :=
  prod
    (pull (prod (pi fun j ↦ sphere s (J (sEnum T j))) (comparisonChart J))
      (oisPtHomeo J T s))
    (pi fun _ : Fin s.unop.len ↦ arrowsChart J)

/-- The literal Adams endomorphism fixes every label and powers its unit coordinates. -/
theorem nerve_law (J : Fin n → ℕ) (T : Finset (Fin n)) (s : SimplexCategoryᵒᵖ)
    (k : ℕ) (hk : 0 < k) (x : (topDiag (anAct J T)).obj s) :
    (nerve J T s).homeo ((psiAnTop k hk J T).app s x) =
      power k ((nerve J T s).homeo x) := by
  let y := (psiAnTop k hk J T).app s x
  let sphereChart : AnalyticUnitChart (∀ j : Fin T.card, fixedSN.XP (J (sEnum T j)) s) :=
    pi fun j ↦ sphere s (J (sEnum T j))
  refine prod_law (pull (prod sphereChart (comparisonChart J)) (oisPtHomeo J T s))
    (pi fun _ : Fin s.unop.len ↦ arrowsChart J) k (x := x) (y := y) ?_ ?_
  · refine prod_law sphereChart (comparisonChart J) k
      (x := oisPtHomeo J T s x.1) (y := oisPtHomeo J T s y.1)
      (pi_law _ k fun j ↦ ?_) (pi_law _ k fun c ↦ ?_)
    · exact sphere_law _ _ _ (psiAnTop_xcoord k hk J T s x j)
    · apply normalizer_law
      exact congrFun (psiAnTop_hcoord k hk J T s x) c
  · exact pi_law _ k fun a ↦ arrows_law J k (psiAnTop_kcoord k hk J T s x a)

/-- The dimension of the product of units at a fixed label. -/
def dimension (D : AnalyticUnitChart X) (l : D.Label) : ℕ :=
  Nat.card (D.Slot l)

private def indexEquiv (D : AnalyticUnitChart X) (l : D.Label) :
    D.Slot l ≃ Fin (D.dimension l) := by
  letI := D.finiteSlot l
  exact Finite.equivFin _

private def finFibre (D : AnalyticUnitChart X) (l : D.Label) :
    (D.Slot l → ℂˣ) ≃ₜ (Fin (D.dimension l) → ℂˣ) :=
  let e := indexEquiv D l
  { toEquiv :=
      { toFun := fun z ↦ z ∘ e.symm
        invFun := fun z ↦ z ∘ e
        left_inv := fun z ↦ funext fun j ↦ congrArg z (e.symm_apply_apply j)
        right_inv := fun z ↦ funext fun j ↦ congrArg z (e.apply_symm_apply j) }
    continuous_toFun := Pi.continuous_precomp e.symm
    continuous_invFun := Pi.continuous_precomp e }

private def reindexHomeo (D : AnalyticUnitChart X) :
    Carr D.Label D.Slot ≃ₜ Carr D.Label (fun l ↦ Fin (D.dimension l)) := by
  let F (l : D.Label) := finFibre D l
  exact
    { toEquiv := Equiv.sigmaCongrRight fun l ↦ (F l).toEquiv
      continuous_toFun := continuous_sigma fun l ↦
        continuous_sigmaMk.comp (F l).continuous
      continuous_invFun := continuous_sigma fun l ↦
        continuous_sigmaMk.comp (F l).symm.continuous }

/-- Reindex only the unit coordinates, leaving each original label unchanged. -/
def finHomeo (D : AnalyticUnitChart X) : X ≃ₜ Σ l, Fin (D.dimension l) → ℂˣ :=
  D.homeo.trans (reindexHomeo D)

/-- Coordinate reindexing commutes with the unchanged component power map. -/
theorem fin_law (D : AnalyticUnitChart X) (k : ℕ) {x y : X}
    (h : D.homeo y = power k (D.homeo x)) :
    D.finHomeo y = power k (D.finHomeo x) := by
  change reindexHomeo D (D.homeo y) = power k (reindexHomeo D (D.homeo x))
  rw [h] <;> rfl

/-- The continuous endomorphism whose restriction to a label is the literal product power. -/
def finPower (D : AnalyticUnitChart X) (k : ℕ) :
    TopCat.of (Σ l, Fin (D.dimension l) → ℂˣ) ⟶
      TopCat.of (Σ l, Fin (D.dimension l) → ℂˣ) :=
  TopCat.ofHom ⟨power k, continuous_sigma fun l ↦ continuous_sigmaMk.comp
    (continuous_pi fun i ↦ (continuous_pow k).comp (continuous_apply i))⟩

end AnalyticUnitChart

end StableAdams.SectionedFibrationClassification.CBar
