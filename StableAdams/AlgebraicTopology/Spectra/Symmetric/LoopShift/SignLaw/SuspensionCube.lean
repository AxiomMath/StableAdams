module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.SignCancellation
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.SecondTransition
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.LeftStructureMap
import Std.Internal.Order.Automation

@[expose] public section

/-!
# The transition cube is the retained suspension cube
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory

open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk

/-- **The simplicial structure map of `U Z` is the circle structure map.** -/
lemma struct_eq (Z : SymmetricSpectrum) (n : ℕ) :
    (forgetSeq.obj Z).structSimplicial n =
      (β_ _ _).hom ≫ (SSet.S1.quotient ▷ ((evSpectrum n).obj Z).right) ≫
        PointedSSet.smashProj C ((evSpectrum n).obj Z) ≫ (circStruct Z n).right := by
  ext d ⟨e, a⟩
  have hq : circleIsoSSet.inv.app d (CircleQuotient.quot.app d a) = SSet.S1.quotient.app d a :=
    congrArg (fun f => f.app d a) quot_circleIsoSSet_inv
  change (seqStructure Z n).right.app d (PointedSSet.smashMk ((toSmashPowOne C).right.app d
      (circleIsoSSet.inv.app d (CircleQuotient.quot.app d a))) e) =
    (seqStructure Z n).right.app d (PointedSSet.smashMk ((toSmashPowOne C).right.app d
      (SSet.S1.quotient.app d a)) e)
  rw [hq]

/-- The simplicial evaluation `Map_*(C, Y) × Δ[1] ⟶ Y`, `(φ, b) ↦ φ([b])`. -/
def ev1 (Y : PointedSSet.{0}) : ((ihom C).obj Y).right ⊗ (Δ[1] : SSet.{0}) ⟶ Y.right :=
  (((ihom C).obj Y).right ◁ SSet.S1.quotient) ≫ evS C Y

/-- `A × (Δ[1] × Δ[1]) ⟶ (A × Δ[1]) × Δ[1]`, `(x, a, b) ↦ ((x, b), a)`. -/
def shuf (A : SSet.{0}) : A ⊗ TwistCube.D2 ⟶ (A ⊗ (Δ[1] : SSet.{0})) ⊗ (Δ[1] : SSet.{0}) :=
  (A ◁ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom) ≫ (α_ A Δ[1] Δ[1]).inv

/-- The simplicial map `Y × Δ[1] ⟶ X`, `(y, a) ↦ s([a] ∧ y)` (the shape of `structSimplicial`). -/
def psiS {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) : Y.right ⊗ (Δ[1] : SSet.{0}) ⟶ X.right :=
  (β_ _ _).hom ≫ (SSet.S1.quotient ▷ Y.right) ≫ PointedSSet.smashProj C Y ≫ s.right

/-- Generic: the evaluation of `uGen`. -/
lemma uGen_ev (Y X : PointedSSet.{0}) (s : C ⊗ Y ⟶ X) :
    ((C ⊗ C) ◁ TowerTwist.uGen C Y X s) ≫ (ihom.ev (C ⊗ C)).app X =
      (α_ C C _).hom ≫ (C ◁ (ihom.ev C).app Y) ≫ s := by
  rw [← uncurry_eq, TowerTwist.uGen, uncurry_curry]

/-- **The two-loop evaluation of `uGen`** (generic in `Y`, `X`, `s`). -/
lemma uGen_ev2 (Y X : PointedSSet.{0}) (s : C ⊗ Y ⟶ X) :
    ((TowerTwist.uGen C Y X s).right ▷ TwistCube.D2) ≫ TwistCube.ev2 X =
      shuf _ ≫ (ev1 Y ▷ (Δ[1] : SSet.{0})) ≫ psiS s := by
  ext d ⟨f, a, b⟩
  change ((ihom.ev (C ⊗ C)).app X).right.app d (PointedSSet.smashMk (PointedSSet.smashMk
      (SSet.S1.quotient.app d a) (SSet.S1.quotient.app d b)) ((TowerTwist.uGen C Y X s).right.app d f)) =
    s.right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a)
      (((ihom.ev C).app Y).right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d b) f)))
  exact congrArg (fun φ => φ.right.app d (PointedSSet.smashMk (PointedSSet.smashMk
    (SSet.S1.quotient.app d a) (SSet.S1.quotient.app d b)) f)) (uGen_ev Y X s)

open CartesianMonoidalCategory in
lemma shuf_fst_fst (A : SSet.{0}) : shuf A ≫ fst _ _ ≫ fst _ _ = fst _ _ := by
  simp [shuf]

open CartesianMonoidalCategory in
lemma shuf_fst_snd (A : SSet.{0}) : shuf A ≫ fst _ _ ≫ snd _ _ = snd _ _ ≫ snd _ _ := by
  simp [shuf]

open CartesianMonoidalCategory in
lemma shuf_snd (A : SSet.{0}) : shuf A ≫ snd _ _ = snd _ _ ≫ fst _ _ := by
  simp [shuf]

open ProdSimplex in
/-- **The realized shuffle.** -/
lemma shuf_coord (A : SSet.{0}) (x : |A|) (a b : |(Δ[1] : SSet.{0})|) :
    SSet.toTop.map (shuf A) ((coordEquiv A TwistCube.D2).symm (x, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (a, b))) =
      (coordEquiv (A ⊗ (Δ[1] : SSet.{0})) Δ[1]).symm ((coordEquiv A Δ[1]).symm (x, b), a) := by
  have hw := (coordEquiv A TwistCube.D2).apply_symm_apply (x, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (a, b))
  rw [coordEquiv_apply] at hw
  simp only [ProdSimplex.coord, Prod.mk.injEq] at hw
  have hab := (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).apply_symm_apply (a, b)
  rw [coordEquiv_apply] at hab
  simp only [ProdSimplex.coord, Prod.mk.injEq] at hab
  rw [Equiv.eq_symm_apply, coordEquiv_apply]
  simp only [ProdSimplex.coord, Prod.mk.injEq]
  constructor
  · rw [Equiv.eq_symm_apply, coordEquiv_apply]
    simp only [ProdSimplex.coord, Prod.mk.injEq]
    constructor
    · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, shuf_fst_fst]
      exact hw.1
    · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, shuf_fst_snd, Functor.map_comp, ConcreteCategory.comp_apply, hw.2]
      exact hab.2
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, shuf_snd, Functor.map_comp,
      ConcreteCategory.comp_apply, hw.2]
    exact hab.1

open ProdSimplex in
/-- The realized evaluation `|Map_*(C, Y)| × I → |Y|`, `(w, b) ↦ |ev1|(w, ι b)`. -/
def rEv1 (Y : PointedSSet.{0}) : C(|((ihom C).obj Y).right| × I, |Y.right|) :=
  ⟨fun p => SSet.toTop.map (ev1 Y) ((productHomeoOfCompact _ _).symm (p.1, TwistCube.ι p.2)),
    (SSet.toTop.map (ev1 Y)).hom.continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
      (continuous_fst.prodMk (TwistCube.ι.continuous.comp continuous_snd)))⟩

open ProdSimplex in
lemma rEv1_apply (Y : PointedSSet.{0}) (w : |((ihom C).obj Y).right|) (b : I) :
    rEv1 Y (w, b) = SSet.toTop.map (ev1 Y) ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι b)) := rfl

open ProdSimplex in
/-- The realized structure-shape map `|Y| × I → |X|`, `(y, a) ↦ |psiS s|(y, ι a)`. -/
def rPsi {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) : C(|Y.right| × I, |X.right|) :=
  ⟨fun p => SSet.toTop.map (psiS s) ((productHomeoOfCompact _ _).symm (p.1, TwistCube.ι p.2)),
    (SSet.toTop.map (psiS s)).hom.continuous.comp ((productHomeoOfCompact _ _).symm.continuous.comp
      (continuous_fst.prodMk (TwistCube.ι.continuous.comp continuous_snd)))⟩

open ProdSimplex in
lemma rPsi_apply {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (y : |Y.right|) (a : I) :
    rPsi s (y, a) = SSet.toTop.map (psiS s) ((coordEquiv _ (Δ[1] : SSet.{0})).symm (y, TwistCube.ι a)) := rfl

open ProdSimplex in
/-- **The realized two-loop evaluation of `uGen`.** -/
theorem rEv2_uGen (Y X : PointedSSet.{0}) (s : C ⊗ Y ⟶ X) (w : |((ihom C).obj Y).right|) (a b : I) :
    TwistCube.rEv2 X (SSet.toTop.map (TowerTwist.uGen C Y X s).right w, (a, b)) = rPsi s (rEv1 Y (w, b), a) := by
  rw [TwistCube.rEv2_apply, rPsi_apply, rEv1_apply]
  have e1 : ((SSet.toTop.map (TowerTwist.uGen C Y X s).right w,
      (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (TwistCube.ι a, TwistCube.ι b)) : _ × _) =
      Prod.map (SSet.toTop.map (TowerTwist.uGen C Y X s).right) (SSet.toTop.map (𝟙 _))
        (w, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (TwistCube.ι a, TwistCube.ι b)) := by simp
  have e2 : (((SSet.toTop.map (ev1 Y) ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι b))),
      TwistCube.ι a) : _ × _) =
      Prod.map (SSet.toTop.map (ev1 Y)) (SSet.toTop.map (𝟙 _))
        ((coordEquiv _ (Δ[1] : SSet.{0})).symm (w, TwistCube.ι b), TwistCube.ι a) := by simp
  rw [e1, e2, coordEquiv_symm_naturality, coordEquiv_symm_naturality, ← shuf_coord,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, tensorHom_id, tensorHom_id,
    uGen_ev2]

/-! ### Boundary behaviour -/

lemma ev1_base_map (Y : PointedSSet.{0}) :
    (((ihom C).obj Y).hom ▷ (Δ[1] : SSet.{0})) ≫ ev1 Y = PtSSet.toStdZero _ ≫ Y.hom := by
  ext n ⟨φ, b⟩
  change ((ihom.ev C).app Y).right.app n (PointedSSet.smashMk (SSet.S1.quotient.app n b)
    (((ihom C).obj Y).hom.app n φ)) = Y.hom.app n _
  rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashMk_point_right]
  exact PointedSSet.app_point ((ihom.ev C).app Y) n

lemma ev1_vertex (Y : PointedSSet.{0}) (i : Fin 2) :
    (((ihom C).obj Y).right ◁ CircleQuotient.vertex i) ≫ ev1 Y = PtSSet.toStdZero _ ≫ Y.hom := by
  ext n ⟨φ, b⟩
  change ((ihom.ev C).app Y).right.app n (PointedSSet.smashMk
    (SSet.S1.quotient.app n ((CircleQuotient.vertex i).app n b)) φ) = Y.hom.app n _
  rw [TwistCube.quot_vertex, PointedSSet.hom_app, PointedSSet.smashMk_point_left]
  exact PointedSSet.app_point ((ihom.ev C).app Y) n

lemma psiS_base_map {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) :
    (Y.hom ▷ (Δ[1] : SSet.{0})) ≫ psiS s = PtSSet.toStdZero _ ≫ X.hom := by
  ext n ⟨y, a⟩
  change s.right.app n (PointedSSet.smashMk (SSet.S1.quotient.app n a) (Y.hom.app n y)) = X.hom.app n _
  rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashMk_point_right]
  exact PointedSSet.app_point s n

lemma psiS_vertex {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (i : Fin 2) :
    (Y.right ◁ CircleQuotient.vertex i) ≫ psiS s = PtSSet.toStdZero _ ≫ X.hom := by
  ext n ⟨y, a⟩
  change s.right.app n (PointedSSet.smashMk (SSet.S1.quotient.app n ((CircleQuotient.vertex i).app n a)) y) =
    X.hom.app n _
  rw [TwistCube.quot_vertex, PointedSSet.hom_app, PointedSSet.smashMk_point_left]
  exact PointedSSet.app_point s n

open ProdSimplex TwistCube in
lemma rEv1_base (Y : PointedSSet.{0}) (b : I) : rEv1 Y (rbase ((ihom C).obj Y), b) = rbase Y := by
  rw [rEv1_apply]
  have e : ((rbase ((ihom C).obj Y), ι b) : _ × _) =
      Prod.map (SSet.toTop.map ((ihom C).obj Y).hom) (SSet.toTop.map (𝟙 _)) (w0, ι b) := by simp
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    tensorHom_id, ev1_base_map, toStdZero_rbase]

open ProdSimplex TwistCube in
lemma rEv1_end (Y : PointedSSet.{0}) (w : |((ihom C).obj Y).right|) {b : I} (hb : b = 0 ∨ b = 1) :
    rEv1 Y (w, b) = rbase Y := by
  have key : ∀ i : Fin 2, SSet.toTop.map (ev1 Y) ((coordEquiv _ (Δ[1] : SSet.{0})).symm
      (w, SSet.toTop.map (CircleQuotient.vertex i) w0)) = rbase Y := fun i => by
    have e : ((w, SSet.toTop.map (CircleQuotient.vertex i) w0) : _ × _) =
        Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (CircleQuotient.vertex i)) (w, w0) := by simp
    rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      id_tensorHom, ev1_vertex, toStdZero_rbase]
  rw [rEv1_apply]
  rcases hb with rfl | rfl
  · rw [ι_zero]; exact key 1
  · rw [ι_one]; exact key 0

open ProdSimplex TwistCube in
lemma rPsi_base {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (a : I) : rPsi s (rbase Y, a) = rbase X := by
  rw [rPsi_apply]
  have e : ((rbase Y, ι a) : _ × _) =
      Prod.map (SSet.toTop.map Y.hom) (SSet.toTop.map (𝟙 _)) (w0, ι a) := by simp
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    tensorHom_id, psiS_base_map, toStdZero_rbase]

open ProdSimplex TwistCube in
lemma rPsi_end {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (y : |Y.right|) {a : I} (ha : a = 0 ∨ a = 1) :
    rPsi s (y, a) = rbase X := by
  have key : ∀ i : Fin 2, SSet.toTop.map (psiS s) ((coordEquiv _ (Δ[1] : SSet.{0})).symm
      (y, SSet.toTop.map (CircleQuotient.vertex i) w0)) = rbase X := fun i => by
    have e : ((y, SSet.toTop.map (CircleQuotient.vertex i) w0) : _ × _) =
        Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (CircleQuotient.vertex i)) (y, w0) := by simp
    rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      id_tensorHom, psiS_vertex, toStdZero_rbase]
  rw [rPsi_apply]
  rcases ha with rfl | rfl
  · rw [ι_zero]; exact key 1
  · rw [ι_one]; exact key 0

/-- `rPsi` of a composite. -/
lemma rPsi_comp {Y X X' : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (c : X ⟶ X') (v : |Y.right| × I) :
    rPsi (s ≫ c) v = SSet.toTop.map c.right (rPsi s v) := by
  have h : psiS (s ≫ c) = psiS s ≫ c.right := by
    simp only [psiS, Under.comp_right, Category.assoc]
  change SSet.toTop.map (psiS (s ≫ c)) _ = SSet.toTop.map c.right (SSet.toTop.map (psiS s) _)
  rw [h, Functor.map_comp, ConcreteCategory.comp_apply]

/-! ### Loop suspension along a structure-shaped map -/

section SLoop

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B}

/-- The loop shift along `g : A × I → B` (killing `{a₀} × I` and `A × ∂I`): `y ↦ g(q(init y), y_last)`. -/
def sLoop (g : ContinuousMap (A × I) B) (hb : ∀ t, g (a₀, t) = b₀) (he : ∀ a t, (t = 0 ∨ t = 1) → g (a, t) = b₀)
    {r : ℕ} (q : Ω^ (Fin r) A a₀) : Ω^ (Fin (r + 1)) B b₀ :=
  ⟨⟨fun y => g (q (Fin.init y), y (Fin.last r)),
    g.continuous.comp ((q.1.continuous.comp
      (continuous_pi fun j => continuous_apply (Fin.castSucc j))).prodMk (continuous_apply (Fin.last r)))⟩,
    fun y hy => by
      obtain ⟨j, hj⟩ := hy
      change g (q (Fin.init y), y (Fin.last r)) = b₀
      by_cases hl : j = Fin.last r
      · subst hl
        exact he _ _ hj
      · obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hl
        rw [GenLoop.boundary q (Fin.init y) ⟨j', hj⟩]
        exact hb _⟩

lemma sLoop_apply (g : ContinuousMap (A × I) B) (hb : ∀ t, g (a₀, t) = b₀)
    (he : ∀ a t, (t = 0 ∨ t = 1) → g (a, t) = b₀) {r : ℕ} (q : Ω^ (Fin r) A a₀) (y : I^(Fin (r + 1))) :
    sLoop g hb he q y = g (q (Fin.init y), y (Fin.last r)) := rfl

/-- Postcomposition. -/
lemma sLoop_comp {B' : Type} [TopologicalSpace B'] {b₀' : B'} (g : ContinuousMap (A × I) B) (hb : ∀ t, g (a₀, t) = b₀)
    (he : ∀ a t, (t = 0 ∨ t = 1) → g (a, t) = b₀) (k : ContinuousMap B B') (hk : k b₀ = b₀')
    (g' : ContinuousMap (A × I) B') (hb' : ∀ t, g' (a₀, t) = b₀') (he' : ∀ a t, (t = 0 ∨ t = 1) → g' (a, t) = b₀')
    (hg : ∀ v, g' v = k (g v)) {r : ℕ} (q : Ω^ (Fin r) A a₀) :
    sLoop g' hb' he' q = basedLoopMap k hk (sLoop g hb he q) := by
  apply Subtype.ext
  ext y
  exact hg _

/-- Reversal of an old coordinate commutes with the loop shift. -/
lemma sLoop_symmAt (g : ContinuousMap (A × I) B) (hb : ∀ t, g (a₀, t) = b₀)
    (he : ∀ a t, (t = 0 ∨ t = 1) → g (a, t) = b₀) {r : ℕ} (q : Ω^ (Fin r) A a₀) (j : Fin r) :
    GenLoop.symmAt (Fin.castSucc j) (sLoop g hb he q) = sLoop g hb he (GenLoop.symmAt j q) := by
  apply Subtype.ext
  ext y
  change g (q (Fin.init fun k => if k = Fin.castSucc j then unitInterval.symm (y (Fin.castSucc j)) else y k),
      (if Fin.last r = Fin.castSucc j then unitInterval.symm (y (Fin.castSucc j)) else y (Fin.last r))) =
    g ((fun t => q fun k => if k = j then unitInterval.symm (t j) else t k) (Fin.init y), y (Fin.last r))
  simp only [(Fin.castSucc_lt_last j).ne', ↓reduceIte]
  congr 3
  funext k
  simp only [Fin.init, Fin.castSucc_inj]

end SLoop

/-! ### The transition cube -/

open TwistCube TwistSign in
/-- **The two-loop cube of `uGen` is the swap of two loop shifts** (generic in `Y`, `X`, `s`). -/
theorem cube2L_uGen (Y X : PointedSSet.{0}) (s : C ⊗ Y ⟶ X) {r : ℕ}
    (p : Ω^ (Fin r) (|((ihom C).obj Y).right|) (rbase _)) :
    cube2L X (basedLoopMap (SSet.toTop.map (TowerTwist.uGen C Y X s).right).hom (rbase_map _) p) =
      GenLoop.congr _ (swL r) (sLoop (rPsi s) (rPsi_base s) (fun y _ ht => rPsi_end s y ht)
        (sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) p)) := by
  apply Subtype.ext
  ext y
  change rEv2 X (SSet.toTop.map (TowerTwist.uGen C Y X s).right (p (fun j => y (Fin.castSucc (Fin.castSucc j)))),
      (y (Fin.castSucc (Fin.last r)), y (Fin.last (r + 1)))) =
    rPsi s (rEv1 Y (p (Fin.init (Fin.init fun i => y (swL r i))), (Fin.init fun i => y (swL r i)) (Fin.last r)),
      (fun i => y (swL r i)) (Fin.last (r + 1)))
  have hj : (Fin.init (Fin.init fun i => y (swL r i))) = fun j => y (Fin.castSucc (Fin.castSucc j)) :=
    funext fun j => congrArg y (swL_cc j)
  rw [rEv2_uGen, hj]
  simp only [Fin.init, swL, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- A relabelling `Z_a ⟶ Z_b` in the `evSpectrum` coordinates. -/
def evMap (Z : SymmetricSpectrum) {a b : ℕ} (e : 𝔪 a ⟶ 𝔪 b) : (evSpectrum a).obj Z ⟶ (evSpectrum b).obj Z :=
  Z.X.functor.map e

/-- `σ1` is the circle structure map followed by the inverse ordered identification. -/
lemma sigma1_inv (m : ℕ) (Z : SymmetricSpectrum) :
    σ1 Z m = circStruct Z m ≫ evMap Z (FiniteBijection.isoMk (finCongr (Nat.add_comm 1 m))).inv :=
  (Iso.eq_comp_inv (Z.X.functor.mapIso (FiniteBijection.isoMk (finCongr (Nat.add_comm 1 m))))).mpr
    (SigmaSeq.sigma1_circ m Z)

open TwistCube in
/-- Postcomposition of based loops. -/
lemma blm_comp {L₁ L₂ L₃ : PointedSSet.{0}} (g₁ : L₁ ⟶ L₂) (g₂ : L₂ ⟶ L₃) {N : Type}
    (p : Ω^ N (|L₁.right|) (rbase L₁)) :
    basedLoopMap (SSet.toTop.map g₂.right).hom (rbase_map g₂)
        (basedLoopMap (SSet.toTop.map g₁.right).hom (rbase_map g₁) p) =
      basedLoopMap (SSet.toTop.map (g₁ ≫ g₂).right).hom (rbase_map _) p := by
  apply Subtype.ext
  ext y
  change _ = SSet.toTop.map (g₁ ≫ g₂).right (p y)
  rw [Under.comp_right, Functor.map_comp]
  rfl

open TwistCube in
lemma blm_congr {L L' : PointedSSet.{0}} {f g : L ⟶ L'} (h : f = g) {N : Type}
    (p : Ω^ N (|L.right|) (rbase L)) :
    basedLoopMap (SSet.toTop.map f.right).hom (rbase_map f) p =
      basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) p := by
  subst h
  rfl

open ProdSimplex TwistCube in
/-- `rPsi` of the circle structure map is the realized structure map of `forgetSeq.obj Z`. -/
lemma rPsi_circ (Z : SymmetricSpectrum) (m : ℕ) (v : |((evSpectrum m).obj Z).right| × I) :
    rPsi (circStruct Z m) v = (forgetSeq.obj Z).realStruct m v := by
  obtain ⟨y, a⟩ := v
  change SSet.toTop.map (psiS (circStruct Z m)) ((productHomeoOfCompact _ _).symm (y, ι a)) =
    SSet.toTop.map ((forgetSeq.obj Z).structSimplicial m) ((productHomeoOfCompact _ _).symm (y, ι a))
  rw [struct_eq]
  rfl

end StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube
