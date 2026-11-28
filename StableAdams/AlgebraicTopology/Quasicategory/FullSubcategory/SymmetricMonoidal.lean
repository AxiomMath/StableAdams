module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.SymmetricMonoidal
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Core
public import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Restriction
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.Product
import StableAdams.AlgebraicTopology.Quasicategory.FullSubcategory.CocartesianFibration
import StableAdams.AlgebraicTopology.Quasicategory.Core.Relative.LeftFibration
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.KanFiberContraction
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification PrefixSlice CTest
open StableAdams.PicardGammaSpace.FullRestriction

namespace StableAdams.PicardGammaSpace.FullMonoidal

noncomputable section
universe u

def fiberPredicate {E B : SSet.{u}} (p : E ⟶ B)
    (P : E _⦋0⦌ → Prop) (b : B _⦋0⦌)
    (x : (CoCart.fib p b : SSet.{u}) _⦋0⦌) : Prop := P x.1

def fiberIso {E B : SSet.{u}} (p : E ⟶ B)
    (P : E _⦋0⦌ → Prop) (b : B _⦋0⦌) :
    (CoCart.fib ((TermFam.full P).ι ≫ p) b : SSet.{u}) ≅
      (TermFam.full (fiberPredicate p P b) : SSet.{u}) where
  hom :=
    { app U := ↾fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      naturality U V θ := by ext s; rfl }
  inv :=
    { app U := ↾fun s => ⟨⟨s.1.1, s.2⟩, s.1.2⟩
      naturality U V θ := by ext s; rfl }
  hom_inv_id := by ext U s; rfl
  inv_hom_id := by ext U s; rfl

@[reassoc (attr := simp)]
theorem fiberIso_ι {E B : SSet.{u}} (p : E ⟶ B)
    (P : E _⦋0⦌ → Prop) (b : B _⦋0⦌) :
    (fiberIso p P b).hom ≫ (TermFam.full (fiberPredicate p P b)).ι ≫
      (CoCart.fib p b).ι =
    (CoCart.fib ((TermFam.full P).ι ≫ p) b).ι ≫ (TermFam.full P).ι := by
  ext U s
  rfl

@[reassoc (attr := simp)]
theorem fiberIso_inv_ι {E B : SSet.{u}} (p : E ⟶ B)
    (P : E _⦋0⦌ → Prop) (b : B _⦋0⦌) :
    (fiberIso p P b).inv ≫ (CoCart.fib ((TermFam.full P).ι ≫ p) b).ι ≫
      (TermFam.full P).ι =
    (TermFam.full (fiberPredicate p P b)).ι ≫ (CoCart.fib p b).ι := by
  ext U s
  rfl

private theorem interval_vertices (j : (Δ[1] : SSet.{u}) _⦋0⦌) :
    ∃ i : Fin 2, SSet.yonedaEquiv
      (SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) = j := by
  refine ⟨j 0, ?_⟩
  rw [SSet.yonedaEquiv_map]
  apply SSet.stdSimplex.objEquiv.injective
  rw [Equiv.apply_symm_apply]
  ext i : 3
  obtain rfl := Fin.fin_one_eq_zero i
  rfl

def fullCylinder {K E : SSet.{u}} (P : E _⦋0⦌ → Prop)
    (h : K ⊗ Δ[1] ⟶ E)
    (h0 : ∀ x : K _⦋0⦌, P ((CoCart.vI K 0 ≫ h).app _ x))
    (h1 : ∀ x : K _⦋0⦌, P ((CoCart.vI K 1 ≫ h).app _ x)) :
    K ⊗ Δ[1] ⟶ (TermFam.full P : SSet.{u}) :=
  liftFull h P (by
    rintro ⟨x, j⟩
    obtain ⟨i, rfl⟩ := interval_vertices j
    fin_cases i
    · exact h0 x
    · exact h1 x)

@[reassoc (attr := simp)]
theorem fullCylinder_ι {K E : SSet.{u}} (P : E _⦋0⦌ → Prop)
    (h : K ⊗ Δ[1] ⟶ E)
    (h0 : ∀ x : K _⦋0⦌, P ((CoCart.vI K 0 ≫ h).app _ x))
    (h1 : ∀ x : K _⦋0⦌, P ((CoCart.vI K 1 ≫ h).app _ x)) :
    fullCylinder P h h0 h1 ≫ (TermFam.full P).ι = h := rfl

@[reassoc]
private theorem vI_natural {K L : SSet.{u}} (f : K ⟶ L) (i : Fin 2) :
    CoCart.vI K i ≫ (f ▷ Δ[1]) = f ≫ CoCart.vI L i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [CoCart.vI]

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (P : E _⦋0⦌ → Prop)

abbrev projection := (TermFam.full P).ι ≫ p

def restrictedCylinder {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n)
    (hm : ∀ x, fiberPredicate p P (CoCart.vtx n) x →
      fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    (TermFam.full (fiberPredicate p P (CoCart.vtx n)) : SSet.{u}) ⊗ Δ[1] ⟶
      (TermFam.full P : SSet.{u}) :=
  fullCylinder P
    (((TermFam.full (fiberPredicate p P (CoCart.vtx n))).ι ▷ Δ[1]) ≫ T.h i)
    (by
      intro x
      rw [← Category.assoc, vI_natural, Category.assoc, T.h_zero]
      exact (TermFam.mem_full_zero_iff _).1 x.2)
    (by
      intro x
      rw [← Category.assoc, vI_natural, Category.assoc, T.h_one]
      exact hm x.1 ((TermFam.mem_full_zero_iff _).1 x.2))

@[reassoc (attr := simp)]
theorem restrictedCylinder_ι {n : ℕ} (T : CoCart.SegalTransport p n) (i : Fin n)
    (hm : ∀ x, fiberPredicate p P (CoCart.vtx n) x →
      fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    restrictedCylinder p P T i hm ≫ (TermFam.full P).ι =
      (((TermFam.full (fiberPredicate p P (CoCart.vtx n))).ι ▷ Δ[1]) ≫ T.h i) := rfl

def restrictedSegalTransport {n : ℕ} (T : CoCart.SegalTransport p n)
    (hm : ∀ i x, fiberPredicate p P (CoCart.vtx n) x →
      fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    CoCart.SegalTransport (projection p P) n where
  h i := ((fiberIso p P (CoCart.vtx n)).hom ▷ Δ[1]) ≫
    restrictedCylinder p P T i (hm i)
  t i := (fiberIso p P (CoCart.vtx n)).hom ≫
    fullMap (T.t i) (fiberPredicate p P (CoCart.vtx n))
      (fiberPredicate p P (CoCart.vtx 1)) (hm i) ≫
    (fiberIso p P (CoCart.vtx 1)).inv
  h_zero i := by
    rw [← cancel_mono (TermFam.full P).ι]
    simp only [Category.assoc, restrictedCylinder_ι]
    rw [vI_natural_assoc, vI_natural_assoc, T.h_zero, fiberIso_ι]
  h_one i := by
    rw [← cancel_mono (TermFam.full P).ι]
    simp only [Category.assoc, restrictedCylinder_ι, fiberIso_inv_ι]
    rw [vI_natural_assoc, vI_natural_assoc, T.h_one, fullMap_ι_assoc]
  h_over i := by
    change (((fiberIso p P (CoCart.vtx n)).hom ▷ Δ[1]) ≫
      restrictedCylinder p P T i (hm i)) ≫ (TermFam.full P).ι ≫ p = _
    simp only [Category.assoc, restrictedCylinder_ι_assoc, T.h_over, whiskerRight_snd_assoc]
  h_coCart i x := by
    apply FullTransport.isCoCartesian_restrict p P
    simp only [Category.assoc, restrictedCylinder_ι]
    let k := (fiberIso p P (CoCart.vtx n)).hom ≫
      (TermFam.full (fiberPredicate p P (CoCart.vtx n))).ι
    have hh : lift (SSet.const (SSet.yonedaEquiv x)) (𝟙 (Δ[1] : SSet.{u})) ≫
        ((fiberIso p P (CoCart.vtx n)).hom ▷ Δ[1]) ≫
        ((TermFam.full (fiberPredicate p P (CoCart.vtx n))).ι ▷ Δ[1]) =
        lift (SSet.const (SSet.yonedaEquiv (x ≫ k))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerRight_fst, lift_fst, SSet.yonedaEquiv_comp]
        rfl
      · simp
    rw [← Category.assoc] at hh
    rw [← Category.assoc, ← Category.assoc, hh]
    exact T.h_coCart i (x ≫ k)

attribute [local instance] CoreProducts.pi_quasicategory RelativeCoreSegal.fiber_quasi

theorem restrictedSegal_catEquiv [InnerFibration p] {n : ℕ}
    (T : CoCart.SegalTransport p n) (hT : JInv.IsCatEquivJ (Pi.lift T.t))
    (hSat : ∀ m x y, EqRel (CoCart.fib p (CoCart.vtx m) : SSet.{u}) x y →
      fiberPredicate p P (CoCart.vtx m) x → fiberPredicate p P (CoCart.vtx m) y)
    (hPQ : ∀ x, fiberPredicate p P (CoCart.vtx n) x ↔
      ∀ i : Fin n, fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    JInv.IsCatEquivJ (Pi.lift
      (restrictedSegalTransport p P T (fun i x hx => (hPQ x).1 hx i)).t) := by
  let : InnerFibration (projection p P) := TermFam.full_innerFibration p P
  let prodIso := Limits.Pi.mapIso fun _ : Fin n => (fiberIso p P (CoCart.vtx 1)).symm
  have H := JHomotopyEquivalence.isCatEquivJ_comp
    (JHomotopyEquivalence.isCatEquivJ_comp
      (JHomotopyEquivalence.isCatEquivJ_of_iso (fiberIso p P (CoCart.vtx n)))
      (FullProducts.fullTuple_catEquiv
        (fun _ : Fin n => (CoCart.fib p (CoCart.vtx 1) : SSet.{u}))
        (fun _ => fiberPredicate p P (CoCart.vtx 1)) T.t hT
        (fiberPredicate p P (CoCart.vtx n)) (hSat n) (fun _ => hSat 1) hPQ))
    (JHomotopyEquivalence.isCatEquivJ_of_iso prodIso)
  have he :
      ((fiberIso p P (CoCart.vtx n)).hom ≫
        (Pi.lift fun i : Fin n => fullMap (T.t i)
          (fiberPredicate p P (CoCart.vtx n)) (fiberPredicate p P (CoCart.vtx 1))
          (fun x hx => (hPQ x).1 hx i))) ≫ prodIso.hom =
      Pi.lift (restrictedSegalTransport p P T (fun i x hx => (hPQ x).1 hx i)).t := by
    apply Pi.hom_ext
    intro i
    simp only [Category.assoc, Pi.lift_comp_π, prodIso, Pi.mapIso_hom_π,
      Pi.lift_comp_π_assoc]
    rfl
  rwa [he] at H


theorem fiberPredicate_saturated [InnerFibration p]
    (hCo : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCoCartesian p e →
      P (E.δ 1 (SSet.yonedaEquiv e)) → P (E.δ 0 (SSet.yonedaEquiv e)))
    (n : ℕ) :
    ∀ x y, EqRel (CoCart.fib p (CoCart.vtx n) : SSet.{u}) x y →
      fiberPredicate p P (CoCart.vtx n) x → fiberPredicate p P (CoCart.vtx n) y := by
  let := Span.fib_quasicategory p (CoCart.vtx n)
  have h : ∀ x y : (ContrFiber.fib p (CoCart.vtx n) : SSet.{u}) _⦋0⦌,
      EqRel _ x y → P x.1 → P y.1 := by
    intro x y hxy hx
    obtain ⟨e, he⟩ := hxy
    let k : (Δ[1] : SSet.{u}) ⟶ (ContrFiber.fib p (CoCart.vtx n) : SSet.{u}) :=
      SSet.yonedaEquiv.symm e.edge
    have hk : IsCoCartesian p (k ≫ (ContrFiber.fib p (CoCart.vtx n)).ι) := by
      apply (RelativeCore.fiber_edge_iff p (CoCart.vtx n) k).2
      exact (QCat.isEquivEdge_congr e (SSet.Edge.mk' (SSet.yonedaEquiv k))
        (Equiv.apply_symm_apply SSet.yonedaEquiv e.edge).symm).1 he
    have hs : E.δ 1 (SSet.yonedaEquiv
        (k ≫ (ContrFiber.fib p (CoCart.vtx n)).ι)) = x.1 := by
      rw [SSet.yonedaEquiv_comp]
      change ((ContrFiber.fib p (CoCart.vtx n) : SSet.{u}).δ 1
        (SSet.yonedaEquiv k)).1 = x.1
      rw [show SSet.yonedaEquiv k = e.edge from Equiv.apply_symm_apply _ _]
      exact congrArg Subtype.val e.src_eq
    have ht : E.δ 0 (SSet.yonedaEquiv
        (k ≫ (ContrFiber.fib p (CoCart.vtx n)).ι)) = y.1 := by
      rw [SSet.yonedaEquiv_comp]
      change ((ContrFiber.fib p (CoCart.vtx n) : SSet.{u}).δ 0
        (SSet.yonedaEquiv k)).1 = y.1
      rw [show SSet.yonedaEquiv k = e.edge from Equiv.apply_symm_apply _ _]
      exact congrArg Subtype.val e.tgt_eq
    have H := hCo _ hk (by rwa [hs])
    rwa [ht] at H
  intro x y hxy hx
  let e := Subcomplex.eqToIso (KanFib.fib_eq p (CoCart.vtx n))
  exact h (e.hom.app _ x) (e.hom.app _ y) (CTest.eqRel_map e.hom hxy) hx

theorem full_isSymMonPresentation
    (hp : CoCart.IsCoCartesianFibration p)
    (hCo : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCoCartesian p e →
      P (E.δ 1 (SSet.yonedaEquiv e)) → P (E.δ 0 (SSet.yonedaEquiv e)))
    (hSegal : ∀ n : ℕ, ∃ T : CoCart.SegalTransport p n,
      JInv.IsCatEquivJ (Pi.lift T.t) ∧
        ∀ x, fiberPredicate p P (CoCart.vtx n) x ↔
          ∀ i : Fin n, fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    CoCart.IsSymMonPresentation (projection p P) := by
  let := hp.1
  refine ⟨FullTransport.coCartesianFibration_restrict p P hp hCo, ?_⟩
  intro n
  obtain ⟨T, hT, hPQ⟩ := hSegal n
  exact ⟨restrictedSegalTransport p P T (fun i x hx => (hPQ x).1 hx i),
    restrictedSegal_catEquiv p P T hT (fiberPredicate_saturated p P hCo) hPQ⟩

abbrev picardProjection :=
  (RelativeCore.relativeCore (projection p P)).ι ≫ projection p P

theorem generic_picard_restriction
    (hp : CoCart.IsCoCartesianFibration p)
    (hCo : ∀ e : (Δ[1] : SSet.{u}) ⟶ E, IsCoCartesian p e →
      P (E.δ 1 (SSet.yonedaEquiv e)) → P (E.δ 0 (SSet.yonedaEquiv e)))
    (hSegal : ∀ n : ℕ, ∃ T : CoCart.SegalTransport p n,
      JInv.IsCatEquivJ (Pi.lift T.t) ∧
        ∀ x, fiberPredicate p P (CoCart.vtx n) x ↔
          ∀ i : Fin n, fiberPredicate p P (CoCart.vtx 1) ((T.t i).app _ x)) :
    CoCart.IsSymMonPresentation (projection p P) ∧
      leftFibrations (picardProjection p P) ∧
      CoCart.IsSymMonPresentation (picardProjection p P) := by
  have h := full_isSymMonPresentation p P hp hCo hSegal
  exact ⟨h, RelativeCore.relativeCore_leftFibration _ h.1,
    RelativeCoreMonoidal.relativeCore_monoidal _ h⟩

section Fibers

variable [InnerFibration p]

local instance restricted_inner : InnerFibration (projection p P) :=
  TermFam.full_innerFibration p P

def picardFiberIso (n : ℕ) :
    (CoCart.fib (picardProjection p P) (CoCart.vtx n) : SSet.{u}) ≅
      (Core.core (TermFam.full (fiberPredicate p P (CoCart.vtx n)) : SSet.{u}) :
        SSet.{u}) :=
  RelativeCoreMonoidal.fiberIso (projection p P) n ≪≫
    { hom := Core.coreMap (fiberIso p P (CoCart.vtx n)).hom
      inv := Core.coreMap (fiberIso p P (CoCart.vtx n)).inv
      hom_inv_id := by rw [← CET.coreMap_comp, Iso.hom_inv_id, CET.coreMap_id]
      inv_hom_id := by rw [← CET.coreMap_comp, Iso.inv_hom_id, CET.coreMap_id] }

end Fibers

end
end StableAdams.PicardGammaSpace.FullMonoidal
