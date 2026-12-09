module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.StableIffLevelEquivalence
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic stable-group and basepoint tools

* `omegaStableIso`: for an `Ω`-spectrum the first group of the stable diagram is `π_q`;
* `homotopyMulEquiv`, `realIsoMulEquiv`, `counitMulEquiv`, `castMulEquiv`, `piDegCast`, `piLevelCast`;
* `realBase_eq_vertex`, `counit_vertex`; `suspOneEquiv : π₁(|E₀|) ≃* π₂(|E₁|)` for an `Ω`-spectrum.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero (vertex vertex_naturality)
open scoped Topology.Homotopy

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.StableTools

variable {E : Spectrum.{0}}

theorem isIso_stableDiagram_succ (hE : E.IsOmegaSpectrum) (q : ℤ) (k : ℕ) :
    IsIso ((E.stableDiagram q).map (homOfLE (Nat.le_succ k))) := by
  unfold Spectrum.stableDiagram
  erw [Functor.ofSequence_map_homOfLE_succ]
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (RelativeCategoryHammocks.bijective_suspMap hE (stableN0 q + k) (stableS0 q + k + 1))

theorem isIso_stableDiagram_zero (hE : E.IsOmegaSpectrum) (q : ℤ) (k : ℕ) :
    IsIso ((E.stableDiagram q).map (homOfLE (Nat.zero_le k))) := by
  induction k with
  | zero =>
    rw [show homOfLE (Nat.zero_le 0) = 𝟙 (0 : ℕ) from rfl, CategoryTheory.Functor.map_id]
    infer_instance
  | succ k ih =>
    have e : homOfLE (Nat.zero_le (k + 1)) = homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k) := rfl
    rw [e, Functor.map_comp]
    have := isIso_stableDiagram_succ hE q k
    infer_instance

theorem isEventuallyConstantFrom_zero (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (E.stableDiagram q).IsEventuallyConstantFrom 0 := fun j f => by
  rw [show f = homOfLE (Nat.zero_le j) from rfl]
  exact isIso_stableDiagram_zero hE q j

/-- **For an `Ω`-spectrum the first group of the stable diagram is `π_q^{seq}`.** -/
def omegaStableIso (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (E.stableDiagram q).obj 0 ≅ E.stableHomotopyGroup q :=
  @asIso _ _ _ _ (colimit.ι (E.stableDiagram q) 0)
    ((isEventuallyConstantFrom_zero hE q).isIso_ι_of_isColimit (colimit.isColimit (E.stableDiagram q)))

theorem omegaStableIso_hom (hE : E.IsOmegaSpectrum) (q : ℤ) :
    (omegaStableIso hE q).hom = colimit.ι (E.stableDiagram q) 0 := rfl

section Based

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {N : Type*}

theorem basedHomotopyGroupMap_comp (g : C(X, Y)) (h : C(Y, Z)) {x : X} {y : Y} {z : Z} (hg : g x = y) (hh : h y = z)
    (a : HomotopyGroup N X x) :
    basedHomotopyGroupMap h hh (basedHomotopyGroupMap g hg a) =
      basedHomotopyGroupMap (h.comp g) (by rw [ContinuousMap.comp_apply, hg, hh]) a := by
  induction a using Quotient.inductionOn with | h p => rfl

theorem basedHomotopyGroupMap_id_of {g : C(X, X)} (hid : ∀ t, g t = t) {x : X} (hg : g x = x)
    (a : HomotopyGroup N X x) : basedHomotopyGroupMap g hg a = a := by
  induction a using Quotient.inductionOn with | h p => ?_
  exact congrArg _ (Subtype.ext (ContinuousMap.ext fun t => hid _))

/-- **Mutually inverse based maps give an isomorphism of homotopy groups.** -/
def homotopyMulEquiv [DecidableEq N] [Nonempty N] (g : C(X, Y)) (g' : C(Y, X)) (hgg : ∀ t, g' (g t) = t)
    (hgg' : ∀ t, g (g' t) = t) {x : X} {y : Y} (hg : g x = y) :
    HomotopyGroup N X x ≃* HomotopyGroup N Y y where
  toFun := basedHomotopyGroupHom g hg
  invFun := basedHomotopyGroupHom g' (by rw [← hg, hgg])
  left_inv a := by
    change basedHomotopyGroupMap g' _ (basedHomotopyGroupMap g hg a) = a
    rw [basedHomotopyGroupMap_comp]
    exact basedHomotopyGroupMap_id_of hgg _ a
  right_inv a := by
    change basedHomotopyGroupMap g _ (basedHomotopyGroupMap g' _ a) = a
    rw [basedHomotopyGroupMap_comp]
    exact basedHomotopyGroupMap_id_of hgg' _ a
  map_mul' := map_mul _

end Based

/-- **An isomorphism of pointed simplicial sets gives isomorphic homotopy groups of realizations.** -/
def realIsoMulEquiv {A B : PtSSet.{0}} (e : A ≅ B) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj A)) (PtSSet.realBase A) ≃*
      HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj B)) (PtSSet.realBase B) :=
  homotopyMulEquiv (SSet.toTop.map (PtSSet.toSSet.map e.hom)).hom (SSet.toTop.map (PtSSet.toSSet.map e.inv)).hom
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
    (fun t => by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, e.inv_hom_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]; rfl)
    (realBase_naturality e.hom)

/-- The realization counit is an isomorphism on every `π_{n+1}` at every point. -/
def counitMulEquiv (Y : TopCat.{0}) (n : ℕ) (x : SSet.toTop.obj (TopCat.toSSet.obj Y)) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (TopCat.toSSet.obj Y)) x ≃*
      HomotopyGroup (Fin (n + 1)) Y ((sSetTopAdj.counit.app Y).hom x) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (sSetTopAdj.counit.app Y).hom rfl) (by
    have h := (KanQuillen.isWeakHomotopyEquivalence_counit Y).2 n x
    exact h)

/-- Homotopy groups along an equality of basepoints. -/
def castMulEquiv {X : Type*} [TopologicalSpace X] {x y : X} (h : x = y) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) X x ≃* HomotopyGroup (Fin (n + 1)) X y :=
  homotopyMulEquiv (ContinuousMap.id X) (ContinuousMap.id X) (fun _ => rfl) (fun _ => rfl) h

instance subsingleton_std0 : Subsingleton (stdSimplex ℝ (Fin 1)) :=
  ⟨fun a b => by
    ext i
    fin_cases i
    have ha := a.2.2; have hb := b.2.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha hb
    simp_all⟩

instance subsingleton_realStd0 : Subsingleton (SSet.toTop.obj (Δ[0] : SSet.{0})) :=
  (RealizationPiZero.stdSimplexHomeo 0).symm.injective.subsingleton

/-- The unique vertex of `Δ[0]`. -/
def x0 : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

theorem realBase_eq_vertex (X : PtSSet.{0}) :
    PtSSet.realBase X = vertex ((PtSSet.basepoint X).app _ x0) := by
  rw [vertex_naturality]
  unfold PtSSet.realBase
  congr 1
  exact Subsingleton.elim _ _

/-- **The counit at the vertex of a constant singular `0`-simplex.** -/
theorem counit_vertex (T : TopCat.{0}) (a : T) :
    (sSetTopAdj.counit.app T).hom (vertex (TopCat.toSSetObj₀Equiv.symm a)) = a := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sSetTopAdj.right_triangle_components T) (op ⦋0⦌)) (TopCat.toSSetObj₀Equiv.symm a)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app] at h
  have h2 : TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (sSetTopAdj.counit.app T)).app (op ⦋0⦌)
      ((sSetTopAdj.unit.app (TopCat.toSSet.obj T)).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm a))) = a := by
    rw [h]
    exact Equiv.apply_symm_apply _ _
  unfold vertex
  refine Eq.trans ?_ h2
  rfl

/-- Homotopy groups along an equality of degrees. -/
def piDegCast {X : Type*} [TopologicalSpace X] (x : X) {a b : ℕ} (h : a = b) :
    HomotopyGroup (Fin (a + 1)) X x ≃* HomotopyGroup (Fin (b + 1)) X x := by
  subst h; exact MulEquiv.refl _

/-- Homotopy groups along an equality of levels of a spectrum. -/
def piLevelCast (E : Spectrum.{0}) (r : ℕ) {m m' : ℕ} (h : m = m') :
    HomotopyGroup (Fin (r + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E m))) (E.rb m) ≃*
      HomotopyGroup (Fin (r + 1)) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E m'))) (E.rb m') := by
  subst h; exact MulEquiv.refl _

/-- **The level-zero suspension of an Ω-spectrum as a group isomorphism `π₁(|E₀|) ≃* π₂(|E₁|)`.** -/
def suspOneEquiv {E : Spectrum.{0}} (hE : E.IsOmegaSpectrum) :
    HomotopyGroup (Fin 1) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E 0))) (E.rb 0) ≃*
      HomotopyGroup (Fin 2) (SSet.toTop.obj (PtSSet.toSSet.obj (E.E 1))) (E.rb 1) :=
  (MulEquiv.ofBijective (basedHomotopyGroupHom (E.realAdjoint 0) (RelativeCategoryHammocks.realAdjoint_base E 0))
    (by exact (RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff (N := Fin 1) (E.realAdjoint 0)
      (RelativeCategoryHammocks.realAdjoint_base E 0)).2 ((hE 0).2 0 (E.rb 0)))).trans
    (PuncturedCellRetraction.LoopSpaceHomotopyGroupShift.loopShiftMulEquiv 0 (E.rb 1))

end StableAdams.AlgebraicPermutativeCategories.RankLocal.StableTools
