module

public import StableAdams.AlgebraicTopology.SimplicialSet.Circle.PolygonDegreeAndCollapse
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Evaluation
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.Topology.Homotopy.HomotopyGroup.FractionalLoop
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopReparametrization
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.ProperAction.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized evaluation loops of `Map_*(C_s, X)` and `Map_*(C, X)`; `d_s` and `a_s` as loop operations

For a pointed simplicial set `X`, realized basepoints `rbase` (the realization of the pointing at
`pt0`), and the angle homeomorphisms `angle : |C| ≃ₜ ℝ/ℤ` and
`polygonAngleHomeo s : |C_s| ≃ₜ ℝ/ℤ`:

* `evS_basepoint`, **`realEv_base`**, `realEv_rbase`: evaluation at the basepoint of either factor is
  the basepoint;
* `evLoop L X h`: the continuous based loop map `|Map_*(L, X)| → Ω|X|`, `z ↦ (t ↦ ev(z, h⁻¹[t]))`, with
  `circLoop X` (`L = C`, `h = angle`) and `polyLoop s X` (`L = C_s`, `h = cpolyAngle s`);
* **`polyLoop_pre_dPoly`**: `polyLoop ∘ |Map_*(d_s, X)| = (uniform s-fold loop) ∘ circLoop`;
* **`polyLoop_pre_aPoly`**: `polyLoop ∘ |Map_*(a_s, X)| = (t ↦ min(s t, 1))^* ∘ circLoop`;
* **`hgMap_polyLoop_dPoly`**, **`hgMap_polyLoop_aPoly`**: on every homotopy group, `polyLoop_* ∘ D_*` is
  the `s`-fold loop map after `circLoop_*`, and `polyLoop_* ∘ A_* = circLoop_*`;
* **`loopShift_polyLoop_dPoly`**: after the one-step loop shift to `π_{n+2}(|X|)`,
  `polyLoop_* D_* a = (polyLoop_* A_* a)^s`;
* **`dPoly_eq_aPoly_pow`**: if `A_*` is bijective and `circLoop_*` injective on `π_{n+1}`, then
  `D_* a = A_* (a^s)`, i.e. `A_*⁻¹ D_* = (·)^s`.

These are proved from the precomposition square `realEv_pre` and the
polygon geometry (`|d_s|` is multiplication by `s`, `|a_s|` the collapse
`t ↦ min(s t, 1)`): the collapse induces the identity and the uniform `s`-fold loop
induces `x ↦ x^s`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Topology unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.PolygonCircle
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

/-- The realized basepoint of a pointed simplicial set. -/
abbrev rbase (L : PointedSSet.{0}) : |L.right| := SSet.toTop.map L.hom pt0

instance compactSpace_circle : CompactSpace |PointedSSet.circle.right| :=
  angle.symm.compactSpace

instance t2Space_circle : T2Space |PointedSSet.circle.right| :=
  angle.isEmbedding.t2Space

instance compactSpace_Cpoly (s : ℕ) (hs : 0 < s) : CompactSpace |(Cpoly s hs).right| :=
  compactRealPolygon s

instance t2Space_Cpoly (s : ℕ) (hs : 0 < s) : T2Space |(Cpoly s hs).right| :=
  (polygonAngleHomeo s hs).isEmbedding.t2Space

/-- Evaluation at the basepoint is the basepoint. -/
lemma evS_basepoint (L X : PointedSSet.{0}) :
    (((ihom L).obj X).right ◁ L.hom) ≫ evS L X =
      CartesianMonoidalCategory.snd _ _ ≫ X.hom := by
  ext n ⟨φ, a⟩
  change ((ihom.ev L).app X).right.app n (PointedSSet.smashMk (L.hom.app n a) φ) = X.hom.app n a
  rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashMk_point_left]
  exact PointedSSet.app_point ((ihom.ev L).app X) n

/-- **The realized evaluation at the basepoint is the basepoint.** -/
lemma realEv_base (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (z : |((ihom L).obj X).right|) : realEv L X z (rbase L) = rbase X := by
  rw [realEv_apply]
  have e : ((z, rbase L) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map L.hom) (z, pt0) := by simp
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    id_tensorHom, evS_basepoint, Functor.map_comp, ConcreteCategory.comp_apply,
    eq_pt0 (SSet.toTop.map _ _)]

/-- **The realized evaluation loop** `|Map_*(L, X)| → Ω|X|`, `z ↦ (t ↦ ev(z, h⁻¹[t]))`, for an angle
homeomorphism `h : |L| ≃ₜ ℝ/ℤ` sending the basepoint to `0`. -/
def evLoop (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (h : |L.right| ≃ₜ Circ) (h0 : h (rbase L) = 0) :
    C(|((ihom L).obj X).right|, Path (rbase X) (rbase X)) where
  toFun z :=
    { toFun := fun t => realEv L X z (h.symm ((t : ℝ) : Circ))
      continuous_toFun := (realEv L X z).continuous.comp (h.symm.continuous.comp (by fun_prop))
      source' := by
        change realEv L X z (h.symm (((0 : ℝ) : Circ))) = rbase X
        rw [AddCircle.coe_zero, ← h0, Homeomorph.symm_apply_apply, realEv_base]
      target' := by
        change realEv L X z (h.symm (((1 : ℝ) : Circ))) = rbase X
        rw [AddCircle.coe_period, ← h0, Homeomorph.symm_apply_apply, realEv_base] }
  continuous_toFun := by
    refine Path.continuous_uncurry_iff.1 ?_
    exact continuous_eval.comp (((realEv L X).continuous.comp continuous_fst).prodMk
      (h.symm.continuous.comp (by fun_prop : Continuous fun p : _ × I => ((p.2 : ℝ) : Circ))))

lemma evLoop_apply (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (h : |L.right| ≃ₜ Circ) (h0 : h (rbase L) = 0) (z : |((ihom L).obj X).right|) (t : I) :
    evLoop L X h h0 z t = realEv L X z (h.symm ((t : ℝ) : Circ)) := rfl

lemma angle_rbase : angle (rbase PointedSSet.circle) = 0 := angle_basepoint_pt0

/-- The polygon angle homeomorphism, on the underlying realization of `C_s`. -/
def cpolyAngle (s : ℕ) (hs : 0 < s) : |(Cpoly s hs).right| ≃ₜ Circ := polygonAngleHomeo s hs

lemma cpolyAngle_apply (s : ℕ) (hs : 0 < s) (x : |polySSet s|) :
    cpolyAngle s hs x = polygonAngleHomeo s hs x := rfl

lemma cpolyAngle_rbase (s : ℕ) (hs : 0 < s) : cpolyAngle s hs (rbase (Cpoly s hs)) = 0 :=
  polygonAngleHomeo_basepoint s hs

/-- The circle evaluation loop `|Map_*(C, X)| → Ω|X|`. -/
abbrev circLoop (X : PointedSSet.{0}) :
    C(|((ihom PointedSSet.circle).obj X).right|, Path (rbase X) (rbase X)) :=
  evLoop PointedSSet.circle X angle angle_rbase

/-- The polygon evaluation loop `|Map_*(C_s, X)| → Ω|X|`. -/
abbrev polyLoop (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0}) :
    C(|((ihom (Cpoly s hs)).obj X).right|, Path (rbase X) (rbase X)) :=
  evLoop (Cpoly s hs) X (cpolyAngle s hs) (cpolyAngle_rbase s hs)

lemma coe_fract_circ (x : ℝ) : ((Int.fract x : ℝ) : Circ) = (x : Circ) := by
  rw [Int.fract, AddCircle.coe_sub, circ_coe_int, sub_zero]

/-- **`d_s` is the uniform `s`-fold loop**: `polyLoop ∘ |Map_*(d_s, X)| = mulLoop_s ∘ circLoop`. -/
theorem polyLoop_pre_dPoly (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0})
    (z : |((ihom PointedSSet.circle).obj X).right|) :
    polyLoop s hs X (SSet.toTop.map ((pre (dPoly s hs)).app X).right z) =
      mulLoopC (rbase X) s (circLoop X z) := by
  ext t
  change realEv (Cpoly s hs) X (SSet.toTop.map ((pre (dPoly s hs)).app X).right z)
      ((cpolyAngle s hs).symm ((t : ℝ) : Circ)) =
    (circLoop X z).extend (Int.fract ((s : ℝ) * t))
  rw [realEv_pre, Path.extend_apply _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    evLoop_apply]
  congr 1
  apply angle.injective
  rw [Homeomorph.apply_symm_apply]
  refine (dPoly_pointed_realized s hs ((cpolyAngle s hs).symm _)).trans ?_
  change s • cpolyAngle s hs ((cpolyAngle s hs).symm _) = _
  rw [Homeomorph.apply_symm_apply, coe_fract_circ, ← AddCircle.coe_nsmul, nsmul_eq_mul]

lemma collapseCircle_coe (s : ℕ) (hs : 0 < s) (t : I) :
    collapseCircle s hs ((t : ℝ) : Circ) = ((collapseI s t : ℝ) : Circ) := by
  change collapseQuot s hs (quotHomeo.symm _) = _
  rw [← quotHomeo_mk t, Homeomorph.symm_apply_apply]
  change ((min ((s : ℝ) * t) 1 : ℝ) : Circ) = _
  simp only [collapseI, ContinuousMap.coe_mk, Set.coe_projIcc]
  rw [max_eq_right (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg s) t.2.1)), min_comm]

/-- **`a_s` is the collapse reparametrization**:
`polyLoop ∘ |Map_*(a_s, X)| = (t ↦ min(s t, 1))^* ∘ circLoop`. -/
theorem polyLoop_pre_aPoly (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0})
    (z : |((ihom PointedSSet.circle).obj X).right|) :
    polyLoop s hs X (SSet.toTop.map ((pre (aPoly s hs)).app X).right z) =
      reparamC (rbase X) (collapseI s) (collapseI_zero s) (collapseI_one s hs) (circLoop X z) := by
  ext t
  change realEv (Cpoly s hs) X (SSet.toTop.map ((pre (aPoly s hs)).app X).right z)
      ((cpolyAngle s hs).symm ((t : ℝ) : Circ)) = circLoop X z (collapseI s t)
  rw [realEv_pre, evLoop_apply]
  congr 1
  apply angle.injective
  rw [Homeomorph.apply_symm_apply]
  refine (aPoly_pointed_realized s hs ((cpolyAngle s hs).symm _)).trans ?_
  change collapseCircle s hs (cpolyAngle s hs ((cpolyAngle s hs).symm _)) = _
  rw [Homeomorph.apply_symm_apply, collapseCircle_coe]

/-! ### Homotopy groups -/

/-- Realized based maps preserve realized basepoints. -/
lemma rmap_base {L L' : PointedSSet.{0}} (f : L ⟶ L') :
    SSet.toTop.map f.right (rbase L) = rbase L' := by
  rw [rbase, rbase, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Under.w]

/-- The basepoint map evaluates to the basepoint. -/
lemma evS_point (L X : PointedSSet.{0}) :
    (((ihom L).obj X).hom ▷ L.right) ≫ evS L X =
      CartesianMonoidalCategory.fst _ _ ≫ X.hom := by
  ext n ⟨a, x⟩
  change ((ihom.ev L).app X).right.app n
      (PointedSSet.smashMk x (((ihom L).obj X).hom.app n a)) = X.hom.app n a
  rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashMk_point_right]
  exact PointedSSet.app_point ((ihom.ev L).app X) n

lemma realEv_rbase (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (a : |L.right|) : realEv L X (rbase ((ihom L).obj X)) a = rbase X := by
  rw [realEv_apply]
  have e : ((rbase ((ihom L).obj X), a) : _ × _) =
      Prod.map (SSet.toTop.map ((ihom L).obj X).hom) (SSet.toTop.map (𝟙 _)) (pt0, a) := by simp
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    tensorHom_id, evS_point, Functor.map_comp, ConcreteCategory.comp_apply,
    eq_pt0 (SSet.toTop.map _ _)]

lemma evLoop_base (L X : PointedSSet.{0}) [CompactSpace |L.right|] [T2Space |L.right|]
    (h : |L.right| ≃ₜ Circ) (h0 : h (rbase L) = 0) :
    evLoop L X h h0 (rbase ((ihom L).obj X)) = Path.refl (rbase X) := by
  ext t; exact realEv_rbase L X _

/-- The realized precomposition `|Map_*(d, X)|` as a based continuous map. -/
abbrev preC {L L' : PointedSSet.{0}} (d : L' ⟶ L) (X : PointedSSet.{0}) :
    C(|((ihom L).obj X).right|, |((ihom L').obj X).right|) :=
  (SSet.toTop.map ((pre d).app X).right).hom

lemma preC_base {L L' : PointedSSet.{0}} (d : L' ⟶ L) (X : PointedSSet.{0}) :
    preC d X (rbase ((ihom L).obj X)) = rbase ((ihom L').obj X) :=
  rmap_base ((pre d).app X)

variable {N : Type}

/-- **`D_*` on loops**: `polyLoop_* ∘ |Map_*(d_s, X)|_* = (s-fold loop)_* ∘ circLoop_*`. -/
theorem hgMap_polyLoop_dPoly (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0})
    (a : HomotopyGroup N |((ihom PointedSSet.circle).obj X).right| (rbase _)) :
    hgMap (polyLoop s hs X) (evLoop_base _ X _ _) (hgMap (preC (dPoly s hs) X) (preC_base _ X) a) =
      hgMap (mulLoopC (rbase X) s) (fracLoopC_refl _ _) (hgMap (circLoop X) (evLoop_base _ X _ _) a) := by
  rw [StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_comp', StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_comp']
  exact StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_congr_fun (ContinuousMap.ext fun z => polyLoop_pre_dPoly s hs X z) _ _ a

/-- **`A_*` on loops**: `polyLoop_* ∘ |Map_*(a_s, X)|_* = circLoop_*`. -/
theorem hgMap_polyLoop_aPoly (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0})
    (a : HomotopyGroup N |((ihom PointedSSet.circle).obj X).right| (rbase _)) :
    hgMap (polyLoop s hs X) (evLoop_base _ X _ _) (hgMap (preC (aPoly s hs) X) (preC_base _ X) a) =
      hgMap (circLoop X) (evLoop_base _ X _ _) a := by
  rw [StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_comp']
  rw [StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_congr_fun
    (g' := (reparamC (rbase X) (collapseI s) (collapseI_zero s) (collapseI_one s hs)).comp
      (circLoop X))
    (ContinuousMap.ext fun z => polyLoop_pre_aPoly s hs X z) _
    (by rw [ContinuousMap.comp_apply, evLoop_base, reparamC_refl]) a]
  rw [← StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement.hgMap_comp' (circLoop X) _ (evLoop_base _ X _ _) (reparamC_refl _ _ _ _)]
  exact hgMap_collapse s hs _

/-- **Under the polygon loop comparison, `D_*` is the `s`-th power of `A_*`** on every
`π_{n+1}` (loop-shifted to `π_{n+2}(|X|)`). -/
theorem loopShift_polyLoop_dPoly (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0}) (n : ℕ)
    (a : HomotopyGroup (Fin (n + 1)) |((ihom PointedSSet.circle).obj X).right| (rbase _)) :
    loopShiftMulEquiv n (rbase X)
        (hgMap (polyLoop s hs X) (evLoop_base _ X _ _) (hgMap (preC (dPoly s hs) X) (preC_base _ X) a)) =
      (loopShiftMulEquiv n (rbase X)
        (hgMap (polyLoop s hs X) (evLoop_base _ X _ _)
          (hgMap (preC (aPoly s hs) X) (preC_base _ X) a))) ^ s := by
  rw [hgMap_polyLoop_dPoly, hgMap_polyLoop_aPoly, loopShift_hgMap_mulLoop]

lemma hgMap_pow (n : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (g : C(X, Y)) (hg : g x = y) (a : HomotopyGroup (Fin (n + 1)) X x) (s : ℕ) :
    hgMap g hg (a ^ s) = (hgMap g hg a) ^ s := by
  rw [StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.hgMap_eq_based]
  exact (StableAdams.GammaSpaceHomotopyTheory.basedHomotopyGroupHom g hg).map_pow a s

/-- **`A_*⁻¹ D_* = s`** on `π_{n+1}(|Map_*(C, X)|)`, given that `A_*` is bijective there and the circle
evaluation loop `circLoop_*` is injective there. -/
theorem dPoly_eq_aPoly_pow (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0}) (n : ℕ)
    (hA : Function.Bijective (hgMap (N := Fin (n + 1)) (preC (aPoly s hs) X) (preC_base _ X)))
    (hΨ : Function.Injective (hgMap (N := Fin (n + 1)) (circLoop X) (evLoop_base _ X _ _)))
    (a : HomotopyGroup (Fin (n + 1)) |((ihom PointedSSet.circle).obj X).right| (rbase _)) :
    hgMap (preC (dPoly s hs) X) (preC_base _ X) a =
      hgMap (preC (aPoly s hs) X) (preC_base _ X) (a ^ s) := by
  have hΦ : Function.Injective
      (hgMap (N := Fin (n + 1)) (polyLoop s hs X) (evLoop_base _ X _ _)) := by
    intro y₁ y₂ e
    obtain ⟨x₁, rfl⟩ := hA.2 y₁
    obtain ⟨x₂, rfl⟩ := hA.2 y₂
    rw [hgMap_polyLoop_aPoly, hgMap_polyLoop_aPoly] at e
    rw [hΨ e]
  apply hΦ
  apply (loopShiftMulEquiv n (rbase X)).injective
  rw [loopShift_polyLoop_dPoly, hgMap_pow, hgMap_pow, map_pow]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
