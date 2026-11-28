module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.SectionFactors
public import StableAdams.AlgebraicTopology.BarConstruction.SemidirectProduct.TopologicalGroup
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Group.Units
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of the torus and of the normalizer as topological groups
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (n : ℕ)

/-- The torus coordinates of an analytic point of `T_n`, as units of `ℂ`. -/
def torC (z : Pt (torStr SpecC n)) : Fin n → ℂˣ :=
  fun k => gammaUnits ℂ (torEquiv (𝟙_ (Over SpecC)) (ptHomEquiv (TorOver SpecC n) z) k)

lemma torC_val (z : Pt (torStr SpecC n)) (k : Fin n) : ((torC n z k : ℂˣ) : ℂ) = torPtEmb n z k := by
  change _ = affPtCoordHomeomorph n (Pt.incl (affStr n) (torOpens SpecC n) z) k
  rw [affPtCoordHomeomorph_apply]
  rfl

lemma continuous_torC : Continuous (torC n) := by
  refine continuous_pi fun k => Units.continuous_iff.2 ⟨?_, ?_⟩
  · have : (Units.val ∘ fun z => torC n z k) = fun z => torPtEmb n z k := funext fun z => torC_val n z k
    rw [this]
    exact (continuous_apply k).comp (isOpenEmbedding_torPtEmb n).continuous
  · have h : (fun z => ((torC n z k)⁻¹ : ℂˣ).val) = fun z => (torPtEmb n z k)⁻¹ := funext fun z => by
      rw [Units.val_inv_eq_inv_val, torC_val]
    rw [h]
    refine ((continuous_apply k).comp (isOpenEmbedding_torPtEmb n).continuous).inv₀ fun z => ?_
    change torPtEmb n z k ≠ 0
    rw [← torC_val]
    exact (torC n z k).ne_zero

/-- The analytic torus point with prescribed coordinates. -/
def torCInv (a : Fin n → ℂˣ) : Pt (torStr SpecC n) :=
  (ptHomEquiv (TorOver SpecC n)).symm ((torEquiv (𝟙_ (Over SpecC))).symm fun k => (gammaUnits ℂ).symm (a k))

lemma torC_torCInv (a : Fin n → ℂˣ) : torC n (torCInv n a) = a := by
  funext k
  unfold torC torCInv
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, MulEquiv.apply_symm_apply]

lemma torCInv_torC (z : Pt (torStr SpecC n)) : torCInv n (torC n z) = z := by
  unfold torC torCInv
  simp only [MulEquiv.symm_apply_apply]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

lemma continuous_torCInv : Continuous (torCInv n) := by
  rw [(isOpenEmbedding_torPtEmb n).isInducing.continuous_iff]
  have : (torPtEmb n ∘ torCInv n) = fun a k => ((a k : ℂˣ) : ℂ) := funext fun a => funext fun k => by
    rw [Function.comp_apply, ← torC_val, torC_torCInv]
  rw [this]
  exact continuous_pi fun k => Units.continuous_val.comp (continuous_apply k)

/-! ### The normalizer -/

variable (m : ℕ)

/-- The analytic normalizer point of a model normalizer element: component `σ`, torus coordinates
`(a_{σ k})⁻¹`. -/
def NΨ (x : Normalizer (m + 1) ℂˣ) : fixedSN.GP (m + 1) :=
  NPtHomeomorph (m + 1) ⟨x.right, torCInv (m + 1) fun k => (x.left (x.right k))⁻¹⟩

lemma Gpts_succ (x : Normalizer (m + 1) ℂˣ) :
    Gpts ℂ (m + 1) x = ofNorm (Over.mk (toZB (SpecF ℂ)))
      (normalizerMap (gammaUnits ℂ).symm.toMonoidHom (torInv x)) := rfl

lemma torPt_bc (x : Normalizer (m + 1) ℂˣ) :
    ((torEquiv (Over.mk (toZB (SpecF ℂ)))).symm
      ((normalizerMap (gammaUnits ℂ).symm.toMonoidHom (torInv x)).left ∘
        (normalizerMap (gammaUnits ℂ).symm.toMonoidHom (torInv x)).right)).left =
      (torCInv (m + 1) fun k => (x.left (x.right k))⁻¹).1 ≫ bcTor πZ (m + 1) := by
  let w := torCInv (m + 1) fun k => (x.left (x.right k))⁻¹
  let t : Over.mk (toZB (SpecF ℂ)) ⟶ TorOver ZB (m + 1) := Over.homMk (w.1 ≫ bcTor πZ (m + 1)) (toZB_eq _ _)
  have ht : (torEquiv (Over.mk (toZB (SpecF ℂ)))).symm
      ((normalizerMap (gammaUnits ℂ).symm.toMonoidHom (torInv x)).left ∘
        (normalizerMap (gammaUnits ℂ).symm.toMonoidHom (torInv x)).right) = t := by
    apply (torEquiv _).injective
    rw [Equiv.apply_symm_apply]
    funext k
    apply Units.ext
    rw [torEquiv_val]
    change _ = tv (w.1 ≫ bcTor πZ (m + 1)) k
    rw [tv_bcTor]
    have hw := congrFun (torC_torCInv (m + 1) fun k => (x.left (x.right k))⁻¹) k
    unfold torC at hw
    have hw' := congrArg (fun u => (((gammaUnits ℂ).symm u : Γ(Spec (CommRingCat.of ℂ), ⊤)ˣ) :
      Γ(Spec (CommRingCat.of ℂ), ⊤))) hw
    simp only [MulEquiv.symm_apply_apply] at hw'
    rw [torEquiv_val] at hw'
    exact hw'.symm
  rw [ht]
  rfl

/-- **`pG` inverts `NΨ`.** -/
theorem pG_NΨ (x : Normalizer (m + 1) ℂˣ) : pG (m + 1) (NΨ m x) = x := by
  apply (Gpts ℂ (m + 1)).injective
  rw [Gpts_pG, Gpts_succ]
  apply Over.OverMorphism.ext
  rw [bcPtMap_left]
  change ((torCInv (m + 1) fun k => (x.left (x.right k))⁻¹).1 ≫
      Sigma.ι (fun _ : Equiv.Perm (Fin (m + 1)) => (torOpens SpecC (m + 1) : Scheme.{0})) x.right) ≫
        bcN πZ (m + 1) = _
  rw [Category.assoc, Sigma.ι_map, ← Category.assoc, ← torPt_bc]
  rfl

/-! ### The topology -/

instance factPerm (k : ℕ) (A : Type) [CommGroup A] [TopologicalSpace A] :
    Fact (∀ σ, Continuous (permAction k A σ)) :=
  ⟨fun σ => continuous_pi fun j => continuous_apply (σ.symm j)⟩

/-- The analytic normalizer model: `(ℂˣ)^{m+1} ⋊ Σ_{m+1}` with the product topology. -/
abbrev NC : Type := TSemi (permAction (m + 1) ℂˣ)

lemma continuous_NΨ : Continuous (fun x : NC m => NΨ m x) := by
  have h1 : Continuous fun x : NC m => (⟨(x : Normalizer (m + 1) ℂˣ).right,
      torCInv (m + 1) fun k => ((x : Normalizer (m + 1) ℂˣ).left ((x : Normalizer (m + 1) ℂˣ).right k))⁻¹⟩ :
        Σ _ : Equiv.Perm (Fin (m + 1)), Pt (torStr SpecC (m + 1))) := by
    have hr := continuous_ts_right (permAction (m + 1) ℂˣ)
    have hl := continuous_ts_left (permAction (m + 1) ℂˣ)
    rw [continuous_iff_continuousAt]
    intro x
    let σ := (x : Normalizer (m + 1) ℂˣ).right
    have hU : IsOpen {y : NC m | (y : Normalizer (m + 1) ℂˣ).right = σ} :=
      (isOpen_discrete {σ}).preimage hr
    have hev : (fun y : NC m => (⟨(y : Normalizer (m + 1) ℂˣ).right,
        torCInv (m + 1) fun k => ((y : Normalizer (m + 1) ℂˣ).left ((y : Normalizer (m + 1) ℂˣ).right k))⁻¹⟩ :
          Σ _ : Equiv.Perm (Fin (m + 1)), Pt (torStr SpecC (m + 1)))) =ᶠ[nhds x]
        fun y => ⟨σ, torCInv (m + 1) fun k => ((y : Normalizer (m + 1) ℂˣ).left (σ k))⁻¹⟩ := by
      filter_upwards [hU.mem_nhds rfl] with y hy
      change (y : Normalizer (m + 1) ℂˣ).right = σ at hy
      rw [hy]
    refine ContinuousAt.congr ?_ hev.symm
    have hc : Continuous fun y : NC m => torCInv (m + 1) fun k => ((y : Normalizer (m + 1) ℂˣ).left (σ k))⁻¹ :=
      (continuous_torCInv (m + 1)).comp (continuous_pi fun k => ((continuous_apply (σ k)).comp hl).inv)
    exact (continuous_sigmaMk (σ := fun _ : Equiv.Perm (Fin (m + 1)) => Pt (torStr SpecC (m + 1))) (i := σ)).comp
      hc |>.continuousAt
  exact (NPtHomeomorph (m + 1)).continuous.comp h1

lemma pG_NPt (σ : Equiv.Perm (Fin (m + 1))) (z : Pt (torStr SpecC (m + 1))) :
    pG (m + 1) (NPtHomeomorph (m + 1) ⟨σ, z⟩) = ⟨fun k => (torC (m + 1) z (σ.symm k))⁻¹, σ⟩ := by
  have hz : z = torCInv (m + 1) fun k =>
      ((⟨fun k => (torC (m + 1) z (σ.symm k))⁻¹, σ⟩ : Normalizer (m + 1) ℂˣ).left (σ k))⁻¹ := by
    conv_lhs => rw [← torCInv_torC (m + 1) z]
    congr 1
    funext k
    simp
  conv_lhs => rw [hz]
  exact pG_NΨ m _

lemma continuous_pG : Continuous (fun g : fixedSN.GP (m + 1) => (pG (m + 1) g : NC m)) := by
  have h : (fun g : fixedSN.GP (m + 1) => (pG (m + 1) g : NC m)) =
      (fun q : Σ _ : Equiv.Perm (Fin (m + 1)), Pt (torStr SpecC (m + 1)) =>
        ((⟨fun k => (torC (m + 1) q.2 (q.1.symm k))⁻¹, q.1⟩ : Normalizer (m + 1) ℂˣ) : NC m)) ∘
        (NPtHomeomorph (m + 1)).symm := by
    funext g
    obtain ⟨⟨σ, z⟩, rfl⟩ := (NPtHomeomorph (m + 1)).surjective g
    rw [Function.comp_apply, Homeomorph.symm_apply_apply, pG_NPt]
  rw [h]
  refine Continuous.comp ?_ (NPtHomeomorph (m + 1)).symm.continuous
  refine continuous_sigma fun σ => (continuous_ts_iff (permAction (m + 1) ℂˣ) _).2 ⟨?_, continuous_const⟩
  exact continuous_pi fun k => ((continuous_apply (σ.symm k)).comp (continuous_torC (m + 1))).inv

/-- **The analytic normalizer is the topological semidirect product** `(ℂˣ)^{m+1} ⋊ Σ_{m+1}`. -/
def normCEquiv : fixedSN.GP (m + 1) ≃* NC m :=
  pG (m + 1)

lemma continuous_normCEquiv : Continuous (normCEquiv m) := continuous_pG m

lemma continuous_normCEquiv_symm : Continuous (normCEquiv m).symm := by
  have : ((normCEquiv m).symm : NC m → fixedSN.GP (m + 1)) = fun x => NΨ m x := funext fun x =>
    (pG (m + 1)).injective ((MulEquiv.apply_symm_apply _ _).trans (pG_NΨ m x).symm)
  rw [this]
  exact continuous_NΨ m

end StableAdams.ArithmeticFractureSquare.PointNerve
