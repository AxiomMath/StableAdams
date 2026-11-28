module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.StructureMaps
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.TrivialOverSimplices
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
public import Mathlib.CategoryTheory.Countable
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.MappingPathSpace.ContractedSerrePullback
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.WeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy fibre of the actual rigid general-linear bundle

For `n`, `I : Fin n → ℕ` and `S : Finset (Fin n)`, the actual continuous rigid model
`E(I, S) = |ULift B(X_S^I × GL_I^+, GL^I × GL_I^+)|` (`rigidGL n I S`, singular action bar of the continuous
right action) projects to `B_I = E(I, ∅)` by the realization of `ULift` of `rigidRetrGL S ∅`.

Generic part (`Untwist`): for an equivariant `f : X → Y` of continuous right `G`-actions (`G` a topological group) with
an equivariant identification `X ≅ F × Y` over `Y`,
* `Untwist.trivialOverSimplices`: the bar map `B(G, X) ⟶ B(G, Y)` is trivial over every simplex, with fibre
  `Sing F` (explicit twisting `triv` by the partial products `H_{θ 0}` of the base simplex and the group inverse);
* `Untwist.isSerreFibration_proj`: hence its realization is a Serre fibration
  (`isSerre_of_trivialOverSimplices`);
* `Untwist.incl`, `incl_proj`: the fibre inclusion `Sing F ⟶ B(G, X)` over a base vertex, with strict zero composite;
  `isIso_inclFib`, `fibHomeo`: `Sing F` is the simplicial fibre and `|Sing F| ≃ₜ |p|⁻¹(vertex)`;
* universe lift `|ULift −| ≃ₜ |−|` (`hU`, natural, preserving vertices) and the pointed form: `pPt_comp_jPt` (strict
  `p j = 0`), `isSerreFibration_pPt`, `fibHomeoU`, and **`isCubicalWeakEquivalence_fiberComparison`**: the canonical
  map `F → hofib(p)`, `z ↦ (j z, const)`, is a cubical weak equivalence.

The actual bundle (`rigidUntwist`, fibre `FibX n I S = ∏_t V_t`, `V_t = 𝕊^{i_t}` for `t ∈ S`, the basepoint
otherwise; the base coordinate is the free `GL_I^+` factor):
* `rigidUntwist_proj`: the projection is literally `rigidRetrGL S ∅`; `trivialOverSimplices_rigidRetrGL`;
* `x0_incl_rigid`, `bundleProj_incl_rigid`: the fibre inclusion is the constant-label inclusion `a ↦ (a, 1)` with all
  labels `1` (identity in the free `GL_I^+` factor);
* `rigid_zero`, **`isCubicalWeakEquivalence_rigidFiberComparison`**: the actual pointed fibre sequence
  `|ULift Sing ∏ V_t| → E(I, S) → E(I, ∅)` with strict zero composite; its comparison to the homotopy fibre is a cubical
  weak equivalence;
* `fibCounit`, `isCubicalWeakEquivalence_fibCounit`, `fibCounit_base`: the fibre model is identified with the product of
  spheres `∏_t V_t` by the actual singular counit (no inverse `X → |Sing X|` is used).

All `n` (including `0`), all `I` (zero ranks: `𝕊^0` is a point) and all `S` (including `∅`) are covered. The action is
the actual continuous `GL` action.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [IsTopologicalGroup G] in
theorem continuous_H [ContinuousMul G] {T : Type} [TopologicalSpace T] {n : ℕ} {g : T → Fin n → G}
    (hg : Continuous g) (i : Fin (n + 1)) : Continuous fun t => ActionLevel.H (g t) i := by
  induction i using Fin.induction with
  | zero => simp only [ActionLevel.H, ContRightAction.pprod_zero]; exact continuous_const
  | succ i ih =>
    simp only [ActionLevel.H, ContRightAction.pprod_succ]
    exact ih.mul ((continuous_apply i).comp hg)

set_option linter.unusedSectionVars false

variable [SequentialSpace G] [T2Space G]
  {X Y F : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace F]

/-- **Untwisting data** for an equivariant map `f : X → Y`: a `G`-space `F` and an equivariant
identification `X ≅ F × Y` over `Y` (`r`, `s`). -/
structure Untwist (α : ContRightAction X G) (β : ContRightAction Y G) (F : Type) [TopologicalSpace F] where
  f : X → Y
  hf : Continuous f
  hfeq : ∀ x g, f (α.act x g) = β.act (f x) g
  ac : F → G → F
  hac : Continuous fun p : F × G => ac p.1 p.2
  ac_one : ∀ a, ac a 1 = a
  ac_mul : ∀ a g h, ac a (g * h) = ac (ac a g) h
  r : X → F
  hr : Continuous r
  hreq : ∀ x g, r (α.act x g) = ac (r x) g
  s : F → Y → X
  hs : Continuous fun p : F × Y => s p.1 p.2
  f_s : ∀ a y, f (s a y) = y
  r_s : ∀ a y, r (s a y) = a
  s_rf : ∀ x, s (r x) (f x) = x

variable {α : ContRightAction X G} {β : ContRightAction Y G} (U : Untwist α β F)

namespace Untwist

/-- The bar projection `B(G, X) ⟶ B(G, Y)`. -/
abbrev proj : α.actionCat.singNerve ⟶ β.actionCat.singNerve :=
  actMap α β U.f U.hf (MonoidHom.id G) continuous_id U.hfeq

theorem s_act (a : F) (y : Y) (g : G) : α.act (U.s a y) g = U.s (U.ac a g) (β.act y g) := by
  conv_lhs => rw [← U.s_rf (α.act (U.s a y) g)]
  rw [U.hreq, U.hfeq, U.r_s, U.f_s]

theorem ac_inv (a : F) (g : G) : U.ac (U.ac a g) g⁻¹ = a := by
  rw [← U.ac_mul, mul_inv_cancel, U.ac_one]

theorem ac_inv' (a : F) (g : G) : U.ac (U.ac a g⁻¹) g = a := by
  rw [← U.ac_mul, inv_mul_cancel, U.ac_one]

theorem x0_proj {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) (t : Simp m) :
    x0 (U.proj.app _ e) t = U.f (x0 e t) := rfl

theorem bundleProj_proj {m : ℕ} (e : α.actionCat.singNerve _⦋m⦌) :
    (bundleProj β).app _ (U.proj.app _ e) = (bundleProj α).app _ e :=
  bar_ext fun _ => rfl

/-- The twisting element `H_{θ 0}(θ_* t)` of a base simplex `b` along `θ`. -/
def hθ {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) (t : Simp k) : G :=
  ActionLevel.H (labs G ((bundleProj β).app _ b) (stdSimplex.map θ t)) (θ.toOrderHom 0)

theorem continuous_hθ {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    Continuous (hθ b θ) :=
  continuous_H ((continuous_labs _).comp (stdSimplex.continuous_map _)) _

/-- **The twist** of a fibre path `a` along `θ` over the base simplex `b`. -/
def twist {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (a : C(Simp k, F)) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    α.actionCat.singNerve _⦋k⦌ :=
  mkE (α := α) ⟨fun t => U.s (U.ac (a t) (hθ b θ t)) (x0 (β.actionCat.singNerve.map θ.op b) t),
    U.hs.comp ((U.hac.comp (a.continuous.prodMk (continuous_hθ b θ))).prodMk
      (x0 (β.actionCat.singNerve.map θ.op b)).continuous)⟩
    ((bundleProj β).app _ (β.actionCat.singNerve.map θ.op b))

theorem proj_twist {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (a : C(Simp k, F)) (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    U.proj.app _ (U.twist b a θ) = β.actionCat.singNerve.map θ.op b := by
  refine action_ext ?_ ?_
  · ext t
    rw [x0_proj, twist, x0_mkE]
    exact U.f_s _ _
  · rw [bundleProj_proj, twist, bundleProj_mkE]

theorem hθ_comp {m k k' : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) (μ : ⦋k'⦌ ⟶ ⦋k⦌)
    (t : Simp k') :
    hθ b θ (stdSimplex.map μ t) *
        ActionLevel.H (labs G ((bundleProj β).app _ (β.actionCat.singNerve.map θ.op b))
          (stdSimplex.map μ t)) (μ.toOrderHom 0) = hθ b (μ ≫ θ) t := by
  have h := pprod_labs_map θ ((bundleProj β).app _ b) (stdSimplex.map μ t) (μ.toOrderHom 0)
  have hn : (bundleProj β).app _ (β.actionCat.singNerve.map θ.op b) =
      (singBar G).map θ.op ((bundleProj β).app _ b) := by
    rw [← NatTrans.naturality_apply]
  rw [hn, h, hθ, hθ, ← mul_assoc, mul_inv_cancel, one_mul, stdSimplex.map_comp_apply]
  rfl

theorem twist_map {m k k' : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (a : C(Simp k, F)) (θ : ⦋k⦌ ⟶ ⦋m⦌)
    (μ : ⦋k'⦌ ⟶ ⦋k⦌) :
    α.actionCat.singNerve.map μ.op (U.twist b a θ) =
      U.twist b (a.comp ⟨stdSimplex.map μ, stdSimplex.continuous_map _⟩) (μ ≫ θ) := by
  refine action_ext ?_ ?_
  · ext t
    rw [x0_map]
    simp only [twist, x0_mkE, ContinuousMap.coe_mk, ContinuousMap.comp_apply, bundleProj_mkE]
    rw [U.s_act, ← U.ac_mul, hθ_comp, ← x0_map, ← Functor.map_comp_apply, op_comp]
  · rw [twist, twist, NatTrans.naturality_apply, bundleProj_mkE, bundleProj_mkE, op_comp,
      Functor.map_comp_apply, NatTrans.naturality_apply, NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- The fibre-path simplices of `Sing F`. -/
abbrev singF (F : Type) [TopologicalSpace F] : SSet.{0} := TopCat.toSSet.obj (TopCat.of F)

theorem objEquiv_map {m k k' : ℕ} (θ : Δ[m] _⦋k⦌) (μ : ⦋k'⦌ ⟶ ⦋k⦌) :
    SSet.stdSimplex.objEquiv ((Δ[m]).map μ.op θ) = μ ≫ SSet.stdSimplex.objEquiv θ := rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] in
theorem singF_map {k k' : ℕ} (a : singF F _⦋k⦌) (μ : ⦋k'⦌ ⟶ ⦋k⦌) :
    TopCat.toSSetObjEquivSet (TopCat.of F) _ ((singF F).map μ.op a) =
      (TopCat.toSSetObjEquivSet (TopCat.of F) _ a).comp ⟨stdSimplex.map μ, stdSimplex.continuous_map _⟩ :=
  ContinuousMap.ext fun z => TopCat.toSSetObjEquivSet_naturality_apply μ a z

/-- **The trivialization map** `Sing F ⊗ Δ[m] ⟶ B(G, X)` over the base simplex `b`. -/
def triv {m : ℕ} (b : β.actionCat.singNerve _⦋m⦌) : singF F ⊗ Δ[m] ⟶ α.actionCat.singNerve where
  app n := ↾fun (x : (singF F ⊗ Δ[m]).obj n) =>
    U.twist b (TopCat.toSSetObjEquivSet (TopCat.of F) n x.1) (SSet.stdSimplex.objEquiv x.2)
  naturality n n' f := by
    induction n using Opposite.rec with | op n =>
    induction n' using Opposite.rec with | op n' =>
    obtain ⟨k⟩ := n
    obtain ⟨k'⟩ := n'
    obtain ⟨μ, rfl⟩ : ∃ μ : ⦋k'⦌ ⟶ ⦋k⦌, f = μ.op := ⟨f.unop, rfl⟩
    ext x
    change U.twist b (TopCat.toSSetObjEquivSet (TopCat.of F) _ ((singF F).map μ.op x.1))
        (SSet.stdSimplex.objEquiv ((Δ[m]).map μ.op x.2)) =
      α.actionCat.singNerve.map μ.op
        (U.twist b (TopCat.toSSetObjEquivSet (TopCat.of F) _ x.1) (SSet.stdSimplex.objEquiv x.2))
    rw [singF_map, objEquiv_map, U.twist_map]

theorem triv_app {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (x : (singF F ⊗ Δ[m]) _⦋k⦌) :
    (U.triv b).app _ x =
      U.twist b (TopCat.toSSetObjEquivSet (TopCat.of F) _ x.1) (SSet.stdSimplex.objEquiv x.2) := rfl

theorem triv_w {m : ℕ} (b : β.actionCat.singNerve _⦋m⦌) :
    U.triv b ≫ U.proj = CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm b := by
  ext n x
  induction n using Opposite.rec with | op n =>
  obtain ⟨k⟩ := n
  exact U.proj_twist b _ _

theorem twist_injective {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) {a a' : C(Simp k, F)}
    (h : U.twist b a θ = U.twist b a' θ) : a = a' := by
  ext t
  have h1 := congrArg (fun e => U.r (x0 e t)) h
  simp only [twist, x0_mkE, ContinuousMap.coe_mk, U.r_s] at h1
  rw [← U.ac_inv (a t) (hθ b θ t), h1, U.ac_inv]

/-- The untwisted fibre path of a simplex `e` over `θ^* b`. -/
def untw {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌) (e : α.actionCat.singNerve _⦋k⦌) :
    C(Simp k, F) :=
  ⟨fun t => U.ac (U.r (x0 e t)) (hθ b θ t)⁻¹,
    U.hac.comp ((U.hr.comp (x0 e).continuous).prodMk (continuous_hθ b θ).inv)⟩

theorem twist_untw {m k : ℕ} (b : β.actionCat.singNerve _⦋m⦌) (θ : ⦋k⦌ ⟶ ⦋m⦌)
    (e : α.actionCat.singNerve _⦋k⦌) (he : U.proj.app _ e = β.actionCat.singNerve.map θ.op b) :
    U.twist b (U.untw b θ e) θ = e := by
  refine action_ext ?_ ?_
  · ext t
    simp only [twist, untw, x0_mkE, ContinuousMap.coe_mk]
    rw [U.ac_inv', ← he, x0_proj, U.s_rf]
  · rw [twist, bundleProj_mkE, ← he, bundleProj_proj]

theorem isPullback_triv {m : ℕ} (b : β.actionCat.singNerve _⦋m⦌) :
    IsPullback (U.triv b) (CartesianMonoidalCategory.snd _ _) U.proj (SSet.yonedaEquiv.symm b) := by
  refine ⟨⟨U.triv_w b⟩, ⟨evaluationJointlyReflectsLimits _ fun n => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ (U.triv_w b)).2 ?_
  induction n using Opposite.rec with | op n =>
  obtain ⟨k⟩ := n
  refine ((Types.isPullback_iff _ _ _ _).2 ⟨by rw [← Functor.map_comp, ← Functor.map_comp, U.triv_w b], ?_, ?_⟩).isLimit
  · rintro ⟨a, θ⟩ ⟨a', θ'⟩ ⟨h1, h2⟩
    change θ = θ' at h2
    subst h2
    change U.twist b _ _ = U.twist b _ _ at h1
    have := U.twist_injective b _ h1
    exact Prod.ext ((TopCat.toSSetObjEquivSet (TopCat.of F) _).injective this) rfl
  · intro e θ he
    refine ⟨((TopCat.toSSetObjEquivSet (TopCat.of F) _).symm (U.untw b (SSet.stdSimplex.objEquiv θ) e), θ), ?_, rfl⟩
    change U.twist b _ _ = e
    rw [Equiv.apply_symm_apply]
    exact U.twist_untw b _ e he

/-- **The bar projection is trivial over simplices**, with fibre `Sing F`. -/
theorem trivialOverSimplices : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices U.proj := by
  intro m τ
  obtain ⟨b, rfl⟩ : ∃ b, SSet.yonedaEquiv.symm b = τ := ⟨SSet.yonedaEquiv τ, Equiv.symm_apply_apply _ _⟩
  have h := U.isPullback_triv b
  exact ⟨singF F, h.isoPullback.symm, h.isoPullback_inv_snd⟩

/-- **The realized bar projection is a Serre fibration** (trivial over simplices). -/
theorem isSerreFibration_proj : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration (SSet.toTop.map U.proj).hom :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).1
    (StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.isSerre_of_trivialOverSimplices _ U.trivialOverSimplices)

/-- The vertex of `Δ[0]`. -/
abbrev v0 : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)

/-- **The fibre inclusion** `Sing F ⟶ B(G, X)` over the base vertex `y`. -/
def incl (y : β.actionCat.singNerve _⦋0⦌) : singF F ⟶ α.actionCat.singNerve :=
  CartesianMonoidalCategory.lift (𝟙 _) (SSet.const v0) ≫ U.triv y

theorem incl_app {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (a : singF F _⦋k⦌) :
    (U.incl y).app _ a = U.twist y (TopCat.toSSetObjEquivSet (TopCat.of F) _ a)
      (SSet.stdSimplex.objEquiv ((Δ[0]).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op v0)) := rfl

/-- **The strict zero composite**: `proj ∘ incl` is constant at the base vertex. -/
theorem incl_proj (y : β.actionCat.singNerve _⦋0⦌) : U.incl y ≫ U.proj = SSet.const y := by
  rw [incl, Category.assoc, U.triv_w, CartesianMonoidalCategory.lift_snd_assoc, SSet.const_comp]
  congr 1
  change β.actionCat.singNerve.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))).op y = y
  rw [Equiv.apply_symm_apply, op_id, Functor.map_id_apply]

theorem hom_zero_eq {k : ℕ} (f g : ⦋k⦌ ⟶ ⦋0⦌) : f = g := by
  ext i
  exact congrArg Fin.val (Subsingleton.elim (f.toOrderHom i) (g.toOrderHom i))

theorem proj_incl_app {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (a : singF F _⦋k⦌) :
    U.proj.app _ ((U.incl y).app _ a) = (SSet.const y).app _ a := by
  rw [← NatTrans.comp_app_apply, U.incl_proj]

theorem range_incl_le (y : β.actionCat.singNerve _⦋0⦌) :
    SSet.Subcomplex.range (U.incl y) ≤ StableAdams.GammaSpaceHomotopyTheory.KanQuillen.fibre U.proj y := by
  intro n e he
  induction n using Opposite.rec with | op n =>
  obtain ⟨k⟩ := n
  obtain ⟨a, rfl⟩ := he
  change U.proj.app _ ((U.incl y).app _ a) ∈ (SSet.Subcomplex.ofSimplex y).obj _
  rw [U.proj_incl_app]
  exact (SSet.Subcomplex.mem_ofSimplex_obj_iff y _).2 ⟨_, rfl⟩

/-- The fibre inclusion onto the simplicial fibre. -/
def inclFib (y : β.actionCat.singNerve _⦋0⦌) :
    singF F ⟶ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.fibre U.proj y : SSet.{0}) :=
  SSet.Subcomplex.lift (U.incl y) (U.range_incl_le y)

theorem incl_eq_twist {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (a : singF F _⦋k⦌) (θ : ⦋k⦌ ⟶ ⦋0⦌) :
    (U.incl y).app _ a = U.twist y (TopCat.toSSetObjEquivSet (TopCat.of F) _ a) θ := by
  rw [incl_app]
  congr 1
  exact hom_zero_eq _ _

/-- **`Sing F` is the strict simplicial fibre.** -/
instance isIso_inclFib (y : β.actionCat.singNerve _⦋0⦌) : IsIso (U.inclFib y) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (U.inclFib y) (fun n => ?_)
  induction n using Opposite.rec with | op n =>
  obtain ⟨k⟩ := n
  rw [isIso_iff_bijective]
  refine ⟨fun a a' h => ?_, fun e => ?_⟩
  · have h' := congrArg Subtype.val h
    change (U.incl y).app _ a = (U.incl y).app _ a' at h'
    rw [U.incl_eq_twist y a (SimplexCategory.const _ _ 0), U.incl_eq_twist y a' (SimplexCategory.const _ _ 0)] at h'
    exact (TopCat.toSSetObjEquivSet (TopCat.of F) _).injective (U.twist_injective y _ h')
  · obtain ⟨θ, hθ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff y _).1 e.2
    refine ⟨(TopCat.toSSetObjEquivSet (TopCat.of F) _).symm (U.untw y θ e.1), Subtype.ext ?_⟩
    change (U.incl y).app _ _ = e.1
    rw [U.incl_eq_twist y _ θ, Equiv.apply_symm_apply]
    exact U.twist_untw y θ e.1 hθ.symm

theorem hθ_zero {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (θ : ⦋k⦌ ⟶ ⦋0⦌) (t : Simp k) : hθ y θ t = 1 := by
  change ContRightAction.pprod _ (θ.toOrderHom 0) = 1
  rw [show θ.toOrderHom 0 = 0 from Subsingleton.elim _ _, ContRightAction.pprod_zero]

theorem x0_map_zero {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (θ : ⦋k⦌ ⟶ ⦋0⦌) (t : Simp k) :
    x0 (β.actionCat.singNerve.map θ.op y) t = x0 y (stdSimplex.map θ t) := by
  rw [x0_map]
  change β.act _ (ContRightAction.pprod _ (θ.toOrderHom 0)) = _
  rw [show θ.toOrderHom 0 = 0 from Subsingleton.elim _ _, ContRightAction.pprod_zero, β.act_one]

/-- The first-vertex path of the fibre inclusion: `t ↦ s(a t, y)`. -/
theorem x0_incl {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (a : singF F _⦋k⦌) (t : Simp k) :
    x0 ((U.incl y).app _ a) t =
      U.s (TopCat.toSSetObjEquivSet (TopCat.of F) _ a t) (x0 y (stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) t)) := by
  rw [U.incl_eq_twist y a (SimplexCategory.const _ _ 0), twist, x0_mkE]
  change U.s (U.ac _ (hθ y _ t)) (x0 (β.actionCat.singNerve.map _ y) t) = _
  rw [hθ_zero, U.ac_one, x0_map_zero]

/-- The labels of the fibre inclusion are those of the degenerate base vertex. -/
theorem bundleProj_incl {k : ℕ} (y : β.actionCat.singNerve _⦋0⦌) (a : singF F _⦋k⦌) :
    (bundleProj α).app _ ((U.incl y).app _ a) =
      (singBar G).map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0).op ((bundleProj β).app _ y) := by
  rw [U.incl_eq_twist y a (SimplexCategory.const _ _ 0), twist, bundleProj_mkE, NatTrans.naturality_apply]

/-- **The realized fibre**: `|Sing F| ≃ₜ {e | |proj| e = vertex y}`. -/
def fibHomeo (y : β.actionCat.singNerve _⦋0⦌) :
    |singF F| ≃ₜ {e : |α.actionCat.singNerve| // SSet.toTop.map U.proj e = StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex y} :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (U.inclFib y)))).trans
    (StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.fibreHomeo U.proj y)

theorem fibHomeo_apply (y : β.actionCat.singNerve _⦋0⦌) (z : |singF F|) :
    (U.fibHomeo y z : |α.actionCat.singNerve|) = SSet.toTop.map (U.incl y) z := by
  change SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.fibre U.proj y).ι (SSet.toTop.map (U.inclFib y) z) = _
  rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply', inclFib, SSet.Subcomplex.lift_ι]

end Untwist

/-! ### Universe lifts and pointed fibre sequences -/

section Lift

open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

/-- `|ULift X| ≃ₜ |X|`. -/
abbrev hU (X : SSet.{0}) : |SSet.uliftFunctor.{1, 0}.obj X| ≃ₜ |X| := realULiftHomeo.{1, 0} X

theorem hU_nat {X Y : SSet.{0}} (f : X ⟶ Y) (z : |SSet.uliftFunctor.{1, 0}.obj X|) :
    hU Y (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map f) z) = SSet.toTop.map f (hU X z) :=
  congrArg ULift.down (ConcreteCategory.congr_hom (realULiftIso_naturality.{1, 0} f) z)

theorem toTop_const_apply {K L : SSet.{0}} (x : L _⦋0⦌) (z : |K|) :
    SSet.toTop.map (SSet.const x) z = vertex x := by
  have e : (SSet.const x : K ⟶ L) = SSet.const Untwist.v0 ≫ SSet.yonedaEquiv.symm x := by
    rw [SSet.const_comp]
    congr 1
    symm
    change L.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))).op x = x
    rw [Equiv.apply_symm_apply, op_id, Functor.map_id_apply]
  rw [e, Functor.map_comp]
  change SSet.toTop.map (SSet.yonedaEquiv.symm x) (SSet.toTop.map (SSet.const Untwist.v0) z) = _
  rw [show SSet.toTop.map (SSet.const Untwist.v0 : K ⟶ Δ[0]) z = vertex Untwist.v0 from Subsingleton.elim _ _,
    ← vertex_naturality]
  change vertex (L.map (SSet.stdSimplex.objEquiv.{0} (SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌))).op x) = _
  rw [Equiv.apply_symm_apply, op_id, Functor.map_id_apply]

/-- A vertex of `ULift X`. -/
def upV {X : SSet.{0}} (x : X _⦋0⦌) : (SSet.uliftFunctor.{1, 0}.obj X) _⦋0⦌ := ULift.up x

theorem hU_vertex {X : SSet.{0}} (x : X _⦋0⦌) : hU X (vertex (upV x)) = vertex x := by
  have e1 : vertex (upV x) =
      SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (SSet.const x : Δ[0] ⟶ X)) (vertex (upV Untwist.v0)) := by
    rw [← vertex_naturality]
    congr 1
    change ULift.up x = ULift.up (X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x)
    congr 1
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from Untwist.hom_zero_eq _ _, op_id, Functor.map_id_apply]
  rw [e1, hU_nat, toTop_const_apply]

end Lift

omit [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] in
theorem isSerreFibration_comp_homeo {A B B' : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace B'] {p : C(A, B)} (hp : StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration p) (e : B ≃ₜ B') :
    StableAdams.ArithmeticFractureSquare.Serre.IsSerreFibration ((e : C(B, B')).comp p) := by
  intro m g H h0
  obtain ⟨L, hL0, hL⟩ := hp m g ((e.symm : C(B', B)).comp H) (fun x => by
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe, h0, Homeomorph.symm_apply_apply])
  refine ⟨L, hL0, ?_⟩
  ext q
  have := DFunLike.congr_fun hL q
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_coe] at this ⊢
  rw [this, Homeomorph.apply_symm_apply]

namespace Untwist

open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

variable (y : β.actionCat.singNerve _⦋0⦌) (a₀ : F)

/-- The basepoint vertex of `Sing F`. -/
abbrev vF : singF F _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm a₀

/-- **The pointed fibre** `|ULift Sing F|`, based at `a₀`. -/
abbrev ptF : PtSp.{1} := ⟨|SSet.uliftFunctor.{1, 0}.obj (singF F)|, vertex (upV (vF a₀))⟩

/-- **The pointed total space** `|ULift B(G, X)|`, based at the fibre basepoint. -/
abbrev ptE : PtSp.{1} := ⟨|SSet.uliftFunctor.{1, 0}.obj α.actionCat.singNerve|, vertex (upV ((U.incl y).app _ (vF a₀)))⟩

/-- **The pointed base** `|ULift B(G, Y)|`, based at `y`. -/
abbrev ptB : PtSp.{1} := ⟨|SSet.uliftFunctor.{1, 0}.obj β.actionCat.singNerve|, vertex (upV y)⟩

/-- The realized fibre inclusion. -/
def jPt : PtHom (ptF a₀) (U.ptE y a₀) :=
  ⟨(SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (U.incl y))).hom, (vertex_naturality _ _).symm⟩

theorem proj_incl_vF : U.proj.app _ ((U.incl y).app _ (vF a₀)) = y := by
  rw [U.proj_incl_app]
  change β.actionCat.singNerve.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from hom_zero_eq _ _, op_id, Functor.map_id_apply]

/-- The realized projection. -/
def pPt : PtHom (U.ptE y a₀) (ptB y) :=
  ⟨(SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map U.proj)).hom, by
    change SSet.toTop.map _ (vertex _) = _
    rw [← vertex_naturality]
    exact congrArg (fun z => vertex (upV z)) (U.proj_incl_vF y a₀)⟩

/-- **The strict zero composite** `p j = 0` of the realized maps. -/
theorem pPt_comp_jPt : PtHom.comp (U.pPt y a₀) (U.jPt y a₀) = PtHom.zero _ _ := by
  refine PtHom.ext (ContinuousMap.ext fun z => ?_)
  change SSet.toTop.map _ (SSet.toTop.map _ z) = vertex (upV y)
  rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply', ← Functor.map_comp, U.incl_proj]
  apply (hU _).injective
  rw [hU_nat, hU_vertex, toTop_const_apply]

/-- **The realized projection is a Serre fibration.** -/
theorem isSerreFibration_pPt : IsSerreFibration (U.pPt y a₀).toFun := by
  have h1 := isSerreFibration_of_homeomorph U.isSerreFibration_proj (hU α.actionCat.singNerve).symm
    (p' := (SSet.toTop.map U.proj).hom.comp (hU α.actionCat.singNerve : C(_, _))) (fun a => by simp)
  have h2 := isSerreFibration_comp_homeo h1 (hU β.actionCat.singNerve).symm
  convert h2 using 1
  ext z
  change SSet.toTop.map _ z = (hU _).symm (SSet.toTop.map U.proj (hU _ z))
  rw [← hU_nat, Homeomorph.symm_apply_apply]

/-- **The realized strict fibre**: `|ULift Sing F| ≃ₜ p⁻¹(b₀)`, given by the fibre inclusion. -/
def fibHomeoU : |SSet.uliftFunctor.{1, 0}.obj (singF F)| ≃ₜ fiber (U.pPt y a₀).toFun (ptB y).base :=
  ((hU (singF F)).trans (U.fibHomeo y)).trans
    ((hU α.actionCat.singNerve).symm.subtype (fun e => by
      change _ ↔ SSet.toTop.map _ ((hU _).symm e) = vertex (upV y)
      rw [← (hU β.actionCat.singNerve).injective.eq_iff, hU_nat, Homeomorph.apply_symm_apply, hU_vertex]))

theorem fibHomeoU_apply (z : |SSet.uliftFunctor.{1, 0}.obj (singF F)|) :
    (U.fibHomeoU y a₀ z : |SSet.uliftFunctor.{1, 0}.obj α.actionCat.singNerve|) =
      SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (U.incl y)) z := by
  apply (hU _).injective
  change hU _ ((hU _).symm (U.fibHomeo y (hU _ z) : |α.actionCat.singNerve|)) = _
  rw [Homeomorph.apply_symm_apply, fibHomeo_apply, hU_nat]

/-- **The canonical map to the homotopy fibre is a weak equivalence**:
`F → hofib(p)`, `z ↦ (j z, const)`, for the realized bar projection. -/
theorem isCubicalWeakEquivalence_fiberComparison :
    IsCubicalWeakEquivalence (fiberComparison (U.jPt y a₀) (U.pPt y a₀) (U.pPt_comp_jPt y a₀)) := by
  refine isCubicalWeakEquivalence_fiberComparison_of_serre _ _ _ (U.isSerreFibration_pPt y a₀) ?_
  have h : toFiber (p := (U.pPt y a₀).toFun) (ptB y).base (U.jPt y a₀).toFun
      (map_map_eq_base _ _ (U.pPt_comp_jPt y a₀)) = (U.fibHomeoU y a₀ : C(_, _)) :=
    ContinuousMap.ext fun z => Subtype.ext (U.fibHomeoU_apply y a₀ z).symm
  rw [h]
  exact isCubicalWeakEquivalence_homeomorph _

end Untwist

end Generic

section Rigid

variable (n : ℕ) (I : Fin n → ℕ)

/-- The specified fibre model `∏_t V_t`, `V_t = 𝕊^{i_t}` for `t ∈ S` and the basepoint otherwise. -/
abbrev FibX (S : Finset (Fin n)) : Type := ∀ t, (rigidFam n I S).X t

theorem fibX_empty_eq (x : FibX n I ∅) (t : Fin n) : (x t).1 = sphBase (I t) := by
  have h := (x t).2
  simpa [rigidFam, sphSet] using h

instance : Subsingleton (FibX n I ∅) :=
  ⟨fun a b => funext fun t => Subtype.ext ((fibX_empty_eq n I a t).trans (fibX_empty_eq n I b t).symm)⟩

/-- **The untwisting of the actual rigid bundle** `E_I^S → B_I = E_I^∅`: fibre coordinate `X_S^I`, base
coordinate the free `GL_I^+` factor. -/
def rigidUntwist (S : Finset (Fin n)) : Untwist (rigidGL n I S) (rigidGL n I ∅) (FibX n I S) where
  f := Prod.map (rigidRetrX S ∅) id
  hf := (continuous_rigidRetrX S ∅).prodMap continuous_id
  hfeq := rigidRetrGL_equiv S ∅
  ac a g := (rigidFam n I S).piβ.act a g.1
  hac := (continuous_piAction (rigidFam n I S).β (rigidFam n I S).hβ).comp
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  ac_one a := (rigidFam n I S).piβ.act_one a
  ac_mul a g h := (rigidFam n I S).piβ.act_mul a g.1 h.1
  r := Prod.fst
  hr := continuous_fst
  hreq _ _ := rfl
  s a y := (a, y.2)
  hs := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  f_s _ _ := Prod.ext (Subsingleton.elim _ _) rfl
  r_s _ _ := rfl
  s_rf _ := rfl

/-- The untwisting projection is the actual rigid retraction `E_I^S ⟶ E_I^∅`. -/
theorem rigidUntwist_proj (S : Finset (Fin n)) :
    (rigidUntwist n I S).proj = rigidRetrGL (I := I) S ∅ := rfl

/-- **The actual rigid projection `E_I^S ⟶ B_I` is trivial over simplices** with fibre `Sing X_S^I`. -/
theorem trivialOverSimplices_rigidRetrGL (S : Finset (Fin n)) :
    StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices (rigidRetrGL (I := I) S ∅) :=
  (rigidUntwist n I S).trivialOverSimplices

end Rigid

/-! ### The actual rigid bundle -/

section RigidFibre

open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

theorem map_singBase (A : ContArrowCat.{0}) (c : A.Ob) {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) :
    A.singNerve.map θ.op (A.singBase c (op ⦋m⦌)) = A.singBase c (op ⦋k⦌) := by
  apply (sEquiv A k).injective
  ext t
  rw [sEquiv_map]
  simp only [ContArrowCat.singBase, sEquiv]
  rfl

variable (n : ℕ) (I : Fin n → ℕ)

/-- The basepoint `∞` of every factor. -/
def bpt (S : Finset (Fin n)) : FibX n I S := fun t => ⟨sphBase (I t), sphBase_mem _ _⟩

/-- The base object `(∞, 1)` of `B_I = E_I^∅`. -/
def baseObj : (∀ t, (rigidFam n I ∅).X t) × GLPlus n I := (bpt n I ∅, 1)

/-- **The actual base vertex** of `B_I`. -/
abbrev y₀ : (rigidGL n I ∅).actionCat.singNerve _⦋0⦌ :=
  (rigidGL n I ∅).actionCat.singBase (baseObj n I) (op ⦋0⦌)

theorem x0_singBase {X : Type} [TopologicalSpace X] {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SequentialSpace G] [T2Space G] (α : ContRightAction X G) (c : X) {k : ℕ}
    (t : Simp k) : x0 (α.actionCat.singBase c (op ⦋k⦌)) t = c := by
  simp only [x0, ContinuousMap.coe_mk, ContArrowCat.singBase, sEquiv]
  rfl

/-- **The constant-label fibre inclusion**, first vertex: a fibre simplex `a` goes to the action-bar simplex with
first vertex `(a, 1)` (the identity in the free `GL_I^+` factor). -/
theorem x0_incl_rigid {k : ℕ} (S : Finset (Fin n)) (a : Untwist.singF (FibX n I S) _⦋k⦌) (t : Simp k) :
    x0 (((rigidUntwist n I S).incl (y₀ n I)).app _ a) t = (TopCat.toSSetObjEquivSet _ _ a t, 1) :=
  ((rigidUntwist n I S).x0_incl (y₀ n I) a t).trans
    (Prod.ext rfl (show (x0 (y₀ n I) (stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) t)).2 = (1 : GLPlus n I) from
      congrArg Prod.snd (x0_singBase (rigidGL n I ∅) (baseObj n I) (stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) t))))

/-- **The constant-label fibre inclusion**, labels: all labels are `1` (the degenerate base vertex). -/
theorem bundleProj_incl_rigid {k : ℕ} (S : Finset (Fin n)) (a : Untwist.singF (FibX n I S) _⦋k⦌) :
    (bundleProj (rigidGL n I S)).app _ (((rigidUntwist n I S).incl (y₀ n I)).app _ a) =
      (barCat ((∀ t, (rigidFam n I S).G t) × GLPlus n I)).singBase PUnit.unit (op ⦋k⦌) := by
  refine ((rigidUntwist n I S).bundleProj_incl (y₀ n I) a).trans ?_
  have h := (actionProj (rigidGL n I ∅)).singNerveMap_base (baseObj n I) (op ⦋0⦌)
  refine (congrArg _ h).trans ?_
  exact map_singBase _ _ _

variable (S : Finset (Fin n))

/-- `E(I, S) = |ULift B(X_S^I × GL_I^+, GL^I × GL_I^+)|`, pointed at the zero section of `y₀`. -/
abbrev Ept : PtSp.{1} := (rigidUntwist n I S).ptE (y₀ n I) (bpt n I S)
/-- `B_I = E(I, ∅)`, pointed at `y₀`. -/
abbrev Bpt : PtSp.{1} := Untwist.ptB (y₀ n I)
/-- The pointed fibre model `|ULift Sing ∏_t V_t|`. -/
abbrev Fpt : PtSp.{1} := Untwist.ptF (bpt n I S)

theorem Ept_carrier : (Ept n I S).carrier =
    SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (rigidGL n I S).actionCat.singNerve) := rfl

theorem Bpt_carrier : (Bpt n I).carrier =
    SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (rigidGL n I ∅).actionCat.singNerve) := rfl

/-- The projection is the realization of `ULift` of `rigidRetrGL S ∅`. -/
theorem pPt_toFun_eq : ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)).toFun =
    (SSet.toTop.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := I) S ∅))).hom := rfl

/-- **The strict zero composite** of the actual fibre sequence. -/
theorem rigid_zero :
    PtHom.comp ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) ((rigidUntwist n I S).jPt (y₀ n I) (bpt n I S)) =
      PtHom.zero _ _ :=
  (rigidUntwist n I S).pPt_comp_jPt _ _

/-- **The actual homotopy fibre**: `|ULift Sing ∏_t V_t| → hofib(E(I, S) → E(I, ∅))`,
`z ↦ (j z, const)`, is a cubical weak equivalence. -/
theorem isCubicalWeakEquivalence_rigidFiberComparison :
    IsCubicalWeakEquivalence (fiberComparison ((rigidUntwist n I S).jPt (y₀ n I) (bpt n I S))
      ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) (rigid_zero n I S)) :=
  (rigidUntwist n I S).isCubicalWeakEquivalence_fiberComparison _ _

/-- **The fibre model and the product of spheres**: the singular counit (after the universe lift)
`|ULift Sing ∏_t V_t| → ∏_t V_t` is a pointed cubical weak equivalence. -/
def fibCounit : C((Fpt n I S).carrier, FibX n I S) :=
  (sSetTopAdj.counit.app (TopCat.of (FibX n I S))).hom.comp
    (show C((Fpt n I S).carrier, |Untwist.singF (FibX n I S)|) from (hU (Untwist.singF (FibX n I S)) : C(_, _)))

theorem isCubicalWeakEquivalence_fibCounit : IsCubicalWeakEquivalence (fibCounit n I S) :=
  (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit _).comp
    (isCubicalWeakEquivalence_homeomorph (hU (Untwist.singF (FibX n I S))))

omit n I in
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

theorem fibCounit_base : fibCounit n I S (Fpt n I S).base = bpt n I S := by
  change (sSetTopAdj.counit.app (TopCat.of (FibX n I S))).hom
    (hU _ (vertex (upV (Untwist.vF (bpt n I S))))) = bpt n I S
  rw [hU_vertex]
  exact counit_vertex _ _

end RigidFibre

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
