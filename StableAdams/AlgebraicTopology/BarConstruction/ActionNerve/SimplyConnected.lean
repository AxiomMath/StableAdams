module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
import Mathlib.Algebra.Order.PUnit
import Mathlib.CategoryTheory.Presentable.IsDiscrete
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.SingularComplex
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalIteratedRealization
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simple connectivity of singular action bars `B_sing(X ⋊ G)` (combinatorial fundamental groupoid)

For a continuous right action `α` of a path-connected topological group `G` on a simply connected space `X`,
`|B_sing(X ⋊ G)|` is simply connected (`BarSC.sc_singNerve`, universe-one form `BarSC.sc_singNerveU`).

Proof, through the realization comparison `FreeGroupoid (ho K) ≌ Π|K|` (`sc_of_freeGroupoid`):
* the action-nerve face formulas in `toLevel` coordinates (`face2`, `ofLevel_levelMap_δ`) and on
  singular simplices (`mkS`, `map_δ_mkS`);
* the constant-label map `iota : Sing X ⟶ B_sing(X ⋊ G)` (bijective on vertices);
* four explicit `2`-simplices `tau1`–`tau4` (faces `tau1_d0`, …, `tau4_d2`) writing every edge
  `t ↦ (x t, g t)` as a composite of constant-label edges, using a path in `G` from `1`
  (`goodE_norm`, `goodE_const`, `goodE_label`, `goodE_edgeU`, `goodE_all`);
* generic arrow-image closure (`ImgArr`, `imgArr_comp`, `imgArr_inv`, `thin_of_imgArr`) and
  `singEquiv` for `Sing X` (`thin_D`, `nonempty_D`).

Specializations to the single factors `fGL i b` (right action of `GL_i` on `sphSet i b`): `sc_fGL` (given
`SimplyConnectedSpace (sphSet i b)`), unconditionally `sc_fGL_false` (basepoint factor, every `i`) and `sc_fGL_zero`
(`SphT 0` a point).

Not here: simple connectivity of the sphere factor `sphSet (k+1) true ≅ (ℂ^{k+1})⁺`.
-/

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

namespace BarSC

/-- **Simple connectivity of a realization from its combinatorial fundamental groupoid**: if the free groupoid of
`ho K` has exactly one morphism between any two objects, `|K|` is simply connected
(`realizationEquiv`). -/
theorem sc_of_freeGroupoid (K : SSet.{0}) (hne : Nonempty (K _⦋0⦌))
    (hu : ∀ a b : FreeGroupoid K.HomotopyCategory, Nonempty (a ⟶ b) ∧ Subsingleton (a ⟶ b)) :
    SimplyConnectedSpace (SSet.toTop.obj K) := by
  let E := StableAdams.EtaleHomotopyType.Realization.realizationEquiv K
  rw [simply_connected_iff_unique_homotopic]
  obtain ⟨k⟩ := hne
  refine ⟨⟨StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex k⟩, fun x y => ?_⟩
  obtain ⟨a, ⟨ea⟩⟩ : ∃ a, Nonempty (E.functor.obj a ≅ FundamentalGroupoid.mk x) :=
    ⟨E.inverse.obj (FundamentalGroupoid.mk x), ⟨E.counitIso.app _⟩⟩
  obtain ⟨b, ⟨eb⟩⟩ : ∃ b, Nonempty (E.functor.obj b ≅ FundamentalGroupoid.mk y) :=
    ⟨E.inverse.obj (FundamentalGroupoid.mk y), ⟨E.counitIso.app _⟩⟩
  let e : (a ⟶ b) ≃ (FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y) :=
    E.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr ea eb)
  obtain ⟨hn, hs⟩ := hu a b
  obtain ⟨f⟩ := hn
  exact ⟨{ default := e f, uniq := fun g => e.symm.injective (Subsingleton.elim _ _) }⟩

variable {X G : Type} [TopologicalSpace X] [TopologicalSpace G] [Group G] (α : ContRightAction X G)

/-- The bar face formulas `d₀(x; a, b) = (xa; b)`, `d₁ = (x; ab)`, `d₂ = (x; a)`. -/
def face2 (i : Fin 3) (p : X × (Fin 2 → G)) : X × (Fin 1 → G) :=
  if i = 0 then (α.act p.1 (p.2 0), fun _ => p.2 1)
  else if i = 1 then (p.1, fun _ => p.2 0 * p.2 1) else (p.1, fun _ => p.2 0)

lemma toLevel_obj {n : ℕ} (p : X × (Fin n → G)) (j : Fin (n + 1)) :
    (α.toLevel p).obj j = α.vertex p.1 p.2 j := rfl

lemma label_map {n : ℕ} (p : X × (Fin n → G)) (j : Fin n) (f : (j.castSucc : Fin (n + 1)) ⟶ j.succ) :
    (show X × G from (((α.toLevel p).map f : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 = p.2 j := by
  have : f = homOfLE (Fin.castSucc_le_succ j) := Subsingleton.elim _ _
  subst this
  exact congrArg Prod.snd (α.toLevel_map'_succ p j)

lemma label_comp {n : ℕ} (F : α.actionCat.Level n) {a b c : Fin (n + 1)} (f : a ⟶ b) (g : b ⟶ c) :
    (show X × G from ((F.map (f ≫ g) : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 =
      (show X × G from ((F.map f : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 *
        (show X × G from ((F.map g : _ ⟶ _) : ArrowCat.Hom _ _ _).val).2 := by
  rw [F.map_comp]
  rfl

lemma ofLevel_levelMap_δ (i : Fin 3) (p : X × (Fin 2 → G)) :
    α.ofLevel (α.actionCat.levelMap (SimplexCategory.δ i) (α.toLevel p)) = face2 α i p := by
  obtain ⟨x, g⟩ := p
  fin_cases i
  · refine Prod.ext ?_ (funext fun j => ?_)
    · change α.vertex x g 1 = _
      simp [face2, ContRightAction.vertex, ContRightAction.pprod]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      change (show X × G from (((α.toLevel (x, g)).map (homOfLE (by decide : (1 : Fin 3) ≤ 2)) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val).2 = _
      rw [label_map α (x, g) 1]
      simp [face2]
  · refine Prod.ext ?_ (funext fun j => ?_)
    · change α.vertex x g 0 = _
      simp [face2, ContRightAction.vertex, ContRightAction.pprod, α.act_one]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      change (show X × G from (((α.toLevel (x, g)).map (homOfLE (by decide : (0 : Fin 3) ≤ 2)) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val).2 = _
      rw [show (homOfLE (by decide : (0 : Fin 3) ≤ 2)) =
        homOfLE (by decide : (0 : Fin 3) ≤ 1) ≫ homOfLE (by decide : (1 : Fin 3) ≤ 2) from Subsingleton.elim _ _,
        label_comp, label_map α (x, g) 0, label_map α (x, g) 1]
      simp [face2]
  · refine Prod.ext ?_ (funext fun j => ?_)
    · change α.vertex x g 0 = _
      simp [face2, ContRightAction.vertex, ContRightAction.pprod, α.act_one]
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      change (show X × G from (((α.toLevel (x, g)).map (homOfLE (by decide : (0 : Fin 3) ≤ 1)) : _ ⟶ _) :
        ArrowCat.Hom _ _ _).val).2 = _
      rw [label_map α (x, g) 0]
      simp [face2]

section Simplices

variable [IsTopologicalGroup G] (hα : Continuous fun p : X × G => α.act p.1 p.2)

include hα in
theorem continuous_face2 (i : Fin 3) : Continuous (face2 α i) := by
  fin_cases i
  · exact (hα.comp (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))).prodMk
      (continuous_pi fun _ => (continuous_apply 1).comp continuous_snd)
  · exact continuous_fst.prodMk (continuous_pi fun _ =>
      ((continuous_apply 0).comp continuous_snd).mul ((continuous_apply 1).comp continuous_snd))
  · exact continuous_fst.prodMk (continuous_pi fun _ => (continuous_apply 0).comp continuous_snd)

omit [IsTopologicalGroup G] in
theorem continuous_toLevel_comp {q : ℕ} (u : C(stdSimplex ℝ (Fin (q + 1)), X × (Fin q → G))) :
    Continuous fun s => α.toLevel (u s) :=
  α.continuous_toLevel.comp
    ((StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (stdSimplex ℝ (Fin (q + 1))) _ u).1 u.continuous)

/-- The simplex of the singular action bar with coordinates `u : Δ^q → X × G^q`. -/
def mkS {q : ℕ} (u : C(stdSimplex ℝ (Fin (q + 1)), X × (Fin q → G))) : α.actionCat.singNerve _⦋q⦌ :=
  (TopCat.toSSetObjEquivSet (α.actionCat.internalNerve.obj (Opposite.op ⦋q⦌)) (Opposite.op ⦋q⦌)).symm
    ⟨fun s => α.toLevel (u s), continuous_toLevel_comp α u⟩

/-- The face coordinates of a `2`-simplex. -/
def faceU (i : Fin 3) (u : C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G))) : C(stdSimplex ℝ (Fin 2), X × (Fin 1 → G)) :=
  ⟨fun z => face2 α i (u (stdSimplex.map (SimplexCategory.δ i) z)),
    (continuous_face2 α hα i).comp (u.continuous.comp (stdSimplex.continuous_map _))⟩

theorem map_δ_mkS (i : Fin 3) (u : C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G))) :
    α.actionCat.singNerve.map (SimplexCategory.δ i).op (mkS α u) = mkS α (faceU α hα i u) := by
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext z
  change α.actionCat.levelMap (SimplexCategory.δ i) (α.toLevel (u (stdSimplex.map (SimplexCategory.δ i) z))) =
    α.toLevel (face2 α i (u (stdSimplex.map (SimplexCategory.δ i) z)))
  rw [← ofLevel_levelMap_δ, α.toLevel_ofLevel]

omit [IsTopologicalGroup G] in
lemma stdSimplex_zero_eq (z : stdSimplex ℝ (Fin 1)) : z = stdSimplex.vertex 0 := Subsingleton.elim _ _

omit [IsTopologicalGroup G] in
lemma toLevel_one (x : X) (n : ℕ) : α.toLevel (x, fun _ => 1) = α.actionCat.constString x n := by
  rw [← α.toLevel_ofLevel (α.actionCat.constString x n)]
  rfl

omit [IsTopologicalGroup G] in
theorem continuous_constString (n : ℕ) : Continuous fun x : X => α.actionCat.constString x n := by
  have := α.cgX
  rw [ContArrowCat.continuous_toLevel_iff]
  exact (continuous_pi fun _ => continuous_id).prodMk (continuous_pi fun _ => α.actionCat.continuous_ident)

/-- The constant strings `x ↦ (x, 1, …, 1)`, levelwise. -/
def cst (Δ : SimplexCategoryᵒᵖ) : TopCat.of X ⟶ α.actionCat.internalNerve.obj Δ :=
  TopCat.ofHom ⟨fun x => α.actionCat.constString x Δ.unop.len, continuous_constString α _⟩

/-- **The constant-label map** `ι : Sing X ⟶ B_sing(X ⋊ G)`. -/
def iota : TopCat.toSSet.obj (TopCat.of X) ⟶ α.actionCat.singNerve where
  app Δ := TypeCat.ofHom fun σ => (TopCat.toSSet.map (cst α Δ)).app Δ σ
  naturality _ _ _ := rfl

/-- Coordinate maps `Δ² → Δ¹`: `(s₀, s₁ + s₂)`, `(s₀ + s₁, s₂)`, `(s₀ + s₂, s₁)`. -/
def σA : Fin 3 → Fin 2 := ![0, 1, 1]
def σB : Fin 3 → Fin 2 := ![0, 0, 1]
def σC : Fin 3 → Fin 2 := ![0, 1, 0]

lemma σA_δ2 : σA ∘ ⇑(SimplexCategory.δ (n := 1) 2) = id := by funext j; fin_cases j <;> rfl
lemma σA_δ0 : σA ∘ ⇑(SimplexCategory.δ (n := 1) 0) = fun _ => 1 := by funext j; fin_cases j <;> rfl
lemma σA_δ1 : σA ∘ ⇑(SimplexCategory.δ (n := 1) 1) = id := by funext j; fin_cases j <;> rfl
lemma σB_δ0 : σB ∘ ⇑(SimplexCategory.δ (n := 1) 0) = id := by funext j; fin_cases j <;> rfl
lemma σB_δ1 : σB ∘ ⇑(SimplexCategory.δ (n := 1) 1) = id := by funext j; fin_cases j <;> rfl
lemma σC_δ2 : σC ∘ ⇑(SimplexCategory.δ (n := 1) 2) = id := by funext j; fin_cases j <;> rfl
lemma σC_δ1 : σC ∘ ⇑(SimplexCategory.δ (n := 1) 1) = fun _ => 0 := by funext j; fin_cases j <;> rfl

omit [IsTopologicalGroup G] in
lemma map_map_id {f : Fin 3 → Fin 2} {θ : Fin 2 → Fin 3} (h : f ∘ θ = id) (z : stdSimplex ℝ (Fin 2)) :
    stdSimplex.map f (stdSimplex.map θ z) = z := by
  rw [stdSimplex.map_comp_apply, h, stdSimplex.map_id_apply]

omit [IsTopologicalGroup G] in
lemma map_map_const {f : Fin 3 → Fin 2} {θ : Fin 2 → Fin 3} {v : Fin 2} (h : f ∘ θ = fun _ => v)
    (z : stdSimplex ℝ (Fin 2)) : stdSimplex.map f (stdSimplex.map θ z) = stdSimplex.vertex v := by
  rw [stdSimplex.map_comp_apply, h]
  have h' : (fun _ : Fin 2 => v) = (fun _ : Fin 1 => v) ∘ (fun _ : Fin 2 => (0 : Fin 1)) := rfl
  rw [h', ← stdSimplex.map_comp_apply, Subsingleton.elim (stdSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) z)
    (stdSimplex.vertex 0), stdSimplex.map_vertex]

/-- The edge coordinates `t ↦ (x t, g t)`. -/
def edgeU (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    C(stdSimplex ℝ (Fin 2), X × (Fin 1 → G)) :=
  ⟨fun z => (x z, fun _ => g z), x.continuous.prodMk (continuous_pi fun _ => g.continuous)⟩

/-- The point maps `Δ² → Δ¹` along `σA`, `σB`, `σC`. -/
def ptM (f : Fin 3 → Fin 2) : C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 2)) :=
  ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩

abbrev v0 : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 0
abbrev v1 : stdSimplex ℝ (Fin 2) := stdSimplex.vertex 1

/-- **R1**: `(x, g) = (x, 1) ∘ (x(1), g)`. -/
def tau1 (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G)) :=
  ⟨fun s => (x (ptM σA s), ![1, g (ptM σB s)]),
    (x.continuous.comp (ptM σA).continuous).prodMk (continuous_pi fun j => by
      fin_cases j
      · exact continuous_const
      · exact g.continuous.comp (ptM σB).continuous)⟩

lemma tau1_d2 (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 2 (tau1 x g) = edgeU x 1 := by
  ext z
  · simp [faceU, face2, tau1, edgeU, ptM, map_map_id σA_δ2]
  · simp [faceU, face2, tau1, edgeU]

lemma tau1_d0 (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 0 (tau1 x g) = edgeU (ContinuousMap.const _ (x v1)) g := by
  ext z
  · simp [faceU, face2, tau1, edgeU, ptM, map_map_const σA_δ0, α.act_one]
  · simp [faceU, face2, tau1, edgeU, ptM, map_map_id σB_δ0]

lemma tau1_d1 (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 1 (tau1 x g) = edgeU x g := by
  ext z
  · simp [faceU, face2, tau1, edgeU, ptM, map_map_id σA_δ1]
  · simp [faceU, face2, tau1, edgeU, ptM, map_map_id σB_δ1]

/-- **R2**: `(y, g) = (y, g₀) ∘ (y g₀, g₀⁻¹ g)`. -/
def tau2 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) : C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G)) :=
  ⟨fun s => (y, ![g v0, (g v0)⁻¹ * g (ptM σB s)]),
    continuous_const.prodMk (continuous_pi fun j => by
      fin_cases j
      · exact continuous_const
      · exact continuous_const.mul (g.continuous.comp (ptM σB).continuous))⟩

lemma tau2_d2 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 2 (tau2 y g) = edgeU (ContinuousMap.const _ y) (ContinuousMap.const _ (g v0)) := by
  ext z
  · simp [faceU, face2, tau2, edgeU]
  · simp [faceU, face2, tau2, edgeU]

lemma tau2_d0 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 0 (tau2 y g) = edgeU (ContinuousMap.const _ (α.act y (g v0)))
      ⟨fun z => (g v0)⁻¹ * g z, continuous_const.mul g.continuous⟩ := by
  ext z
  · simp [faceU, face2, tau2, edgeU]
  · simp [faceU, face2, tau2, edgeU, ptM, map_map_id σB_δ0]

lemma tau2_d1 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 1 (tau2 y g) = edgeU (ContinuousMap.const _ y) g := by
  ext z
  · simp [faceU, face2, tau2, edgeU]
  · simp [faceU, face2, tau2, edgeU, ptM, map_map_id σB_δ1]

/-- **R3**: `(y, k(1))` (constant label) `= (y, k)` for a path `k` (degenerate third face). -/
def tau3 (y : X) (k : C(stdSimplex ℝ (Fin 2), G)) : C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G)) :=
  ⟨fun s => (y, ![k (ptM σA s), (k (ptM σA s))⁻¹ * k v1]),
    continuous_const.prodMk (continuous_pi fun j => by
      fin_cases j
      · exact k.continuous.comp (ptM σA).continuous
      · exact (k.continuous.comp (ptM σA).continuous).inv.mul continuous_const)⟩

lemma tau3_d2 (y : X) (k : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 2 (tau3 y k) = edgeU (ContinuousMap.const _ y) k := by
  ext z
  · simp [faceU, face2, tau3, edgeU]
  · simp [faceU, face2, tau3, edgeU, ptM, map_map_id σA_δ2]

lemma tau3_d0 (y : X) (k : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 0 (tau3 y k) = edgeU (ContinuousMap.const _ (α.act y (k v1))) 1 := by
  ext z
  · simp [faceU, face2, tau3, edgeU, ptM, map_map_const σA_δ0]
  · simp [faceU, face2, tau3, edgeU, ptM, map_map_const σA_δ0]

lemma tau3_d1 (y : X) (k : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 1 (tau3 y k) = edgeU (ContinuousMap.const _ y) (ContinuousMap.const _ (k v1)) := by
  ext z
  · simp [faceU, face2, tau3, edgeU]
  · simp [faceU, face2, tau3, edgeU, ptM, map_map_id σA_δ1]

/-- **R4**: a normalized label path `(y, g)`, `g(0) = 1`, is the constant-label edge `t ↦ (y g(t), 1)`. -/
def tau4 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) : C(stdSimplex ℝ (Fin 3), X × (Fin 2 → G)) :=
  ⟨fun s => (α.act y (g (ptM σC s)), ![(g (ptM σC s))⁻¹ * g (ptM σA s), 1]),
    (hα.comp (continuous_const.prodMk (g.continuous.comp (ptM σC).continuous))).prodMk
      (continuous_pi fun j => by
        fin_cases j
        · exact (g.continuous.comp (ptM σC).continuous).inv.mul (g.continuous.comp (ptM σA).continuous)
        · exact continuous_const)⟩

lemma tau4_d2 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 2 (tau4 α hα y g) = edgeU ⟨fun z => α.act y (g z), hα.comp (continuous_const.prodMk g.continuous)⟩ 1 := by
  ext z
  · simp [faceU, face2, tau4, edgeU, ptM, map_map_id σC_δ2]
  · simp [faceU, face2, tau4, edgeU, ptM, map_map_id σC_δ2, map_map_id σA_δ2]

lemma tau4_d0 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    faceU α hα 0 (tau4 α hα y g) = edgeU (ContinuousMap.const _ (α.act y (g v1))) 1 := by
  ext z
  · simp [faceU, face2, tau4, edgeU, ptM, map_map_const σA_δ0, ← α.act_mul]
  · simp [faceU, face2, tau4, edgeU]

lemma tau4_d1 (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) (hg : g v0 = 1) :
    faceU α hα 1 (tau4 α hα y g) = edgeU (ContinuousMap.const _ y) g := by
  ext z
  · simp [faceU, face2, tau4, edgeU, ptM, map_map_const σC_δ1, hg, α.act_one]
  · simp [faceU, face2, tau4, edgeU, ptM, map_map_const σC_δ1, map_map_id σA_δ1, hg]

omit [IsTopologicalGroup G] in
lemma mkS_edgeU_one (x : C(stdSimplex ℝ (Fin 2), X)) :
    mkS α (edgeU x 1) = (iota α).app _ ((TopCat.toSSetObjEquivSet (TopCat.of X) _).symm x) := by
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext z
  exact toLevel_one α (x z) 1

omit [IsTopologicalGroup G] in
lemma iota_zero_injective : Function.Injective ((iota α).app (Opposite.op ⦋0⦌)) := by
  intro σ σ' h
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext z
  have h' := congrArg (fun t => (TopCat.toSSetObjEquivSet _ _ t) z) h
  exact congrArg (fun L : α.actionCat.Level 0 => (L.obj 0 : X)) h'

omit [IsTopologicalGroup G] in
lemma iota_zero_surjective : Function.Surjective ((iota α).app (Opposite.op ⦋0⦌)) := by
  intro v
  refine ⟨(TopCat.toSSetObjEquivSet (TopCat.of X) _).symm
    (ContinuousMap.const _ ((TopCat.toSSetObjEquivSet _ _ v (stdSimplex.vertex 0)).obj 0)), ?_⟩
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext z
  refine ComposableArrows.ext₀ ?_
  change _ = ((TopCat.toSSetObjEquivSet _ _ v z).obj 0 : X)
  rw [stdSimplex_zero_eq z]
  rfl

end Simplices

section Generic

variable {D C : Type*} [Groupoid D] [Groupoid C] (F : D ⥤ C)

/-- The arrows of `C` that are images of arrows of `D`. -/
def ImgArr : Set (Arrow C) := {a | ∃ (x y : D) (ψ : x ⟶ y), a = Arrow.mk (F.map ψ)}

lemma imgArr_comp (hF : Function.Injective F.obj) {a b c : C} (f : a ⟶ b) (g : b ⟶ c)
    (hf : Arrow.mk f ∈ ImgArr F) (hg : Arrow.mk g ∈ ImgArr F) : Arrow.mk (f ≫ g) ∈ ImgArr F := by
  obtain ⟨x, y, ψ, h1⟩ := hf
  obtain ⟨x', y', χ, h2⟩ := hg
  rw [Arrow.mk_eq_mk_iff] at h1 h2
  obtain ⟨hx, hy, rfl⟩ := h1
  obtain ⟨hx', hy', rfl⟩ := h2
  subst hx hy'
  obtain rfl : y = x' := hF (hy.symm.trans hx')
  subst hy
  exact ⟨x, y', ψ ≫ χ, by simp⟩

lemma imgArr_inv {a b : C} (f : a ⟶ b) (hf : Arrow.mk f ∈ ImgArr F) : Arrow.mk (inv f) ∈ ImgArr F := by
  obtain ⟨x, y, ψ, h1⟩ := hf
  rw [Arrow.mk_eq_mk_iff] at h1
  obtain ⟨hx, hy, rfl⟩ := h1
  subst hx hy
  exact ⟨y, x, inv ψ, by simp⟩

lemma thin_of_imgArr (hF : Function.Injective F.obj) (hD : ∀ x y : D, Subsingleton (x ⟶ y))
    (hall : ∀ (a b : C) (f : a ⟶ b), Arrow.mk f ∈ ImgArr F) (a b : C) : Subsingleton (a ⟶ b) := by
  refine ⟨fun f f' => ?_⟩
  obtain ⟨x, y, ψ, h1⟩ := hall a b f
  obtain ⟨x', y', ψ', h2⟩ := hall a b f'
  rw [Arrow.mk_eq_mk_iff] at h1 h2
  obtain ⟨hx, hy, rfl⟩ := h1
  obtain ⟨hx', hy', rfl⟩ := h2
  obtain rfl : x = x' := hF (hx.symm.trans hx')
  obtain rfl : y = y' := hF (hy.symm.trans hy')
  rw [Subsingleton.elim ψ ψ']

end Generic

section Groupoid

variable [IsTopologicalGroup G] (hα : Continuous fun p : X × G => α.act p.1 p.2)

/-- `ho(ι)` on free groupoids. -/
abbrev FF : FreeGroupoid (TopCat.toSSet.obj (TopCat.of X)).HomotopyCategory ⥤
    FreeGroupoid α.actionCat.singNerve.HomotopyCategory :=
  FreeGroupoid.map (SSet.mapHomotopyCategory (iota α))

omit [IsTopologicalGroup G] in
lemma FF_obj_injective : Function.Injective (FF α).obj := by
  intro a b h
  rw [FreeGroupoid.eq_mk a, FreeGroupoid.eq_mk b] at h ⊢
  have h1 := FreeGroupoid.of_obj_bijective.1 h
  obtain ⟨x, hx⟩ := SSet.Truncated.HomotopyCategory.mk_surjective a.as.as
  obtain ⟨y, hy⟩ := SSet.Truncated.HomotopyCategory.mk_surjective b.as.as
  rw [← hx, ← hy] at h1 ⊢
  have h2 := congrArg (fun z : SSet.Truncated.HomotopyCategory _ => z.as.as) h1
  exact congrArg _ (congrArg _ (iota_zero_injective α h2))

/-- Edges whose free-groupoid arrows are `ι`-images. -/
def GoodE (s : α.actionCat.singNerve _⦋1⦌) : Prop :=
  ∀ (v w) (e : ((SSet.truncation 2).obj α.actionCat.singNerve).Edge v w), e.edge = s →
    Arrow.mk (FreeGroupoid.homMk (SSet.Truncated.HomotopyCategory.homMk e)) ∈ ImgArr (FF α)

omit [IsTopologicalGroup G] in
lemma goodE_iota (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) : GoodE α ((iota α).app _ σ) := by
  intro v w e he
  let e' := SSet.Truncated.Edge.mk' (X := (SSet.truncation 2).obj (TopCat.toSSet.obj (TopCat.of X))) σ
  refine ⟨_, _, FreeGroupoid.homMk (SSet.Truncated.HomotopyCategory.homMk e'), ?_⟩
  exact congrArg (FreeGroupoid.of _).mapArrow.obj
    (SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk e (e'.map ((SSet.truncation 2).map (iota α))) he)

omit [IsTopologicalGroup G] in
lemma goodE_comp (τ : α.actionCat.singNerve _⦋2⦌)
    (h2 : GoodE α (α.actionCat.singNerve.map (SimplexCategory.δ 2).op τ))
    (h0 : GoodE α (α.actionCat.singNerve.map (SimplexCategory.δ 0).op τ)) :
    GoodE α (α.actionCat.singNerve.map (SimplexCategory.δ 1).op τ) := by
  intro v w e he
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, h, hs⟩ :=
    SSet.Truncated.Edge.CompStruct.exists_of_simplex (X := (SSet.truncation 2).obj α.actionCat.singNerve) τ
  have hc := SSet.Truncated.HomotopyCategory.homMk_comp_homMk h
  have h02 : e₀₂.edge = α.actionCat.singNerve.map (SimplexCategory.δ 1).op τ := by rw [← h.d₁, hs]; rfl
  have h01 : e₀₁.edge = α.actionCat.singNerve.map (SimplexCategory.δ 2).op τ := by rw [← h.d₂, hs]; rfl
  have h12 : e₁₂.edge = α.actionCat.singNerve.map (SimplexCategory.δ 0).op τ := by rw [← h.d₀, hs]; rfl
  have ha : Arrow.mk (FreeGroupoid.homMk (SSet.Truncated.HomotopyCategory.homMk e)) =
      Arrow.mk (FreeGroupoid.homMk (SSet.Truncated.HomotopyCategory.homMk e₀₁) ≫
        FreeGroupoid.homMk (SSet.Truncated.HomotopyCategory.homMk e₁₂)) := by
    rw [← Functor.map_comp, hc]
    exact congrArg (FreeGroupoid.of _).mapArrow.obj
      (SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk e e₀₂ (he.trans h02.symm))
  rw [ha]
  exact imgArr_comp (FF α) (FF_obj_injective α) _ _ (h2 _ _ e₀₁ h01) (h0 _ _ e₁₂ h12)

include hα in
lemma goodE_norm (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) (hg : g v0 = 1) :
    GoodE α (mkS α (edgeU (ContinuousMap.const _ y) g)) := by
  have := goodE_comp α (mkS α (tau4 α hα y g))
    (by rw [map_δ_mkS α hα, tau4_d2, mkS_edgeU_one]; exact goodE_iota α _)
    (by rw [map_δ_mkS α hα, tau4_d0, mkS_edgeU_one]; exact goodE_iota α _)
  rwa [map_δ_mkS α hα, tau4_d1 α hα y g hg] at this

lemma homeo_v0 : stdSimplexHomeomorphUnitInterval (v0 : stdSimplex ℝ (Fin 2)) = 0 := rfl

lemma homeo_v1 : stdSimplexHomeomorphUnitInterval (v1 : stdSimplex ℝ (Fin 2)) = 1 := rfl

include hα in
lemma goodE_const [PathConnectedSpace G] (y : X) (a : G) :
    GoodE α (mkS α (edgeU (ContinuousMap.const _ y) (ContinuousMap.const _ a))) := by
  let γ : Path (1 : G) a := PathConnectedSpace.somePath 1 a
  let k : C(stdSimplex ℝ (Fin 2), G) := γ.toContinuousMap.comp (stdSimplexHomeomorphUnitInterval : C(stdSimplex ℝ (Fin 2), unitInterval))
  have hk0 : k v0 = 1 := by
    change γ (stdSimplexHomeomorphUnitInterval v0) = 1
    rw [homeo_v0, γ.source]
  have hk1 : k v1 = a := by
    change γ (stdSimplexHomeomorphUnitInterval v1) = a
    rw [homeo_v1, γ.target]
  have := goodE_comp α (mkS α (tau3 y k))
    (by rw [map_δ_mkS α hα, tau3_d2]; exact goodE_norm α hα y k hk0)
    (by rw [map_δ_mkS α hα, tau3_d0, mkS_edgeU_one]; exact goodE_iota α _)
  rwa [map_δ_mkS α hα, tau3_d1, hk1] at this

include hα in
lemma goodE_label [PathConnectedSpace G] (y : X) (g : C(stdSimplex ℝ (Fin 2), G)) :
    GoodE α (mkS α (edgeU (ContinuousMap.const _ y) g)) := by
  have := goodE_comp α (mkS α (tau2 y g))
    (by rw [map_δ_mkS α hα, tau2_d2]; exact goodE_const α hα y (g v0))
    (by rw [map_δ_mkS α hα, tau2_d0]; exact goodE_norm α hα _ _ (by simp))
  rwa [map_δ_mkS α hα, tau2_d1] at this

include hα in
lemma goodE_edgeU [PathConnectedSpace G] (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)) :
    GoodE α (mkS α (edgeU x g)) := by
  have := goodE_comp α (mkS α (tau1 x g))
    (by rw [map_δ_mkS α hα, tau1_d2, mkS_edgeU_one]; exact goodE_iota α _)
    (by rw [map_δ_mkS α hα, tau1_d0]; exact goodE_label α hα _ _)
  rwa [map_δ_mkS α hα, tau1_d1] at this

omit [IsTopologicalGroup G] in
/-- Every `1`-simplex of the singular action bar has coordinates `t ↦ (x t, g t)`. -/
lemma exists_edgeU (s : α.actionCat.singNerve _⦋1⦌) :
    ∃ (x : C(stdSimplex ℝ (Fin 2), X)) (g : C(stdSimplex ℝ (Fin 2), G)), s = mkS α (edgeU x g) := by
  let L : C(stdSimplex ℝ (Fin 2), α.actionCat.Level 1) :=
    TopCat.toSSetObjEquivSet (α.actionCat.internalNerve.obj (Opposite.op ⦋1⦌)) (Opposite.op ⦋1⦌) s
  have hL : Continuous fun z => (show X × (Fin 1 → G) from α.ofLevel (L z)) :=
    continuous_kspace_val.comp (α.continuous_ofLevel.comp L.continuous)
  refine ⟨⟨fun z => (α.ofLevel (L z)).1, continuous_fst.comp hL⟩,
    ⟨fun z => (α.ofLevel (L z)).2 0, (continuous_apply 0).comp (continuous_snd.comp hL)⟩, ?_⟩
  apply (TopCat.toSSetObjEquivSet _ _).injective
  ext z
  change L z = α.toLevel ((α.ofLevel (L z)).1, fun _ => (α.ofLevel (L z)).2 0)
  rw [show (fun _ : Fin 1 => (α.ofLevel (L z)).2 0) = (α.ofLevel (L z)).2 from
    funext fun j => congrArg _ (Subsingleton.elim _ _), Prod.mk.eta, α.toLevel_ofLevel]

include hα in
lemma goodE_all [PathConnectedSpace G] (s : α.actionCat.singNerve _⦋1⦌) : GoodE α s := by
  obtain ⟨x, g, rfl⟩ := exists_edgeU α s
  exact goodE_edgeU α hα x g

include hα in
/-- **Every arrow of the free groupoid of `ho B_sing(X ⋊ G)` is an `ι`-image.** -/
lemma all_imgArr [PathConnectedSpace G] (a b : FreeGroupoid α.actionCat.singNerve.HomotopyCategory)
    (f : a ⟶ b) : Arrow.mk f ∈ ImgArr (FF α) := by
  refine FreeGroupoid.hom_rec (motive := fun _ _ f => Arrow.mk f ∈ ImgArr (FF α)) ?_ ?_ ?_ f
  · intro x y f
    refine SSet.Truncated.HomotopyCategory.hom_rec
      (motive := fun f => Arrow.mk (FreeGroupoid.homMk f) ∈ ImgArr (FF α)) ?_ ?_ f
    · intro x y e
      exact goodE_all α hα e.edge _ _ e rfl
    · intro x y z f g hf hg
      change Arrow.mk ((FreeGroupoid.of _).map (f ≫ g)) ∈ _
      rw [Functor.map_comp]
      exact imgArr_comp (FF α) (FF_obj_injective α) _ _ hf hg
  · intro x y f hf
    exact imgArr_inv (FF α) f hf
  · intro x y z f g hf hg
    exact imgArr_comp (FF α) (FF_obj_injective α) f g hf hg

omit [IsTopologicalGroup G] in
lemma thin_D [SimplyConnectedSpace X] (x y : FreeGroupoid (TopCat.toSSet.obj (TopCat.of X)).HomotopyCategory) :
    Subsingleton (x ⟶ y) := by
  let E := StableAdams.EtaleHomotopyType.Realization.singEquiv (TopCat.of X)
  have hu := (simply_connected_iff_unique_homotopic X).1 inferInstance
  obtain ⟨u⟩ := hu.2 (E.functor.obj x).as (E.functor.obj y).as
  exact ⟨fun f g => E.fullyFaithfulFunctor.map_injective (@Subsingleton.elim _ (@Unique.instSubsingleton _ u) _ _)⟩

omit [IsTopologicalGroup G] in
lemma nonempty_D [PathConnectedSpace X] (x y : FreeGroupoid (TopCat.toSSet.obj (TopCat.of X)).HomotopyCategory) :
    Nonempty (x ⟶ y) := by
  let E := StableAdams.EtaleHomotopyType.Realization.singEquiv (TopCat.of X)
  obtain ⟨p⟩ : Nonempty (Path (E.functor.obj x).as (E.functor.obj y).as) :=
    ⟨PathConnectedSpace.somePath _ _⟩
  exact ⟨E.fullyFaithfulFunctor.preimage (Path.Homotopic.Quotient.mk p)⟩

omit [IsTopologicalGroup G] in
lemma FF_obj_surjective : Function.Surjective (FF α).obj := by
  intro a
  rw [FreeGroupoid.eq_mk a]
  obtain ⟨v, hv⟩ := SSet.Truncated.HomotopyCategory.mk_surjective a.as.as
  obtain ⟨σ, rfl⟩ := iota_zero_surjective α v
  exact ⟨FreeGroupoid.mk (SSet.Truncated.HomotopyCategory.mk σ), by rw [← hv]; rfl⟩

include hα in
/-- **The singular action bar `B_sing(X ⋊ G)` is simply connected** for a simply connected `X` and a
path-connected topological group `G`. -/
theorem sc_singNerve [PathConnectedSpace G] [SimplyConnectedSpace X] :
    SimplyConnectedSpace (SSet.toTop.obj α.actionCat.singNerve) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine sc_of_freeGroupoid _ ⟨(iota α).app _ ((TopCat.toSSetObjEquivSet (TopCat.of X) _).symm
    (ContinuousMap.const _ x₀))⟩ fun a b => ⟨?_, thin_of_imgArr (FF α) (FF_obj_injective α) thin_D
      (all_imgArr α hα) a b⟩
  obtain ⟨a', rfl⟩ := FF_obj_surjective α a
  obtain ⟨b', rfl⟩ := FF_obj_surjective α b
  obtain ⟨f⟩ := nonempty_D a' b'
  exact ⟨(FF α).map f⟩

end Groupoid

/-- Simple connectivity transfers along a homeomorphism (any universes). -/
theorem sc_of_homeomorph {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B)
    [SimplyConnectedSpace B] : SimplyConnectedSpace A :=
  e.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance

/-- A nonempty subsingleton space is simply connected. -/
theorem sc_of_subsingleton (A : Type*) [TopologicalSpace A] [Nonempty A] [Subsingleton A] :
    SimplyConnectedSpace A := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  have : Unique A := ⟨⟨a⟩, fun _ => Subsingleton.elim _ _⟩
  exact sc_of_homeomorph (Homeomorph.homeomorphOfUnique A PUnit)

/-- **The universe-one realization of `B_sing(X ⋊ G)` is simply connected.** -/
theorem sc_singNerveU [IsTopologicalGroup G] (hα : Continuous fun p : X × G => α.act p.1 p.2)
    [PathConnectedSpace G] [SimplyConnectedSpace X] :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj α.actionCat.singNerve)) := by
  have := sc_singNerve α hα
  exact sc_of_homeomorph (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.realULiftHomeo.{1, 0} α.actionCat.singNerve)

end BarSC

open StableAdams.ConnectiveComplexKTheory in
/-- **Single-factor simple connectivity** for `B_sing(sphSet i b ⋊ GL_i)` (`fGL i b`), given that the
factor space `sphSet i b` is simply connected. -/
theorem sc_fGL (i : ℕ) (b : Bool) [SimplyConnectedSpace (sphSet i b)] :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (fGL i b).actionCat.singNerve)) :=
  BarSC.sc_singNerveU (fGL i b) (continuous_fGL i b)

open StableAdams.ConnectiveComplexKTheory in
/-- **The basepoint factor** (`b = false`): `B_sing({∞} ⋊ GL_i)` is simply connected, every `i`. -/
theorem sc_fGL_false (i : ℕ) :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (fGL i false).actionCat.singNerve)) := by
  have : Nonempty (sphSet i false) := ⟨⟨sphBase i, sphBase_mem i false⟩⟩
  have : Subsingleton (sphSet i false) :=
    ⟨fun a b => Subtype.ext ((show a.1 = sphBase i from a.2).trans (show b.1 = sphBase i from b.2).symm)⟩
  have := BarSC.sc_of_subsingleton (sphSet i false)
  exact sc_fGL i false

open StableAdams.ConnectiveComplexKTheory in
/-- **The rank-zero factor** (`i = 0`, `SphT 0` a point): simply connected for both `b`. -/
theorem sc_fGL_zero (b : Bool) :
    SimplyConnectedSpace (SSet.toTop.obj (SSet.uliftFunctor.{1, 0}.obj (fGL 0 b).actionCat.singNerve)) := by
  have : Nonempty (sphSet 0 b) := ⟨⟨sphBase 0, sphBase_mem 0 b⟩⟩
  have : Subsingleton (sphSet 0 b) := ⟨fun a b => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
  have := BarSC.sc_of_subsingleton (sphSet 0 b)
  exact sc_fGL 0 b

end StableAdams.ArithmeticFractureSquare.DiskSphere
