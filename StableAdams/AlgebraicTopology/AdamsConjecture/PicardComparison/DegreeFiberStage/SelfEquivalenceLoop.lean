module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.FundamentalGroup.LabelEdge
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEdge.InitialSubdivisionEdge
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SharpHomotopyFiber
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.ArithmeticFractureSquare.SingRealHomotopy StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private abbrev edgeMap {K : SSet.{1}} (e : K _⦋1⦌) := SSet.yonedaEquiv.symm e
private theorem end_eval {K : SSet.{1}} (e : K _⦋1⦌) (j : Fin 2) :
    rz (edgeMap e) (endPt j) = vertex ((edgeMap e).app _ (SSet.stdSimplex.obj₀Equiv.symm j)) := by
  let v := SSet.stdSimplex.obj₀Equiv.symm j
  let c : (Δ[0] : SSet.{1}) ⟶ Δ[1] := SSet.const v
  let u := stdSimplexHomeo 0 default
  change rz (edgeMap e) (rz c u) = _
  rw [rz_comp_apply]
  change rz (SSet.const v ≫ edgeMap e) u = _
  rw [SSet.const_comp]
  exact realized_vertex_const _ _

private theorem face_eval {K : SSet.{1}} (e : K _⦋1⦌) (j : Fin 2) :
    (edgeMap e).app _ (SSet.stdSimplex.obj₀Equiv.symm j) = K.δ (1-j) e := by
  change K.map _ e = K.map _ e
  apply congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ => K.map f.op e)
  fin_cases j <;> ext i : 3 <;> fin_cases i <;> rfl

private def edgePath {K : SSet.{1}} (e : K _⦋1⦌) :
    Path (vertex (K.δ 1 e)) (vertex (K.δ 0 e)) where
  toFun t := rz (edgeMap e) (intervalHomeo t)
  continuous_toFun := (rz _).continuous.comp intervalHomeo.continuous
  source' := by rw [intervalHomeo_zero, end_eval, face_eval]; rfl
  target' := by rw [intervalHomeo_one, end_eval, face_eval]; rfl

private abbrev el {K : SSet.{1}} (v : K _⦋0⦌) : simplexCategoryOf K :=
  ULiftHom.objUp (K.elementsMk (op ⦋0⦌) v)
private abbrev vtx {K : SSet.{1}} (w : simplexCategoryOf K) :=
  vertex (K := nerve (simplexCategoryOf K)) (ComposableArrows.mk₀ w)

private def nervePath {D : Type 1} [SmallCategory D] {a b : D} (f : a ⟶ b) :
    Path (vertex (K := nerve D) (ComposableArrows.mk₀ a)) (vertex (K := nerve D) (ComposableArrows.mk₀ b)) :=
  (edgePath (K := nerve D) (ComposableArrows.mk₁ f)).cast
    (congrArg (vertex (K := nerve D)) (ComposableArrows.ext₀ rfl))
    (congrArg (vertex (K := nerve D)) (ComposableArrows.ext₀ rfl))

theorem nervePath_apply {D : Type 1} [SmallCategory D] {a b : D} (f : a ⟶ b) (t : unitInterval) :
    nervePath f t = rz (SSet.yonedaEquiv.symm
      (show (nerve D) _⦋1⦌ from ComposableArrows.mk₁ f)) (intervalHomeo t) := rfl

def subdivisionLabelPath {K : SSet.{1}} (e : K _⦋1⦌) :
    Path (vtx (el (K.δ 1 e))) (vtx (el (K.δ 0 e))) :=
  (nervePath (initialVertexArrow e)).symm.trans (nervePath (terminalVertexArrow e))

private theorem nervePath_map {D : Type 1} [SmallCategory D] {a b : D} (f : a ⟶ b)
    {K : SSet.{1}} (g : nerve D ⟶ K) (t : unitInterval) :
    rz g (nervePath f t) = edgePath (g.app _ (ComposableArrows.mk₁ f)) t := by
  change rz g (rz (edgeMap _) (intervalHomeo t)) = rz (edgeMap _) (intervalHomeo t)
  rw [rz_comp_apply]
  exact congrArg (fun h => rz h (intervalHomeo t))
    (SSet.yonedaEquiv_symm_comp (X := nerve D) (ComposableArrows.mk₁ f) g)

private theorem degenerate_edge {K : SSet.{1}} (v : K _⦋0⦌) (t : unitInterval) :
    edgePath (K.σ 0 v) t = vertex v := by
  have h : edgeMap (K.σ 0 v) = SSet.const v := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change K.map (SimplexCategory.σ 0).op v = K.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
    exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => K.map f.op v) (SimplexCategory.isTerminalZero.hom_ext _ _)
  change rz (edgeMap _) (intervalHomeo t) = _
  rw [h, const_eq_comp, ← rz_comp_apply]
  exact realized_vertex_const _ _

private theorem initial_path {K : SSet.{1}} (e : K _⦋1⦌) (t : unitInterval) :
    rz (firstVertexMap K) (nervePath (initialVertexArrow e) t) = vertex (K.δ 1 e) := by
  rw [nervePath_map]
  exact (congrArg (fun s => rz (edgeMap s) (intervalHomeo t)) (firstVertexMap_initialVertexArrow e)).trans
    (degenerate_edge _ t)

private theorem terminal_path {K : SSet.{1}} (e : K _⦋1⦌) (t : unitInterval) :
    rz (firstVertexMap K) (nervePath (terminalVertexArrow e) t) = edgePath e t := by
  rw [nervePath_map]
  exact congrArg (fun s => rz (edgeMap s) (intervalHomeo t)) (firstVertexMap_terminalVertexArrow e)

private theorem mapped_backtrack {A Y : Type 1} [TopologicalSpace A] [TopologicalSpace Y]
    {a b c : A} (f : C(A,Y)) (u : Path b a) (v : Path b c) {x y : Y} (w : Path x y)
    (hu : ∀ t, f (u t) = x) (hv : ∀ t, f (v t) = w t) :
    ∃ (ha : x = f a) (hc : y = f c),
      (((u.symm.trans v).map f.continuous).cast ha hc).Homotopic w := by
  have ha : x = f a := u.target ▸ (hu 1).symm
  have hb : x = f b := u.source ▸ (hu 0).symm
  have hc : y = f c := v.target ▸ w.target ▸ (hv 1).symm
  refine ⟨ha, hc, ?_⟩
  have l : ((u.symm.map f.continuous).cast ha hb) = Path.refl x :=
    Path.ext (funext fun t => hu _)
  have r : ((v.map f.continuous).cast hb hc) = w := Path.ext (funext hv)
  have eq : (((u.symm.trans v).map f.continuous).cast ha hc) =
      ((u.symm.map f.continuous).cast ha hb).trans ((v.map f.continuous).cast hb hc) := by
    ext t
    simp only [Path.cast_coe, Path.map_trans]
    rfl
  rw [eq,l,r]
  exact Path.Homotopic.refl_trans _

theorem subdivisionLabelPath_first {K : SSet.{1}} (e : K _⦋1⦌) :
    ∃ (ha : vertex (K.δ 1 e) = rz (firstVertexMap K) (vtx (el (K.δ 1 e))))
      (hc : vertex (K.δ 0 e) = rz (firstVertexMap K) (vtx (el (K.δ 0 e)))),
      (((subdivisionLabelPath e).map (rz (firstVertexMap K)).continuous).cast ha hc).Homotopic (edgePath e) :=
  mapped_backtrack _ _ _ _ (initial_path e) (terminal_path e)

open StableAdams.ConnectiveComplexKTheory.ContData
variable (X : SmashPow.PtSSet.{1}) (k : ℕ)
private abbrev B := (selfEqRankMonoidAction X k).actionCat.singNerve
private abbrev base := (selfEqRankMonoidAction X k).actionCat.singBase PUnit.unit (op ⦋0⦌)
private abbrev edge (g : SM X k) := SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k g)
private theorem unique_base (s : (B X k) _⦋0⦌) : s = base X k := by
  apply (TopCat.toSSetObjEquiv ((selfEqRankMonoidAction X k).actionCat.internalNerve.obj (op ⦋0⦌)) _).injective
  exact ContinuousMap.ext fun _ => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit.{2}) _ _)

def selfEqRankBarSubdivisionLabelLoop (g : SM X k) :
    Path (vtx (el (base X k))) (vtx (el (base X k))) :=
  (subdivisionLabelPath (edge X k g)).cast
    (congrArg (fun z : (B X k) _⦋0⦌ => vtx (el z)) (unique_base X k _)).symm
    (congrArg (fun z : (B X k) _⦋0⦌ => vtx (el z)) (unique_base X k _)).symm

theorem selfEqRankBarSubdivisionLabelLoop_apply (g : SM X k) (t : unitInterval) :
    selfEqRankBarSubdivisionLabelLoop X k g t =
      ((nervePath (initialVertexArrow
          (SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k g)))).symm.trans
        (nervePath (terminalVertexArrow
          (SSet.yonedaEquiv (selfEqRankMonoidLabelEdge X k g))))) t := rfl

private theorem cast_htpy {Y : Type 1} [TopologicalSpace Y] {a b a' b' : Y}
    {u v : Path a b} (h : u.Homotopic v) (ha : a' = a) (hb : b' = b) :
    (u.cast ha hb).Homotopic (v.cast ha hb) := by subst ha; subst hb; exact h

theorem selfEqRankBarSubdivisionLabelLoop_first (g : SM X k) :
    let f := rz (firstVertexMap (B X k))
    let x := vertex (K := TopCat.toSSet.obj (TopCat.of (SM X k)))
      ((TopCat.toSSetObjEquiv _ _).symm (ContinuousMap.const _ g))
    ∃ h : vertex (base X k) = f (vtx (el (base X k))),
      (((selfEqRankBarSubdivisionLabelLoop X k g).map f.continuous).cast h h).Homotopic
        (selfEqRankMonoidRealLoop X k x) := by
  intro f x
  let e := edge X k g
  obtain ⟨ha,hb,H⟩ := subdivisionLabelPath_first e
  have left := unique_base X k ((B X k).δ 1 e)
  have right := unique_base X k ((B X k).δ 0 e)
  have h : vertex (base X k) = f (vtx (el (base X k))) :=
    (congrArg vertex left).symm.trans (ha.trans (congrArg (fun z : (B X k) _⦋0⦌ => f (vtx (el z))) left))
  refine ⟨h, ?_⟩
  have H' := cast_htpy H (congrArg vertex left).symm (congrArg vertex right).symm
  have r : selfEqRankMonoidRealLoop X k x = (edgePath e).cast (congrArg vertex left).symm (congrArg vertex right).symm := by
    apply Path.ext
    funext t
    exact (selfEqRankMonoidRealLoop_label X k g t).trans
      (congrArg (fun z => rz z (intervalHomeo t)) (SSet.yonedaEquiv.symm_apply_apply _).symm)

  exact r.symm ▸ H'

end StableAdams.EvenPicardSpectrum.MayRectification
