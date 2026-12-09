module

public import StableAdams.AlgebraicTopology.Postnikov.SkeletonSection
public import StableAdams.Topology.MappingSpace.RestrictionFibration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import StableAdams.Topology.CWComplex.HomotopyType.WellPointed
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.CWComplex.HomotopyType.Attachment
public import StableAdams.Topology.CWComplex.HomotopyType.PathSpace.MappingPathSpace
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite Postnikov towers: the stages and the inductive mapping-path step

We work on a pointed, path-connected, Hausdorff CW complex `W` (CW structure on `univ`) whose base
point `w₀` is a zero-cell.  A `TowerStage W w₀ m` is a pointed space `P` with a based map
`u : W → P` such that `P` is path connected, well pointed, of pointed CW type, `u` is bijective on
`πᵢ` for `i ≤ m`, and `πᵢ P = 0` for `i > m` at every point.

`TowerStage.next` is the inductive step: for a stage `s` in degree `m`
(the step needs no lower bound on `m`),
with `S = W^{m+2}` and `Q = Q_{m+1} = T_{m+2} S` (`StableAdams.ArithmeticFractureSquare.PostnikovSkeleton`),

* the restriction of `u` to `S` extends over `Q` by the Tau Ceti killing-tower extension
  (`TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq`), giving `r : Q → P` (`TowerStage.r`);
* `r ∘ v` and `u` agree on `S`, hence are homotopic relative to `S`
  (`PostnikovSkeleton.homotopicRel_of_postnikov`), by a homotopy `H` (`TowerStage.H`);
* the next stage is the mapping-path space `M_r = {(q, γ) : γ 0 = r q}` with the unit
  `w ↦ (v w, H(-, w))` (`TowerStage.nextUnit`), and the projection `p = endpoint : M_r → P`
  (`TowerStage.proj`) satisfies `p ∘ u' = u` literally (`TowerStage.proj_comp_nextUnit`).

The endpoint map is a Hurewicz fibration for arbitrary parameter spaces
(`isHurewicz_endpointMap`; the Serre proof `Serre.isSerreFibration_endpointMap` with cubes
replaced by arbitrary parameters).
-/

open Set Topology TauCeti CategoryTheory StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PostnikovSkeleton StableAdams.ArithmeticFractureSquare.NDR
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u u₁ u₂ w

namespace StableAdams.ArithmeticFractureSquare.PostnikovTower

set_option linter.unusedSectionVars false

/-! ### Generic lemmas -/

section Generic

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence is bijective on `πᵢ`, at any point and with any based form. -/
theorem bijective_homotopyGroupMap_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y)
    {x : X} {y : Y} (h : e.toFun x = y) (i : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) e.toFun h) := by
  subst h
  exact _root_.HomotopyGroup.map_bijective_of_homotopyEquiv e x

/-- A map homotopic to a homotopy equivalence is bijective on `πᵢ`. -/
theorem bijective_homotopyGroupMap_of_homotopic (e : ContinuousMap.HomotopyEquiv X Y)
    {f : C(X, Y)} (he : e.toFun.Homotopic f) {x : X} {y : Y} (h : f x = y) (i : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) f h) := by
  obtain ⟨e', rfl⟩ := exists_homotopyEquiv_of_homotopic e f he
  exact bijective_homotopyGroupMap_of_homotopyEquiv e' h i

/-- Bijectivity of the composite with a bijective map. -/
theorem bijective_homotopyGroupMap_of_comp {Z : Type*} [TopologicalSpace Z] {g : C(Y, Z)}
    {f : C(X, Y)} {h : C(X, Z)} (hgf : g.comp f = h) {x : X} {y : Y} {z : Z} (hf : f x = y)
    (hg : g y = z) (hh : h x = z) {i : ℕ}
    (hgb : Function.Bijective (HomotopyGroup.map (N := Fin i) g hg)) :
    Function.Bijective (HomotopyGroup.map (N := Fin i) f hf) ↔
      Function.Bijective (HomotopyGroup.map (N := Fin i) h hh) := by
  rw [← HomotopyGroup.map_comp_map_of_comp_eq hgf hg hf hh]
  exact (Function.Bijective.of_comp_iff' hgb _).symm

/-- Bijectivity on `πᵢ` does not depend on the form of the base point equation. -/
theorem bijective_homotopyGroupMap_congr {f : C(X, Y)} {x : X} {y y' : Y} (h : f x = y)
    (h' : f x = y') {i : ℕ} :
    Function.Bijective (HomotopyGroup.map (N := Fin i) f h) ↔
      Function.Bijective (HomotopyGroup.map (N := Fin i) f h') := by
  subst h; subst h'; rfl

/-- `πᵢ X = 0` if `X → Y` is injective on `πᵢ` and `πᵢ Y = 0`. -/
theorem subsingleton_homotopyGroup_of_injective {f : C(X, Y)} {x : X} {y : Y} (h : f x = y)
    {i : ℕ} (hinj : Function.Injective (HomotopyGroup.map (N := Fin i) f h))
    (hY : Subsingleton (π_ i Y y)) : Subsingleton (π_ i X x) :=
  hinj.subsingleton

/-- **The endpoint map of the mapping-path space is a Hurewicz fibration**, for arbitrary
parameter spaces: a homotopy of endpoints lifts by appending it to the paths, reparametrized.
This is the proof of `Serre.isSerreFibration_endpointMap` with the cube replaced by an arbitrary
parameter space. -/
theorem isHurewicz_endpointMap {X : Type u₁} {Y : Type u₂} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : CompactTest.IsHurewicz.{w} (endpointMap f) := by
  classical
  intro T _ g H hH
  let P : (T × I) × I → Y := fun q =>
    if (q.2 : ℝ) * (1 + q.1.2) ≤ 1 then (g q.1.1).1.2 (projI ((q.2 : ℝ) * (1 + q.1.2)))
    else H (q.1.1, projI ((q.2 : ℝ) * (1 + q.1.2) - 1))
  have hP : Continuous P := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const fun q hq => ?_
    · have : Continuous fun q : (T × I) × I =>
          ((g q.1.1).1.2, projI ((q.2 : ℝ) * (1 + q.1.2))) := by
        refine Continuous.prodMk ?_ (continuous_projI.comp (by fun_prop))
        exact continuous_snd.comp (continuous_subtype_val.comp (g.continuous.comp (by fun_prop)))
      exact continuous_eval.comp this
    · exact H.continuous.comp (Continuous.prodMk (by fun_prop)
        (continuous_projI.comp (by fun_prop)))
    · rw [hq, sub_self, projI_one_eq, projI_zero_eq, hH]; rfl
  let Γ : C((T × I) × I, Y) := ⟨P, hP⟩
  have hΓ0 : ∀ q : T × I, Γ (q, 0) = f ((g q.1).1.1) := fun q => by
    show P (q, 0) = _
    simp only [P, Set.Icc.coe_zero, zero_mul, zero_le_one, ↓reduceIte, projI_zero_eq]
    exact (g q.1).2
  refine ⟨mappingPathMk f ((mappingPathPr f).comp (g.comp ⟨Prod.fst, continuous_fst⟩)) Γ hΓ0,
    fun x => mappingPath_ext rfl fun s => ?_, fun q => ?_⟩
  · show P ((x, 0), s) = _
    simp only [P, Set.Icc.coe_zero, add_zero, mul_one, s.2.2, ↓reduceIte]
    rw [projI_eq rfl]
  · obtain ⟨x, t⟩ := q
    show P ((x, t), 1) = H (x, t)
    simp only [P, Set.Icc.coe_one, one_mul]
    split_ifs with h
    · have ht : t = 0 := Subtype.ext (by simp only [Set.Icc.coe_zero]; linarith [t.2.1])
      subst ht
      simp only [Set.Icc.coe_zero, add_zero, projI_one_eq]
      exact (hH x).symm
    · congr 2
      rw [add_sub_cancel_left, projI_eq rfl]

/-- A Hausdorff CW complex structured on its whole space has CW type. -/
theorem hasCWType_of_cwComplex_univ (A : Type u) [TopologicalSpace A] [T2Space A]
    [Topology.CWComplex (univ : Set A)] : HasCWType A :=
  ⟨A, inferInstance, inferInstance, univ, inferInstance,
    ⟨(Homeomorph.Set.univ A).symm.toHomotopyEquiv⟩⟩

end Generic

/-! ### Stages -/

variable (W : Type u) [TopologicalSpace W] (w₀ : W)

/-- A stage of degree `m` of a Postnikov tower under `(W, w₀)`: a based map `u : W → P` to a path
connected, well-pointed space of pointed CW type, bijective on `πᵢ` for `i ≤ m`, with
`πᵢ P = 0` for `i > m` at every point. -/
structure TowerStage (m : ℕ) where
  /-- The stage space `P_m`. -/
  P : TopCat.{u}
  /-- Its base point. -/
  base : P
  /-- The unit `u_m : W → P_m`. -/
  unit : C(W, P)
  unit_base : unit w₀ = base
  pathConnected : PathConnectedSpace P
  wellPointed : IsClosedHEP.{u} ({base} : Set P)
  cwType : HasPointedCWType P base
  bijective : ∀ i, i ≤ m → Function.Bijective (HomotopyGroup.map (N := Fin i) unit unit_base)
  vanish : ∀ (q : P) (i : ℕ), m < i → Subsingleton (π_ i P q)

/-! ### The inductive step -/

section Step

variable {W} [T2Space W] [Topology.CWComplex (univ : Set W)] [PathConnectedSpace W]
variable {w₀} (hw₀ : ∃ j : Topology.RelCWComplex.cell (univ : Set W) 0,
  Topology.RelCWComplex.map 0 j 0 = w₀)

namespace TowerStage

variable {m : ℕ} (s : TowerStage W w₀ m)

omit [PathConnectedSpace W] in
include hw₀ in
/-- `w₀ ∈ S_{m+1} = W^{m+2}`. -/
theorem mem_S (m : ℕ) : w₀ ∈ S W m := mem_S_of_zero_cell m hw₀

/-- The restriction of the unit to `S_{m+1} = W^{m+2}`. -/
def restr : TopCat.of (S W (m + 1)) ⟶ s.P :=
  TopCat.ofHom (s.unit.comp ⟨Subtype.val, continuous_subtype_val⟩)

theorem exists_r :
    ∃ F : Q (m + 1) w₀ (mem_S hw₀ (m + 1)) ⟶ s.P,
      kill (m + 1) w₀ (mem_S hw₀ (m + 1)) ≫ F = s.restr :=
  TopCat.Hom.exists_killHomotopyGroupsIncl_comp_eq s.restr fun k hk => s.vanish _ k (by omega)

/-- The extension `r_{m+1} : Q_{m+1} → P_m` of the restriction of `u_m` to `S_{m+1}`. -/
def r : C(Q (m + 1) w₀ (mem_S hw₀ (m + 1)), s.P) := (s.exists_r hw₀).choose.hom

theorem r_kill (x : S W (m + 1)) :
    s.r hw₀ (kill (m + 1) w₀ (mem_S hw₀ (m + 1)) x) = s.unit x := by
  have h := congrArg (fun φ : TopCat.of (S W (m + 1)) ⟶ s.P => φ.hom x)
    (s.exists_r hw₀).choose_spec
  exact h

/-- `r ∘ v = u` on `S_{m+1}`. -/
theorem r_v_eq (x : W) (hx : x ∈ S W (m + 1)) :
    (s.r hw₀).comp (v (m + 1) w₀ (mem_S hw₀ (m + 1))) x = s.unit x := by
  rw [ContinuousMap.comp_apply, v_apply_of_mem _ _ _ x hx]
  exact s.r_kill hw₀ ⟨x, hx⟩

/-- The base point `q₀ = v(w₀)` of `Q_{m+1}`. -/
abbrev q₀ : Q (m + 1) w₀ (mem_S hw₀ (m + 1)) := v (m + 1) w₀ (mem_S hw₀ (m + 1)) w₀

theorem r_q₀ : s.r hw₀ (q₀ hw₀) = s.base := by
  rw [← s.unit_base]
  exact s.r_v_eq hw₀ w₀ (mem_S hw₀ (m + 1))

theorem homotopicRel :
    ((s.r hw₀).comp (v (m + 1) w₀ (mem_S hw₀ (m + 1)))).HomotopicRel s.unit (S W (m + 1)) := by
  have := s.pathConnected
  exact homotopicRel_of_postnikov s.base (fun i hi => s.vanish _ i (by omega))
    fun x hx => s.r_v_eq hw₀ x hx

/-- The homotopy `H_{m+1}` from `r ∘ v` to `u` relative to `S_{m+1}`. -/
def H : ((s.r hw₀).comp (v (m + 1) w₀ (mem_S hw₀ (m + 1)))).HomotopyRel s.unit (S W (m + 1)) :=
  (s.homotopicRel hw₀).some

/-- The family of paths `w ↦ H(-, w)`. -/
def Γ : C(W × I, s.P) := ⟨fun p => s.H hw₀ (p.2, p.1), by fun_prop⟩

/-- **The next unit** `u_{m+1}(w) = (v(w), H(-, w)) : W → M_r`. -/
def nextUnit : C(W, mappingPath (s.r hw₀)) :=
  mappingPathMk (s.r hw₀) (v (m + 1) w₀ (mem_S hw₀ (m + 1))) (s.Γ hw₀) fun w => by
    change s.H hw₀ (0, w) = _
    rw [ContinuousMap.HomotopyWith.apply_zero]
    rfl

/-- The base point `(q₀, const)` of `M_r`. -/
def nextBase : mappingPath (s.r hw₀) := mappingPathBase (s.r hw₀) (s.r_q₀ hw₀)

theorem nextUnit_base : s.nextUnit hw₀ w₀ = s.nextBase hw₀ := by
  refine mappingPath_ext rfl fun t => ?_
  change s.H hw₀ (t, w₀) = s.base
  rw [(s.H hw₀).eq_snd t (mem_S hw₀ (m + 1)), s.unit_base]

/-- **The stage map** `p_{m+1} = endpoint : M_r → P_m`. -/
def proj : C(mappingPath (s.r hw₀), s.P) := endpointMap (s.r hw₀)

/-- **The strict triangle** `p_{m+1} ∘ u_{m+1} = u_m`. -/
theorem proj_comp_nextUnit : (s.proj hw₀).comp (s.nextUnit hw₀) = s.unit := by
  ext w
  change s.H hw₀ (1, w) = s.unit w
  rw [ContinuousMap.HomotopyWith.apply_one]

theorem proj_nextBase : s.proj hw₀ (s.nextBase hw₀) = s.base := rfl

/-- The projection `M_r → Q_{m+1}` takes `u_{m+1}` to `v_{m+1}`. -/
theorem pr_comp_nextUnit :
    (mappingPathPr (s.r hw₀)).comp (s.nextUnit hw₀) = v (m + 1) w₀ (mem_S hw₀ (m + 1)) := rfl

theorem isClosedHEP_q₀ : IsClosedHEP.{u} ({q₀ hw₀} : Set (Q (m + 1) w₀ (mem_S hw₀ (m + 1)))) :=
  letI := qCW (m + 1) w₀ (mem_S hw₀ (m + 1))
  CWCat.isClosedHEP_singleton_univ _

theorem hasCWType_Q : HasCWType (Q (m + 1) w₀ (mem_S hw₀ (m + 1))) :=
  letI := qCW (m + 1) w₀ (mem_S hw₀ (m + 1))
  hasCWType_of_cwComplex_univ _

/-- **The inductive step**: the next stage `M_{r_{m+1}}` in degree `m + 1`. -/
def next : TowerStage W w₀ (m + 1) where
  P := TopCat.of (mappingPath (s.r hw₀))
  base := s.nextBase hw₀
  unit := s.nextUnit hw₀
  unit_base := s.nextUnit_base hw₀
  pathConnected := by
    have := pathConnectedSpace_Q (m + 1) w₀ (mem_S hw₀ (m + 1))
    exact pathConnectedSpace_mappingPath _
  wellPointed :=
    isClosedHEP_mappingPath_base (s.r_q₀ hw₀) (isClosedHEP_q₀ (m := m) hw₀) s.wellPointed
  cwType := MappingPathCW.hasPointedCWType_mappingPath (s.r_q₀ hw₀) (isClosedHEP_q₀ (m := m) hw₀)
    s.wellPointed (hasCWType_Q (m := m) hw₀)
  bijective i hi := by
    have hpr := bijective_homotopyGroupMap_of_homotopyEquiv
      (MappingPathCW.mappingPathHomotopyEquiv (s.r hw₀)).symm
      (x := s.nextBase hw₀) (y := q₀ hw₀) rfl i
    exact (bijective_homotopyGroupMap_of_comp (s.pr_comp_nextUnit hw₀) (s.nextUnit_base hw₀) rfl
      rfl hpr).2 ((bijective_homotopyGroupMap_congr _ _).1
        (bijective_homotopyGroupMap_v (m + 1) w₀ (mem_S hw₀ (m + 1)) hi))
  vanish q i hi := by
    have hpr := bijective_homotopyGroupMap_of_homotopyEquiv
      (MappingPathCW.mappingPathHomotopyEquiv (s.r hw₀)).symm
      (x := q) (y := (mappingPathPr (s.r hw₀)) q) rfl i
    exact subsingleton_homotopyGroup_of_injective rfl hpr.injective
      (subsingleton_homotopyGroup_Q (m + 1) w₀ (mem_S hw₀ (m + 1)) _ hi)

end TowerStage

end Step

end StableAdams.ArithmeticFractureSquare.PostnikovTower
