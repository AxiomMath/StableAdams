module

public import StableAdams.AlgebraicTopology.SimplicialCategory.EnrichedSubcategory
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Presentation
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-!
# The inner-horn thickening `B_k ⊆ T[m]`

For `m = n + 2` and an inner vertex `0 < k < m`, `B_k` is the sub-enriched category of the
thickening `T[m]` (the retained inclusion-ordered `SimplicialThickening (ULift (Fin (m + 1)))`) with
all homs equal except `B_k(0, m)`, which is the preimage of the cubical horn
`H_k = ⋃_c {t_c = 1} ∪ ⋃_{w ≠ k} {t_w = 0} ⊆ (Δ[1])^{(0, m)}` under the cube identification
`toCube`.

* `SB`, `bkData`, `Bk`: the hom subcomplexes, closure under identities and composition, the category;
* `hornFun α hα : T[r] ⥤ B_k`: the thickened ordinal map `T(α)` of a horn simplex `α`
  (`α` misses a vertex `j ≠ k`), corestricted to `B_k`;
* `iH : Λ^k[m] ⟶ N_hc B_k`, `α ↦ hornFun α`, with `iH ≫ N_hc(B_k ⊆ T[m]) = Λ ↪ Δ[m] ⟶ N_hc T[m]`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe u

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

/-! ### Cube coordinates of chains -/

section Coords

variable {J : Type u} [LinearOrder J]

lemma cst_ext {U : SimplexCategoryᵒᵖ} {s : (Δ[1] : SSet.{u}).obj U} {ε : Fin 2}
    (h : ∀ t, (stdSimplex.objEquiv s).toOrderHom t = ε) : s = cst ε U := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  exact (h t).trans rfl

lemma cv_toCube_zero {i j : J} {U : SimplexCategoryᵒᵖ} (F : (nerve (Path i j)).obj U) (w : Int i j)
    (hw : ∀ t, w.1 ∉ (F.obj t).I) : cv ((toCube i j).app U F) w = cst 0 U := by
  classical
  refine cst_ext fun t => ?_
  rw [toCube_app, ite_eq_right (hw t)]

lemma cv_toCube_one {i j : J} {U : SimplexCategoryᵒᵖ} (F : (nerve (Path i j)).obj U) (w : Int i j)
    (hw : ∀ t, w.1 ∈ (F.obj t).I) : cv ((toCube i j).app U F) w = cst 1 U := by
  classical
  refine cst_ext fun t => ?_
  rw [toCube_app, ite_eq_left (hw t)]

lemma cv_glue_lt (a c b : J) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U) (y : (Cube (Int c b)).obj U)
    (w : Int a b) (h : w.1 < c) :
    cv ((glue a c b).app U ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U)) w =
      cv x ⟨w.1, w.2.1, h⟩ := by
  change (if h : w.1 < c then _ else _) = _
  rw [dite_eq_left h]

lemma cv_glue_gt (a c b : J) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U) (y : (Cube (Int c b)).obj U)
    (w : Int a b) (h : c < w.1) :
    cv ((glue a c b).app U ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U)) w =
      cv y ⟨w.1, h, w.2.2⟩ := by
  change (if h : w.1 < c then _ else if h' : c < w.1 then _ else _) = _
  rw [dite_eq_right (not_lt.2 h.le), dite_eq_left h]

lemma cv_glue_eq (a c b : J) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U) (y : (Cube (Int c b)).obj U)
    (w : Int a b) (h : w.1 = c) :
    cv ((glue a c b).app U ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U)) w = cst 1 U := by
  change (if h : w.1 < c then _ else if h' : c < w.1 then _ else _) = _
  rw [dite_eq_right (by rw [h]; exact lt_irrefl c), dite_eq_right (by rw [h]; exact lt_irrefl c)]

/-- Composition in the thickening is `glue` on cube coordinates, elementwise. -/
lemma toCube_eComp_app (a c b : SimplicialThickening J) {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) a c).obj U) (g : (EnrichedCategory.Hom (V := SSet.{u}) c b).obj U) :
    (toCube a.as b.as).app U ((eComp SSet.{u} a c b).app U (f, g)) =
      (glue a.as c.as b.as).app U (((toCube a.as c.as).app U f, (toCube c.as b.as).app U g) :
        (Cube (Int a.as c.as) ⊗ Cube (Int c.as b.as) : SSet.{u}).obj U) :=
  congrArg (fun F => F.app U (f, g)) (toCube_comp a c b)

end Coords

/-! ### The hom subcomplexes -/

variable {n : ℕ} {k : Fin (n + 3)} (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))

/-- The non-proper pair `(0, m)`. -/
abbrev NP (a b : T.{u} (n + 2)) : Prop := a.as.down = 0 ∧ b.as.down = Fin.last (n + 2)

lemma np_iff_not_proper (a b : T.{u} (n + 2)) : NP a b ↔ ¬ Proper a.as.down b.as.down :=
  ⟨fun h hp => hp h, fun h => Classical.not_not.1 h⟩

lemma not_np_self (a : T.{u} (n + 2)) : ¬ NP a a := fun h => by
  have := h.1.symm.trans h.2
  have := congrArg Fin.val this
  simp at this

/-- **The hom subcomplex `B_k(a, b)`**: everything, except over `(0, m)` the preimage of `H_k`. -/
def SB (a b : T.{u} (n + 2)) : (EnrichedCategory.Hom (V := SSet.{u}) a b).Subcomplex where
  obj U := {x | ∀ h : NP a b, (castQ (n := n) a b h.1 h.2).app U ((toCube a.as b.as).app U x) ∈
    (hornK (kc hk0 hkm)).obj U}
  map {U V} θ x hx := fun h => by
    have e1 := NatTrans.naturality_apply (toCube a.as b.as) θ x
    have e2 := NatTrans.naturality_apply (castQ (n := n) a b h.1 h.2) θ ((toCube a.as b.as).app U x)
    have e : (castQ (n := n) a b h.1 h.2).app V ((toCube a.as b.as).app V
        ((EnrichedCategory.Hom (V := SSet.{u}) a b).map θ x)) =
        (Qc.{u} n).map θ ((castQ (n := n) a b h.1 h.2).app U ((toCube a.as b.as).app U x)) :=
      (congrArg _ e1).trans e2
    rw [e]
    exact (hornK (kc hk0 hkm)).map θ (hx h)

lemma mem_SB_of_proper {a b : T.{u} (n + 2)} (hp : ¬ NP a b) {U : SimplexCategoryᵒᵖ}
    (x : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) : x ∈ (SB hk0 hkm a b).obj U :=
  fun h => absurd h hp

lemma cv_castQ (a b : T.{u} (n + 2)) (ha : a.as.down = 0) (hb : b.as.down = Fin.last (n + 2))
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a.as b.as)).obj U) (w : Co.{u} n) :
    cv ((castQ (n := n) a b ha hb).app U x) w =
      cv x ⟨w.1, by change a.as.down < w.1.down; rw [ha]; exact w.2.1,
        by change w.1.down < b.as.down; rw [hb]; exact w.2.2⟩ := rfl

/-- The coordinate `c` of `(0, m)` of an interior vertex. -/
def coC (c : Fin (n + 3)) (h0 : 0 < c) (hT : c < Fin.last (n + 2)) : Co.{u} n := ⟨ULift.up c, h0, hT⟩

lemma SB_comp_mem (a b c : T.{u} (n + 2)) (U : SimplexCategoryᵒᵖ)
    (f : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) (g : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj U)
    (hf : f ∈ (SB hk0 hkm a b).obj U) (hg : g ∈ (SB hk0 hkm b c).obj U) :
    (eComp SSet.{u} a b c).app U (f, g) ∈ (SB hk0 hkm a c).obj U := by
  intro h
  rw [mem_hornK]
  rcases (Fin.zero_le b.as.down).lt_or_eq with hb0 | hb0
  · rcases (Fin.le_last b.as.down).lt_or_eq with hbT | hbT
    · -- the middle object is interior: positive face
      refine Or.inl ⟨coC b.as.down hb0 hbT, ?_⟩
      rw [cv_castQ, toCube_eComp_app]
      exact cv_glue_eq _ _ _ _ _ _ rfl
    · -- `b = m`: the first factor is over `(0, m)`
      have hnp : NP a b := ⟨h.1, hbT⟩
      have hf' := hf hnp
      rw [mem_hornK] at hf'
      rcases hf' with ⟨w, hw⟩ | ⟨w, hwk, hw⟩
      · refine Or.inl ⟨w, ?_⟩
        rw [cv_castQ, toCube_eComp_app, cv_glue_lt]
        · exact hw
        · change w.1.down < b.as.down; rw [hbT]; exact w.2.2
      · refine Or.inr ⟨w, hwk, ?_⟩
        rw [cv_castQ, toCube_eComp_app, cv_glue_lt]
        · exact hw
        · change w.1.down < b.as.down; rw [hbT]; exact w.2.2
  · -- `b = 0`: the second factor is over `(0, m)`
    have hnp : NP b c := ⟨hb0.symm, h.2⟩
    have hg' := hg hnp
    rw [mem_hornK] at hg'
    rcases hg' with ⟨w, hw⟩ | ⟨w, hwk, hw⟩
    · refine Or.inl ⟨w, ?_⟩
      rw [cv_castQ, toCube_eComp_app, cv_glue_gt]
      · exact hw
      · change b.as.down < w.1.down; rw [← hb0]; exact w.2.1
    · refine Or.inr ⟨w, hwk, ?_⟩
      rw [cv_castQ, toCube_eComp_app, cv_glue_gt]
      · exact hw
      · change b.as.down < w.1.down; rw [← hb0]; exact w.2.1

/-- The hom data of `B_k`. -/
def bkData : SubHomData (T.{u} (n + 2)) where
  S := SB hk0 hkm
  id_mem a U := mem_SB_of_proper hk0 hkm (not_np_self a) _
  comp_mem := SB_comp_mem hk0 hkm

/-- **The inner-horn thickening `B_k`.** -/
abbrev Bk : Type u := Sub (bkData.{u} (n := n) hk0 hkm)

/-! ### Horn simplices land in `B_k` -/

lemma tf_mem_SB {r : ℕ} (α : ⦋r⦌ ⟶ ⦋n + 2⦌) (hα : Adm k α) (a b : T.{u} r) {U : SimplexCategoryᵒᵖ}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U) :
    ((RigidificationAdjunction.tf α).map a b).app U p ∈ (SB hk0 hkm ((RigidificationAdjunction.tf α).obj a) ((RigidificationAdjunction.tf α).obj b)).obj U := by
  intro h
  obtain ⟨j, hjk, hj⟩ := hα
  have hj0 : 0 < j := by
    rcases (Fin.zero_le j).lt_or_eq with hj0 | hj0
    · exact hj0
    · exact absurd (h.1.trans hj0) (hj a.as.down)
  have hjT : j < Fin.last (n + 2) := by
    rcases (Fin.le_last j).lt_or_eq with hjT | hjT
    · exact hjT
    · exact absurd (h.2.trans hjT.symm) (hj b.as.down)
  rw [mem_hornK]
  refine Or.inr ⟨coC j hj0 hjT, fun e => hjk (congrArg (fun w : Co.{u} n => w.1.down) e), ?_⟩
  rw [cv_castQ]
  refine cv_toCube_zero _ _ fun t ht => ?_
  obtain ⟨s, -, hs⟩ := ht
  exact hj s.down (congrArg ULift.down hs)

/-- **The thickened map of a horn simplex, corestricted to `B_k`.** -/
def hornFun {r : ℕ} (α : ⦋r⦌ ⟶ ⦋n + 2⦌) (hα : Adm k α) :
    EnrichedFunctor SSet.{u} (T.{u} r) (Bk hk0 hkm) where
  obj t := ⟨(RigidificationAdjunction.tf α).obj t⟩
  map a b := Subcomplex.lift ((RigidificationAdjunction.tf α).map a b) (by
    rintro U _ ⟨p, rfl⟩
    exact tf_mem_SB hk0 hkm α hα a b p)
  map_id a := by
    ext U z
    exact Subtype.ext (congrArg (fun F => F.app U z) ((RigidificationAdjunction.tf α).map_id a))
  map_comp a b c := by
    ext U fg
    exact Subtype.ext (congrArg (fun F => F.app U fg) ((RigidificationAdjunction.tf α).map_comp a b c))

lemma hornFun_incl {r : ℕ} (α : ⦋r⦌ ⟶ ⦋n + 2⦌) (hα : Adm k α) :
    (hornFun hk0 hkm α hα).comp SSet.{u} (Sub.incl _) = RigidificationAdjunction.tf α := rfl

lemma hornFun_reidx {r r' : ℕ} (φ : ⦋r'⦌ ⟶ ⦋r⦌) (α : ⦋r⦌ ⟶ ⦋n + 2⦌) (hα : Adm k α) :
    hornFun hk0 hkm (φ ≫ α) (adm_comp φ hα) = (RigidificationAdjunction.tf φ).comp SSet.{u} (hornFun hk0 hkm α hα) := by
  refine Sub.ext_of_comp_incl _ ?_
  rw [hornFun_incl]
  change RigidificationAdjunction.tf (φ ≫ α) = (RigidificationAdjunction.tf φ).comp SSet.{u} (RigidificationAdjunction.tf α)
  rw [RigidificationAdjunction.tf, show (φ ≫ α).toOrderHom.uliftMap = α.toOrderHom.uliftMap.comp φ.toOrderHom.uliftMap from rfl,
    SimplicialThickening.functor_comp]

lemma adm_of_mem_horn {r : ℕ} (s : (Δ[n + 2] : SSet.{u}) _⦋r⦌) (hs : s ∈ (horn.{u} (n + 2) k).obj _) :
    Adm k (stdSimplex.objEquiv s) := by
  rw [mem_horn_iff_notMem_range] at hs
  obtain ⟨j, hjk, hj⟩ := hs
  exact ⟨j, hjk, fun i e => hj ⟨i, e⟩⟩

/-- **The horn into the coherent nerve of `B_k`**: `α ↦ T(α)` corestricted. -/
def iH : (horn.{u} (n + 2) k : SSet.{u}) ⟶ hcNerve.{u, u} (Bk hk0 hkm) where
  app U := ↾fun θ => hornFun hk0 hkm (stdSimplex.objEquiv θ.1) (adm_of_mem_horn θ.1 θ.2)
  naturality U V φ := by
    ext θ
    exact hornFun_reidx hk0 hkm φ.unop (stdSimplex.objEquiv θ.1) (adm_of_mem_horn θ.1 θ.2)

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
