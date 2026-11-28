module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Presentation
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Bounded
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.Flag

@[expose] public section

/-!
# The right cone `Rⁿ = Δ[n + 1] / Δ[n]`

`RC n` is the simplicial set obtained from `Δ[n + 1]` by collapsing the initial face
`Δ[n] = d_{n+1} Δ[n + 1]` to a point. Concretely an `m`-simplex is either the base point `none`,
or an ordinal map `g : ⦋m⦌ ⟶ ⦋n + 1⦌` whose last value is the tip `n + 1`; an operator `θ` acts
by precomposition, collapsing to the base point when the composite misses the tip.

* `r0 n` (the base point) and `r1 n` (the tip) are the two vertices;
* `vtx_ts_tip`, `vtx_ts_base`: the vertices of the simplex of a tip map;
* `ts_nonDeg_iff`: a tip simplex is nondegenerate iff its map is injective;
  `bp_degenerate`: the base point is degenerate in positive dimension;
* `rcF`: the cosimplicial structure `θ : ⦋n'⦌ ⟶ ⦋n⦌ ↦ RC n' ⟶ RC n` (through `θ ⊕ tip`).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

universe u

/-- Ordinal maps `U ⟶ ⦋n + 1⦌` hitting the tip at the last vertex. -/
abbrev TipMap (n : ℕ) (U : SimplexCategory) : Type :=
  {g : U ⟶ ⦋n + 1⦌ // g.toOrderHom (Fin.last U.len) = Fin.last (n + 1)}

lemma TipMap.ext {n : ℕ} {U : SimplexCategory} {g g' : TipMap n U} (h : g.1 = g'.1) : g = g' :=
  Subtype.ext h

/-- Precomposition, collapsing to the base point when the tip is missed. -/
def rcMap {n : ℕ} {U V : SimplexCategory} (θ : V ⟶ U) : Option (TipMap n U) → Option (TipMap n V)
  | none => none
  | some g =>
      if h : (θ ≫ g.1).toOrderHom (Fin.last V.len) = Fin.last (n + 1) then some ⟨θ ≫ g.1, h⟩
      else none

lemma rcMap_none {n : ℕ} {U V : SimplexCategory} (θ : V ⟶ U) : rcMap (n := n) θ none = none := rfl

lemma rcMap_some_pos {n : ℕ} {U V : SimplexCategory} (θ : V ⟶ U) (g : TipMap n U)
    (h : (θ ≫ g.1).toOrderHom (Fin.last V.len) = Fin.last (n + 1)) :
    rcMap θ (some g) = some ⟨θ ≫ g.1, h⟩ := by
  simp only [rcMap, h, ↓reduceDIte]

lemma rcMap_some_neg {n : ℕ} {U V : SimplexCategory} (θ : V ⟶ U) (g : TipMap n U)
    (h : ¬ (θ ≫ g.1).toOrderHom (Fin.last V.len) = Fin.last (n + 1)) :
    rcMap θ (some g) = none := by
  simp only [rcMap, h, ↓reduceDIte]

lemma rcMap_id {n : ℕ} {U : SimplexCategory} (x : Option (TipMap n U)) : rcMap (𝟙 U) x = x := by
  rcases x with _ | g
  · rfl
  · rw [rcMap_some_pos _ _ (by simpa using g.2)]
    congr 1
    exact TipMap.ext (Category.id_comp _)

lemma rcMap_comp {n : ℕ} {U V W : SimplexCategory} (θ : V ⟶ U) (θ' : W ⟶ V)
    (x : Option (TipMap n U)) : rcMap θ' (rcMap θ x) = rcMap (θ' ≫ θ) x := by
  rcases x with _ | g
  · rfl
  · by_cases h : (θ ≫ g.1).toOrderHom (Fin.last V.len) = Fin.last (n + 1)
    · rw [rcMap_some_pos _ _ h]
      by_cases h' : (θ' ≫ θ ≫ g.1).toOrderHom (Fin.last W.len) = Fin.last (n + 1)
      · rw [rcMap_some_pos θ' ⟨θ ≫ g.1, h⟩ h', rcMap_some_pos (θ' ≫ θ) g (by simpa [Category.assoc] using h')]
        exact congrArg some (TipMap.ext (Category.assoc _ _ _).symm)
      · rw [rcMap_some_neg θ' ⟨θ ≫ g.1, h⟩ h', rcMap_some_neg (θ' ≫ θ) g (by simpa [Category.assoc] using h')]
    · rw [rcMap_some_neg _ _ h, rcMap_none]
      symm
      refine rcMap_some_neg _ _ fun h' => h ?_
      have hm : (θ ≫ g.1).toOrderHom (θ'.toOrderHom (Fin.last W.len)) ≤
          (θ ≫ g.1).toOrderHom (Fin.last V.len) := (θ ≫ g.1).toOrderHom.monotone (Fin.le_last _)
      have h'' : (θ ≫ g.1).toOrderHom (θ'.toOrderHom (Fin.last W.len)) = Fin.last (n + 1) := by
        simpa [Category.assoc] using h'
      rw [h''] at hm
      exact le_antisymm (Fin.le_last _) hm

/-- The simplices of the right cone (in universe `u`). -/
structure RCS (n : ℕ) (U : SimplexCategory) : Type u where
  /-- the underlying tip map or base point -/
  down : Option (TipMap n U)

/-- **The right cone `Rⁿ = Δ[n + 1] / Δ[n]`.** -/
abbrev RC (n : ℕ) : SSet.{u} where
  obj U := RCS.{u} n U.unop
  map θ := ↾fun x => RCS.mk (rcMap θ.unop x.down)
  map_id U := ConcreteCategory.hom_ext _ _ fun x => congrArg RCS.mk (rcMap_id x.down)
  map_comp θ θ' := ConcreteCategory.hom_ext _ _ fun x =>
    congrArg RCS.mk (rcMap_comp θ.unop θ'.unop x.down).symm

variable {n : ℕ}

lemma RC_map_down {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (RC.{u} n).obj U) :
    ((RC.{u} n).map θ x).down = rcMap θ.unop x.down := rfl

/-- The base point (degree `m`). -/
def bp (n m : ℕ) : (RC.{u} n) _⦋m⦌ := RCS.mk none

/-- The simplex of a tip map. -/
def ts {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg : g.toOrderHom (Fin.last m) = Fin.last (n + 1)) :
    (RC.{u} n) _⦋m⦌ := RCS.mk (some ⟨g, hg⟩)

/-- **The base vertex** `r0`. -/
abbrev r0 (n : ℕ) : (RC.{u} n) _⦋0⦌ := bp n 0

/-- **The tip vertex** `r1`. -/
def r1 (n : ℕ) : (RC.{u} n) _⦋0⦌ :=
  ts (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))) rfl

/-- The top simplex `ι ∈ Rⁿ_{n+1}`. -/
def topR (n : ℕ) : (RC.{u} n) _⦋n + 1⦌ := ts (𝟙 _) rfl

lemma r0_ne_r1 : r0.{u} n ≠ r1 n := by
  intro h
  have h' := congrArg RCS.down h
  simp [bp, ts, r1] at h'

lemma map_bp {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) : (RC.{u} n).map θ.op (bp n m) = bp n k := rfl

lemma map_ts_pos {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg)
    (h : (θ ≫ g).toOrderHom (Fin.last k) = Fin.last (n + 1)) :
    (RC.{u} n).map θ.op (ts g hg) = ts (θ ≫ g) h :=
  congrArg RCS.mk (rcMap_some_pos θ ⟨g, hg⟩ h)

lemma map_ts_neg {m k : ℕ} (θ : ⦋k⦌ ⟶ ⦋m⦌) (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg)
    (h : ¬ (θ ≫ g).toOrderHom (Fin.last k) = Fin.last (n + 1)) :
    (RC.{u} n).map θ.op (ts g hg) = bp n k :=
  congrArg RCS.mk (rcMap_some_neg θ ⟨g, hg⟩ h)

lemma ts_eq {m : ℕ} {g g' : ⦋m⦌ ⟶ ⦋n + 1⦌} (h : g = g') (hg hg') : ts.{u} g hg = ts g' hg' := by
  subst h; rfl

lemma ts_ne_bp {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) : ts.{u} g hg ≠ bp n m := by
  intro h
  have h' := congrArg RCS.down h
  simp [bp, ts, r1] at h'

lemma cases_simplex {m : ℕ} (x : (RC.{u} n) _⦋m⦌) :
    x = bp n m ∨ ∃ (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg : _), x = ts g hg := by
  obtain ⟨_ | ⟨g, hg⟩⟩ := x
  · exact Or.inl rfl
  · exact Or.inr ⟨g, hg, rfl⟩

/-! ### Vertices -/

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm

lemma vtx_bp {m : ℕ} (a : StableAdams.SectionedFibrationClassification.Binerve.T.{u} m) : vtx (RC.{u} n) (bp n m) a = r0 n := rfl

lemma vtx_ts_tip {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) (a : StableAdams.SectionedFibrationClassification.Binerve.T.{u} m)
    (ha : g.toOrderHom a.as.down = Fin.last (n + 1)) : vtx (RC.{u} n) (ts g hg) a = r1 n := by
  unfold vtx
  rw [map_ts_pos _ _ _ (by simpa using ha)]
  refine ts_eq ?_ _ _
  ext t : 3
  simpa using ha

lemma vtx_ts_base {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) (a : StableAdams.SectionedFibrationClassification.Binerve.T.{u} m)
    (ha : g.toOrderHom a.as.down ≠ Fin.last (n + 1)) : vtx (RC.{u} n) (ts g hg) a = r0 n := by
  unfold vtx
  rw [map_ts_neg _ _ _ (by simpa using ha)]

/-! ### Nondegenerate simplices -/

lemma bp_degenerate (m : ℕ) : bp.{u} n (m + 1) ∈ (RC.{u} n).degenerate (m + 1) :=
  ⟨0, by omega, SimplexCategory.const _ _ 0, ⟨bp n 0, rfl⟩⟩

lemma not_nonDeg_bp (m : ℕ) : bp.{u} n (m + 1) ∉ (RC.{u} n).nonDegenerate (m + 1) :=
  fun h => h (bp_degenerate m)

lemma ts_inj {m : ℕ} {g g' : ⦋m⦌ ⟶ ⦋n + 1⦌} {hg hg'} (h : ts.{u} g hg = ts g' hg') : g = g' := by
  have := congrArg RCS.down h
  simp only [ts, Option.some.injEq] at this
  exact congrArg Subtype.val this

lemma ts_degenerate_iff {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) :
    ts.{u} g hg ∈ (RC.{u} n).degenerate m ↔ ¬ Function.Injective g.toOrderHom := by
  constructor
  · rintro ⟨k, hk, f, y, hy⟩ hinj
    rcases cases_simplex y with rfl | ⟨g', hg', rfl⟩
    · exact ts_ne_bp g hg hy.symm
    · by_cases h : (f ≫ g').toOrderHom (Fin.last m) = Fin.last (n + 1)
      · rw [map_ts_pos _ _ _ h] at hy
        have e := ts_inj hy
        have hf : Function.Injective f.toOrderHom := by
          intro a b hab
          apply hinj
          rw [← e]
          change g'.toOrderHom (f.toOrderHom a) = g'.toOrderHom (f.toOrderHom b)
          rw [hab]
        have := Fintype.card_le_of_injective _ hf
        simp only [Fintype.card_fin] at this
        omega
      · rw [map_ts_neg _ _ _ h] at hy
        exact ts_ne_bp g hg hy.symm
  · intro hinj
    obtain ⟨r, p, i, hp, hi, hfac⟩ := exists_epi_mono g
    have hr : r < m := by
      rcases (SimplexCategory.len_le_of_epi p).lt_or_eq with h | h
      · exact h
      · exfalso
        change r = m at h
        subst h
        apply hinj
        rw [← hfac, SimplexCategory.eq_id_of_epi p, Category.id_comp]
        exact inj_of_mono i
    have hil : i.toOrderHom (Fin.last r) = Fin.last (n + 1) := by
      rw [← epi_last p, ← hg, ← hfac]; rfl
    refine ⟨r, hr, p, ts i hil, ?_⟩
    rw [map_ts_pos _ _ _ (by rw [hfac]; exact hg)]
    exact ts_eq hfac _ _

lemma ts_nonDeg_iff {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) :
    ts.{u} g hg ∈ (RC.{u} n).nonDegenerate m ↔ Function.Injective g.toOrderHom := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, ts_degenerate_iff, not_not]

/-! ### The cosimplicial structure -/

/-- `θ ⊕ tip` on vertices. -/
def extF {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : Fin (n' + 2) → Fin (n + 2) :=
  Fin.lastCases (Fin.last _) fun t => (θ.toOrderHom t).castSucc

@[simp] lemma extF_last {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : extF θ (Fin.last _) = Fin.last _ :=
  Fin.lastCases_last

@[simp] lemma extF_castSucc {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (t : Fin (n' + 1)) :
    extF θ t.castSucc = (θ.toOrderHom t).castSucc :=
  Fin.lastCases_castSucc _

lemma extF_mono {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : Monotone (extF θ) := by
  intro s t hst
  induction t using Fin.lastCases with
  | last => rw [extF_last]; exact Fin.le_last _
  | cast t =>
    induction s using Fin.lastCases with
    | last => exact absurd hst (not_le.2 (Fin.castSucc_lt_last t))
    | cast s =>
      rw [extF_castSucc, extF_castSucc]
      exact Fin.castSucc_le_castSucc_iff.2 (θ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.1 hst))

/-- `θ ⊕ tip : ⦋n' + 1⦌ ⟶ ⦋n + 1⦌`. -/
def extT {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : ⦋n' + 1⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨extF θ, extF_mono θ⟩

lemma extT_apply {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (t : Fin (n' + 2)) :
    (extT θ).toOrderHom t = extF θ t := rfl

lemma extT_last {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    (extT θ).toOrderHom (Fin.last (n' + 1)) = Fin.last (n + 1) := extF_last θ

lemma extT_castSucc {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (t : Fin (n' + 1)) :
    (extT θ).toOrderHom t.castSucc = (θ.toOrderHom t).castSucc := extF_castSucc θ t

lemma extT_id : extT (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext t : 3
  change extF (𝟙 ⦋n⦌) t = t
  induction t using Fin.lastCases with
  | last => rw [extF_last]
  | cast t => rw [extF_castSucc]; rfl

lemma extT_comp {n' n'' : ℕ} (θ : ⦋n''⦌ ⟶ ⦋n'⦌) (θ' : ⦋n'⦌ ⟶ ⦋n⦌) :
    extT (θ ≫ θ') = extT θ ≫ extT θ' := by
  ext t : 3
  change extF (θ ≫ θ') t = extF θ' (extF θ t)
  induction t using Fin.lastCases with
  | last => rw [extF_last, extF_last, extF_last]
  | cast t => rw [extF_castSucc, extF_castSucc, extF_castSucc]; rfl

/-- `RC θ : RC n' ⟶ RC n`, postcomposition with `θ ⊕ tip`. -/
def rcF {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : RC.{u} n' ⟶ RC.{u} n where
  app U := ↾fun x => RCS.mk (match x.down with
    | none => none
    | some g => some ⟨g.1 ≫ extT θ, by
        change (extT θ).toOrderHom (g.1.toOrderHom _) = _
        rw [g.2, extT_last]⟩)
  naturality U V φ := by
    ext x
    obtain ⟨_ | ⟨g, hg⟩⟩ := x
    · rfl
    · change RCS.mk _ = RCS.mk _
      congr 1
      by_cases h : (φ.unop ≫ g).toOrderHom (Fin.last _) = Fin.last (n' + 1)
      · change (match rcMap φ.unop (some ⟨g, hg⟩) with
          | none => none
          | some g => some ⟨g.1 ≫ extT θ, _⟩) = rcMap φ.unop (some ⟨g ≫ extT θ, _⟩)
        rw [rcMap_some_pos _ _ h, rcMap_some_pos _ _ (by
          change (extT θ).toOrderHom ((φ.unop ≫ g).toOrderHom _) = _
          rw [h, extT_last])]
        rfl
      · change (match rcMap φ.unop (some ⟨g, hg⟩) with
          | none => none
          | some g => some ⟨g.1 ≫ extT θ, _⟩) = rcMap φ.unop (some ⟨g ≫ extT θ, _⟩)
        rw [rcMap_some_neg _ _ h, rcMap_some_neg]
        intro h'
        apply h
        have hlt : ((φ.unop ≫ g).toOrderHom (Fin.last _)).val < n' + 1 + 1 :=
          ((φ.unop ≫ g).toOrderHom (Fin.last _)).isLt
        by_contra hne
        have hv : ((φ.unop ≫ g).toOrderHom (Fin.last _)).val < n' + 1 := by
          have : ((φ.unop ≫ g).toOrderHom (Fin.last _)).val ≠ n' + 1 :=
            fun e => hne (Fin.ext (by simpa using e))
          omega
        obtain ⟨w, hw⟩ : ∃ w : Fin (n' + 1),
            (φ.unop ≫ g).toOrderHom (Fin.last _) = w.castSucc := ⟨⟨_, hv⟩, Fin.ext rfl⟩
        have : (φ.unop ≫ g ≫ extT θ).toOrderHom (Fin.last _) = Fin.last (n + 1) := h'
        change (extT θ).toOrderHom ((φ.unop ≫ g).toOrderHom _) = _ at this
        rw [hw, extT_castSucc] at this
        exact Fin.castSucc_ne_last _ this

lemma rcF_bp {n' m : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : (rcF.{u} θ).app _ (bp n' m) = bp n m := rfl

lemma rcF_ts {n' m : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (g : ⦋m⦌ ⟶ ⦋n' + 1⦌) (hg) :
    (rcF.{u} θ).app _ (ts g hg) = ts (g ≫ extT θ) (by
      change (extT θ).toOrderHom (g.toOrderHom _) = _
      rw [hg, extT_last]) := rfl

lemma rcF_id : rcF.{u} (𝟙 ⦋n⦌) = 𝟙 _ := by
  ext U x
  obtain ⟨_ | ⟨g, hg⟩⟩ := x
  · rfl
  · change RCS.mk (some _) = RCS.mk (some _)
    congr 2
    exact TipMap.ext (by change g ≫ extT (𝟙 _) = g; rw [extT_id, Category.comp_id])

lemma rcF_comp {n' n'' : ℕ} (θ : ⦋n''⦌ ⟶ ⦋n'⦌) (θ' : ⦋n'⦌ ⟶ ⦋n⦌) :
    rcF.{u} (θ ≫ θ') = rcF θ ≫ rcF θ' := by
  ext U x
  obtain ⟨_ | ⟨g, hg⟩⟩ := x
  · rfl
  · change RCS.mk (some _) = RCS.mk (some _)
    congr 2
    exact TipMap.ext (by
      change g ≫ extT (θ ≫ θ') = (g ≫ extT θ) ≫ extT θ'
      rw [extT_comp, Category.assoc])

lemma rcF_r0 {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : (rcF.{u} θ).app _ (r0 n') = r0 n := rfl

lemma rcF_r1 {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : (rcF.{u} θ).app _ (r1 n') = r1 n := by
  refine ts_eq ?_ _ _
  ext t : 3
  change (extT θ).toOrderHom (Fin.last _) = _
  rw [extT_last]
  rfl

end StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
