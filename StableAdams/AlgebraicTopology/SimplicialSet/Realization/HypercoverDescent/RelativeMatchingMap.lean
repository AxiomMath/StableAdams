module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SmallSimplices.Bisimplicial
public import StableAdams.AlgebraicTopology.SimplicialSet.TrivialFibrationFaceCriterion
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DiagonalWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The step lemma for bounded hypercover descent

Let `g : A ⟶ A'` be a map of simplicial spaces and `k = k₀ + 1 ≥ 1`. The *relative matching space*
at level `q + 1` is
`RM g q = {(a', z) ∈ A'_{q+1} × (A_q)^{q+2} | g zᵢ = dᵢ a', z compatible}`, with the relative matching
map `rm g q : A_{q+1} → RM g q`, `x ↦ (g x, (dᵢ x)ᵢ)`. Assume:

* `g` is a homeomorphism in levels `≤ k₀`;
* `rm g k₀` has local continuous sections (it is a "cover");
* `rm g q` has a global continuous section for every `q > k₀`.

**`isWeak_diag_sing_step`**: then `diag Sing g : diag Sing A ⟶ diag Sing A'` is a weak equivalence.

Proof: the relative matching data at level `k` of an `A'`-simplex are a continuous function of it
(`ρ`, using the inverse of `g_{k₀}`). Call a singular simplex of `A'_q` small if all its images
under `ρ ∘ A'(θ)`, `θ : [k] ⟶ [q]`, lie in section-opens of `rm g k₀`; on `A` pull this back along
`g`. These are smallness conditions for open covers of each level, compatible with the simplicial
operators. Rows: small simplices are weakly equivalent to all simplices (small-simplex theorem).
Columns: the map of small columns is a trivial fibration (face criterion), solved below level `k`
by the inverse of `g`, at level `k` by the local section of the small datum, above `k` by the global
section; trivial fibrations are weak equivalences (`isWeakEquivalence_of_rlp_I`).
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Set Topology

namespace StableAdams.EtaleHomotopyType

namespace StepLemma

open StableAdams.SimplicialSpaceRealization StableAdams.GammaSpaceHomotopyTheory.Bisimplicial SmallSimplices

variable {A A' : SimplexCategoryᵒᵖ ⥤ TopCat.{u}} (g : A ⟶ A')

/-- The level `q`. -/
abbrev Lv (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (q : ℕ) : TopCat.{u} := Z.obj (op ⦋q⦌)

/-- The `i`-th face. -/
abbrev fc (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) {q : ℕ} (i : Fin (q + 2)) : Lv Z (q + 1) ⟶ Lv Z q :=
  Z.map (SimplexCategory.δ i).op

lemma fc_fc (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) {p : ℕ} {i j : Fin (p + 2)} (h : i ≤ j)
    (x : Lv Z (p + 2)) : fc Z i (fc Z j.succ x) = fc Z j (fc Z i.castSucc x) := by
  have := ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ (X := Z) h) x
  exact this

lemma g_fc {q : ℕ} (i : Fin (q + 2)) (x : Lv A (q + 1)) :
    g.app _ (fc A i x) = fc A' i (g.app _ x) := by
  have := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ i).op) x
  simp only [ConcreteCategory.comp_apply] at this
  exact this

/-- Compatibility of a tuple of faces. -/
def Compat (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (q : ℕ) (z : Fin (q + 2) → Lv Z q) : Prop :=
  match q, z with
  | 0, _ => True
  | p + 1, z => ∀ i j : Fin (p + 2), i ≤ j → fc Z i (z j.succ) = fc Z j (z i.castSucc)

lemma compat_faces (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{u}) (q : ℕ) (x : Lv Z (q + 1)) :
    Compat Z q (fun i => fc Z i x) := by
  cases q with
  | zero => trivial
  | succ p => exact fun i j h => fc_fc Z h x

/-- **The relative matching space.** -/
def RM (q : ℕ) : Set (Lv A' (q + 1) × (Fin (q + 2) → Lv A q)) :=
  {w | (∀ i, g.app _ (w.2 i) = fc A' i w.1) ∧ Compat A q w.2}

/-- **The relative matching map.** -/
def rm (q : ℕ) : C(Lv A (q + 1), RM g q) :=
  ⟨fun x => ⟨(g.app _ x, fun i => fc A i x), fun i => g_fc g i x, compat_faces A q x⟩, by
    refine Continuous.subtype_mk (((g.app _).hom.continuous).prodMk
      (continuous_pi fun i => (fc A i).hom.continuous)) _⟩

lemma rm_fst (q : ℕ) (x : Lv A (q + 1)) : (rm g q x).1.1 = g.app _ x := rfl

lemma rm_snd (q : ℕ) (x : Lv A (q + 1)) (i : Fin (q + 2)) : (rm g q x).1.2 i = fc A i x := rfl

variable (k₀ : ℕ) (hiso : ∀ q ≤ k₀, IsHomeomorph (g.app (op ⦋q⦌)))

/-- The inverse of `g` in the levels `≤ k₀`. -/
def gInv (q : ℕ) (hq : q ≤ k₀) : Lv A' q ≃ₜ Lv A q :=
  (IsHomeomorph.homeomorph _ (hiso q hq)).symm

include hiso in
lemma g_gInv (q : ℕ) (hq : q ≤ k₀) (a : Lv A' q) : g.app _ (gInv g k₀ hiso q hq a) = a :=
  (IsHomeomorph.homeomorph _ (hiso q hq)).apply_symm_apply a

include hiso in
lemma gInv_g (q : ℕ) (hq : q ≤ k₀) (a : Lv A q) : gInv g k₀ hiso q hq (g.app _ a) = a :=
  (IsHomeomorph.homeomorph _ (hiso q hq)).symm_apply_apply a

lemma ρ_mem (a' : Lv A' (k₀ + 1)) :
    (a', fun i => gInv g k₀ hiso k₀ le_rfl (fc A' i a')) ∈ RM g k₀ := by
  refine ⟨fun i => g_gInv g k₀ hiso _ _ _, ?_⟩
  cases k₀ with
  | zero => trivial
  | succ p =>
    intro i j h
    apply (hiso p (Nat.le_succ p)).injective
    rw [g_fc, g_fc, g_gInv, g_gInv]
    exact fc_fc A' h a'

/-- **The level-`k` datum of an `A'`-simplex**: `a' ↦ (a', (g⁻¹ dᵢ a')ᵢ)`. -/
def ρ : C(Lv A' (k₀ + 1), RM g k₀) :=
  ⟨fun a' => ⟨_, ρ_mem g k₀ hiso a'⟩, by
    refine Continuous.subtype_mk (continuous_id.prodMk (continuous_pi fun i => ?_)) _
    exact (gInv g k₀ hiso k₀ le_rfl).continuous.comp (fc A' i).hom.continuous⟩

/-- The section-opens of `rm g k₀`. -/
def secOpens : Set (Set (RM g k₀)) :=
  {U | IsOpen U ∧ ∃ sc : C(U, Lv A (k₀ + 1)), ∀ w : U, rm g k₀ (sc w) = w}

/-- The smallness test set for a choice of section-opens `V θ`, `θ : [k] ⟶ [m]`. -/
def testSet (m : SimplexCategoryᵒᵖ) (V : (⦋k₀ + 1⦌ ⟶ m.unop) → Set (RM g k₀)) : Set (A'.obj m) :=
  ⋂ θ, (fun a => ρ g k₀ hiso (A'.map θ.op a)) ⁻¹' V θ

/-- **The cover of `A'_m`.** -/
def cov' (m : SimplexCategoryᵒᵖ) : Set (Set (A'.obj m)) :=
  {W | ∃ V : (⦋k₀ + 1⦌ ⟶ m.unop) → Set (RM g k₀), (∀ θ, V θ ∈ secOpens g k₀) ∧
    W = testSet g k₀ hiso m V}

/-- **The cover of `A_m`**, pulled back along `g`. -/
def cov (m : SimplexCategoryᵒᵖ) : Set (Set (A.obj m)) :=
  {W | ∃ W' ∈ cov' g k₀ hiso m, W = g.app m ⁻¹' W'}

lemma isOpen_cov' (m : SimplexCategoryᵒᵖ) : ∀ W ∈ cov' g k₀ hiso m, IsOpen W := by
  rintro _ ⟨V, hV, rfl⟩
  refine isOpen_iInter_of_finite fun θ => (hV θ).1.preimage ?_
  exact (ρ g k₀ hiso).continuous.comp (A'.map θ.op).hom.continuous

lemma isOpen_cov (m : SimplexCategoryᵒᵖ) : ∀ W ∈ cov g k₀ hiso m, IsOpen W := by
  rintro _ ⟨W', hW', rfl⟩
  exact (isOpen_cov' g k₀ hiso m W' hW').preimage (g.app m).hom.continuous

variable (hloc : ∀ w : RM g k₀, ∃ U ∈ secOpens g k₀, w ∈ U)

include hloc in
lemma cover_cov' (m : SimplexCategoryᵒᵖ) : ⋃₀ cov' g k₀ hiso m = univ := by
  refine eq_univ_of_forall fun a => ?_
  choose U hU hw using hloc
  refine ⟨_, ⟨fun θ => U (ρ g k₀ hiso (A'.map θ.op a)), fun θ => hU _, rfl⟩, ?_⟩
  exact mem_iInter.2 fun θ => hw _

include hloc in
lemma cover_cov (m : SimplexCategoryᵒᵖ) : ⋃₀ cov g k₀ hiso m = univ := by
  refine eq_univ_of_forall fun a => ?_
  have : g.app m a ∈ ⋃₀ cov' g k₀ hiso m := by rw [cover_cov' g k₀ hiso hloc]; trivial
  obtain ⟨W', hW', ha⟩ := this
  exact ⟨_, ⟨W', hW', rfl⟩, ha⟩

lemma compat_cov' : IsCompat (cov' g k₀ hiso) := by
  intro m m' α W hW
  obtain ⟨V, hV, rfl⟩ := hW
  refine ⟨_, ⟨fun θ' => V (θ' ≫ α.unop), fun θ' => hV _, rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  refine mem_iInter.2 fun θ' => ?_
  have h := mem_iInter.1 ha (θ' ≫ α.unop)
  change ρ g k₀ hiso (A'.map θ'.op (A'.map α a)) ∈ V (θ' ≫ α.unop)
  rw [← ConcreteCategory.comp_apply, ← A'.map_comp]
  exact h

lemma compat_cov : IsCompat (cov g k₀ hiso) := by
  intro m m' α W hW
  obtain ⟨W', hW', rfl⟩ := hW
  obtain ⟨W'', hW'', hsub⟩ := compat_cov' g k₀ hiso α W' hW'
  refine ⟨_, ⟨W'', hW'', rfl⟩, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  change g.app m' (A.map α a) ∈ W''
  rw [← ConcreteCategory.comp_apply, g.naturality, ConcreteCategory.comp_apply]
  exact hsub ⟨_, ha, rfl⟩

lemma cov_g : ∀ m, ∀ W ∈ cov g k₀ hiso m, ∃ W' ∈ cov' g k₀ hiso m, g.app m '' W ⊆ W' := by
  rintro m _ ⟨W', hW', rfl⟩
  exact ⟨W', hW', image_preimage_subset _ _⟩

/-! ### Faces of boundary maps -/

lemma bface_compat {K : SSet.{u}} {p : ℕ} (t : (∂Δ[p + 2] : SSet.{u}) ⟶ K) {i j : Fin (p + 2)}
    (h : i ≤ j) : K.δ i (LiftCrit.bface t j.succ) = K.δ j (LiftCrit.bface t i.castSucc) := by
  change K.map (SimplexCategory.δ i).op (SSet.yonedaEquiv (SSet.boundary.ι j.succ ≫ t)) =
    K.map (SimplexCategory.δ j).op (SSet.yonedaEquiv (SSet.boundary.ι i.castSucc ≫ t))
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_naturality]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  congr 1
  rw [← cancel_mono (∂Δ[p + 2]).ι, Category.assoc, Category.assoc, SSet.boundary.ι_ι, SSet.boundary.ι_ι]
  change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
  rw [← Functor.map_comp, ← Functor.map_comp, SimplexCategory.δ_comp_δ h]

/-! ### The columns -/

variable (l : SimplexCategoryᵒᵖ)

/-- The small column of `A`. -/
abbrev colA : SSet.{u} := (bsm (cov g k₀ hiso) (compat_cov g k₀ hiso)).flip.obj l

/-- The small column of `A'`. -/
abbrev colA' : SSet.{u} := (bsm (cov' g k₀ hiso) (compat_cov' g k₀ hiso)).flip.obj l

/-- The column map. -/
abbrev pcol : colA g k₀ hiso l ⟶ colA' g k₀ hiso l :=
  ((flipFunctor _ _ _).map (bsmMap (compat_cov g k₀ hiso) (cov' g k₀ hiso) (compat_cov' g k₀ hiso)
    g (cov_g g k₀ hiso))).app l

/-- The continuous map of a column element of `A`. -/
abbrev tl {n : ℕ} (z : (colA g k₀ hiso l).obj (op ⦋n⦌)) :
    C(stdSimplex ℝ (Fin (l.unop.len + 1)), Lv A n) :=
  (Lv A n).toSSetObjEquivSet l z.1

/-- The continuous map of a column element of `A'`. -/
abbrev tl' {n : ℕ} (y : (colA' g k₀ hiso l).obj (op ⦋n⦌)) :
    C(stdSimplex ℝ (Fin (l.unop.len + 1)), Lv A' n) :=
  (Lv A' n).toSSetObjEquivSet l y.1

lemma tl_δ {n : ℕ} (i : Fin (n + 2)) (z : (colA g k₀ hiso l).obj (op ⦋n + 1⦌)) (v) :
    tl g k₀ hiso l ((colA g k₀ hiso l).δ i z) v = fc A i (tl g k₀ hiso l z v) := rfl

lemma tl'_δ {n : ℕ} (i : Fin (n + 2)) (y : (colA' g k₀ hiso l).obj (op ⦋n + 1⦌)) (v) :
    tl' g k₀ hiso l ((colA' g k₀ hiso l).δ i y) v = fc A' i (tl' g k₀ hiso l y v) := rfl

lemma tl_pcol {n : ℕ} (z : (colA g k₀ hiso l).obj (op ⦋n⦌)) (v) :
    tl' g k₀ hiso l ((pcol g k₀ hiso l).app _ z) v = g.app _ (tl g k₀ hiso l z v) := rfl

lemma colA_ext {n : ℕ} {z z' : (colA g k₀ hiso l).obj (op ⦋n⦌)}
    (h : ∀ v, tl g k₀ hiso l z v = tl g k₀ hiso l z' v) : z = z' := by
  apply Subtype.ext
  apply ((Lv A n).toSSetObjEquivSet l).injective
  ext v
  exact h v

lemma colA'_ext {n : ℕ} {y y' : (colA' g k₀ hiso l).obj (op ⦋n⦌)}
    (h : ∀ v, tl' g k₀ hiso l y v = tl' g k₀ hiso l y' v) : y = y' := by
  apply Subtype.ext
  apply ((Lv A' n).toSSetObjEquivSet l).injective
  ext v
  exact h v

/-- A lift of an `A'`-column element along a continuous map over it is a column element of `A`. -/
def mkA {n : ℕ} (y : (colA' g k₀ hiso l).obj (op ⦋n⦌))
    (x : C(stdSimplex ℝ (Fin (l.unop.len + 1)), Lv A n)) (hx : ∀ v, g.app _ (x v) = tl' g k₀ hiso l y v) :
    (colA g k₀ hiso l).obj (op ⦋n⦌) :=
  ⟨(Lv A n).toSSetObjEquivSet l |>.symm x, by
    obtain ⟨W', hW', h⟩ := y.2
    refine ⟨g.app _ ⁻¹' W', ⟨W', hW', rfl⟩, fun v => ?_⟩
    change g.app _ ((Lv A n).toSSetObjEquiv l ((Lv A n).toSSetObjEquivSet l |>.symm x) v) ∈ W'
    rw [TopCat.toSSetObjEquiv_apply_eq, Equiv.apply_symm_apply, hx,
      ← TopCat.toSSetObjEquiv_apply_eq]
    exact h v⟩

variable (hglob : ∀ n, k₀ < n → ∃ sc : C(RM g n, Lv A (n + 1)), ∀ w, rm g n (sc w) = w)

include hloc hglob in
/-- **The columns are trivial fibrations.** -/
theorem col_rlp : SSet.modelCategoryQuillen.I.rlp (pcol g k₀ hiso l) := by
  refine LiftCrit.rlp_I_of_faces _ ?_ ?_
  · intro y
    let x0 : C(stdSimplex ℝ (Fin (l.unop.len + 1)), Lv A 0) :=
      (⟨gInv g k₀ hiso 0 (Nat.zero_le _), (gInv g k₀ hiso 0 (Nat.zero_le _)).continuous⟩ :
        C(Lv A' 0, Lv A 0)).comp (tl' g k₀ hiso l y)
    refine ⟨mkA g k₀ hiso l y x0 (fun v => g_gInv g k₀ hiso _ _ _), ?_⟩
    refine colA'_ext g k₀ hiso l fun v => ?_
    rw [tl_pcol]
    change g.app _ (((Lv A 0).toSSetObjEquivSet l ((Lv A 0).toSSetObjEquivSet l |>.symm x0)) v) = _
    rw [Equiv.apply_symm_apply]
    exact g_gInv g k₀ hiso _ _ _
  · intro n t y hy
    have hz : ∀ i v, g.app _ (tl g k₀ hiso l (LiftCrit.bface t i) v) =
        fc A' i (tl' g k₀ hiso l y v) := fun i v =>
      congrArg (fun y' => tl' g k₀ hiso l y' v) (hy i)
    have hc : ∀ v, Compat A n (fun i => tl g k₀ hiso l (LiftCrit.bface t i) v) := by
      intro v
      cases n with
      | zero => trivial
      | succ p =>
        intro i j h
        exact congrArg (fun z' => tl g k₀ hiso l z' v) (bface_compat t h)
    let w : C(stdSimplex ℝ (Fin (l.unop.len + 1)), RM g n) :=
      ⟨fun v => ⟨(tl' g k₀ hiso l y v, fun i => tl g k₀ hiso l (LiftCrit.bface t i) v),
        fun i => hz i v, hc v⟩, by
        refine Continuous.subtype_mk ((tl' g k₀ hiso l y).continuous.prodMk
          (continuous_pi fun i => (tl g k₀ hiso l (LiftCrit.bface t i)).continuous)) _⟩
    obtain ⟨x, hx⟩ : ∃ x : C(stdSimplex ℝ (Fin (l.unop.len + 1)), Lv A (n + 1)),
        ∀ v, rm g n (x v) = w v := by
      rcases lt_trichotomy n k₀ with hn | hn | hn
      · refine ⟨(⟨gInv g k₀ hiso (n + 1) hn, (gInv g k₀ hiso (n + 1) hn).continuous⟩ :
          C(Lv A' (n + 1), Lv A (n + 1))).comp (tl' g k₀ hiso l y), fun v => ?_⟩
        apply Subtype.ext
        refine Prod.ext (g_gInv g k₀ hiso _ _ _) (funext fun i => ?_)
        apply (hiso n hn.le).injective
        change g.app _ (fc A i (gInv g k₀ hiso (n + 1) hn (tl' g k₀ hiso l y v))) =
          g.app _ (tl g k₀ hiso l (LiftCrit.bface t i) v)
        rw [g_fc, g_gInv, hz]
      · subst hn
        obtain ⟨_, ⟨V, hV, rfl⟩, hW⟩ := y.2
        obtain ⟨hUo, sc, hsc⟩ := hV (𝟙 _)
        have hmem : ∀ v, w v ∈ V (𝟙 _) := by
          intro v
          have hρ : w v = ρ g n hiso (tl' g n hiso l y v) := by
            apply Subtype.ext
            refine Prod.ext rfl (funext fun i => ?_)
            change tl g n hiso l (LiftCrit.bface t i) v = gInv g n hiso n le_rfl (fc A' i _)
            rw [← hz, gInv_g]
          rw [hρ]
          have h1 := mem_iInter.1 (hW ((Convexity.StdSimplex.toStdSimplexSet _).symm v)) (𝟙 _)
          have e : A'.map (𝟙 (⦋n + 1⦌ : SimplexCategory)).op (tl' g n hiso l y v) =
              tl' g n hiso l y v := by
            rw [op_id, CategoryTheory.Functor.map_id]
            rfl
          change ρ g n hiso (A'.map (𝟙 (⦋n + 1⦌ : SimplexCategory)).op (tl' g n hiso l y v)) ∈
            V (𝟙 _) at h1
          rw [e] at h1
          exact h1
        refine ⟨sc.comp ⟨fun v => ⟨w v, hmem v⟩, (w.continuous).subtype_mk _⟩, fun v => ?_⟩
        exact (hsc _).trans rfl
      · obtain ⟨sc, hsc⟩ := hglob n hn
        exact ⟨sc.comp w, fun v => hsc (w v)⟩
    have hx1 : ∀ v, g.app _ (x v) = tl' g k₀ hiso l y v := fun v =>
      congrArg (fun r : RM g n => r.1.1) (hx v)
    refine ⟨mkA g k₀ hiso l y x hx1, ?_, fun i => ?_⟩
    · refine colA'_ext g k₀ hiso l fun v => ?_
      rw [tl_pcol]
      change g.app _ (((Lv A (n + 1)).toSSetObjEquivSet l
        ((Lv A (n + 1)).toSSetObjEquivSet l |>.symm x)) v) = _
      rw [Equiv.apply_symm_apply]
      exact hx1 v
    · refine colA_ext g k₀ hiso l fun v => ?_
      rw [tl_δ]
      change fc A i (((Lv A (n + 1)).toSSetObjEquivSet l
        ((Lv A (n + 1)).toSSetObjEquivSet l |>.symm x)) v) = _
      rw [Equiv.apply_symm_apply]
      exact congrArg (fun r : RM g n => r.1.2 i) (hx v)

include hiso hloc hglob in
/-- **The step lemma.** -/
theorem isWeak_diag_sing_step :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (diag.map (Functor.whiskerRight g TopCat.toSSet)) :=
  isWeak_diag_sing_of_bsm (compat_cov g k₀ hiso) (cov' g k₀ hiso) (compat_cov' g k₀ hiso) g
    (cov_g g k₀ hiso) (isOpen_cov g k₀ hiso) (cover_cov g k₀ hiso hloc) (isOpen_cov' g k₀ hiso)
    (cover_cov' g k₀ hiso hloc)
    (DiagonalWE.isWeak_diag_of_colwise _ fun l =>
      StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_of_rlp_I _ (col_rlp g k₀ hiso hloc l hglob))

end StepLemma

end StableAdams.EtaleHomotopyType
