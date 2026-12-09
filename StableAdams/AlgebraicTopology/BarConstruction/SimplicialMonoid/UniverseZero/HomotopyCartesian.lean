module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.McDuffSegal
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.HomotopyCartesianDescent
public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.Rows
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.TrivialBundle
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict bar `B(*, M, G) → B(*, M, *)` has homotopy cartesian outer squares

For a monoid map `f : M ⟶ G` of simplicial monoids such that left translation of `G` by `f c` is a weak
equivalence for every vertex `c` of `M`:

* `pointAct M`, `projVia f`: the action of `M` on a point and the projection of actions;
* `rowSplit f p : row_p B(*, M, G) ≅ G × row_p B(*, M, *)` (the first object of a string and its projection);
* `orbMap a j`: the map `x ↦ a_{j-1} ⋯ a_0 · x` of `G` for a string of vertices `a`; **`weak_orbMap`**;
* **`outerHC_projVia`**: every outer square of the projection of bars is homotopy cartesian
  (`TrivialBundleFiberwiseEquivalence.hc_of_fibrewise`: in the splitting the outer operators act on the fibre `G` by the maps `orbMap`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

open StableAdams.ConnectiveComplexKTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {M G : SimplexCategoryᵒᵖ ⥤ MonCat.{0}} (f : M ⟶ G)

/-- `M` acting on a point. -/
def pointAct (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : SAct where
  M := M
  X := (Functor.const _).obj PUnit
  act _ _ x := x
  one_act _ _ := rfl
  mul_act _ _ _ _ := rfl
  nat _ _ _ := rfl

/-- The projection to the point action. -/
def projVia : SActHom (actVia f) (pointAct M) where
  φ := 𝟙 _
  g := { app := fun _ => TypeCat.ofHom fun _ => PUnit.unit }
  equiv _ _ _ := rfl

/-- The fibre-and-base map of a row. -/
def rowSplitHom (p : ℕ) :
    (barB (actVia f)).obj (op ⦋p⦌) ⟶ (G ⋙ forget MonCat) ⊗ (barB (pointAct M)).obj (op ⦋p⦌) :=
  lift (rowHom (actVia f) p ≫ snd _ _) ((barMap (projVia f)).app (op ⦋p⦌))

lemma toData_proj {n : SimplexCategoryᵒᵖ} {p : ℕ} (F : ComposableArrows (ActCat (actVia f) n) p) :
    toData (pointAct M) (((barMap (projVia f)).app (op ⦋p⦌)).app n F) = ((toData (actVia f) F).1, PUnit.unit) :=
  rfl

lemma proj_eq {n : SimplexCategoryᵒᵖ} {p : ℕ} (F : ComposableArrows (ActCat (actVia f) n) p) :
    ((barMap (projVia f)).app (op ⦋p⦌)).app n F = ofData (pointAct M) ((toData (actVia f) F).1, PUnit.unit) :=
  (ofData_toData (pointAct M) _).symm.trans (congrArg (ofData (pointAct M)) (toData_proj f F))

lemma rowSplit_app {n : SimplexCategoryᵒᵖ} {p : ℕ} (F : ComposableArrows (ActCat (actVia f) n) p) :
    (rowSplitHom f p).app n F =
      (((toData (actVia f) F).2 : G.obj n), ofData (pointAct M) ((toData (actVia f) F).1, PUnit.unit)) :=
  Prod.ext rfl (proj_eq f F)

instance isIso_rowSplitHom (p : ℕ) : IsIso (rowSplitHom f p) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun (F : ComposableArrows (ActCat (actVia f) n) p) (F' : ComposableArrows (ActCat (actVia f) n) p) h => ?_,
    fun z => ?_⟩
  · have h' := (rowSplit_app f F).symm.trans (h.trans (rowSplit_app f F'))
    obtain ⟨h1, h2⟩ := Prod.mk.inj h'
    have h3 := congrArg (fun K => (toData (pointAct M) K).1) h2
    simp only [toData_ofData] at h3
    have h4 : toData (actVia f) F = toData (actVia f) F' := Prod.ext h3 h1
    exact (ofData_toData (actVia f) F).symm.trans ((congrArg (ofData (actVia f)) h4).trans (ofData_toData (actVia f) F'))
  · obtain ⟨x, K⟩ := z
    refine ⟨ofData (actVia f) ((toData (pointAct M) K).1, x), (rowSplit_app f _).trans ?_⟩
    simp only [toData_ofData]
    refine Prod.ext rfl ((congrArg (ofData (pointAct M)) (Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _))).trans
      (ofData_toData (pointAct M) K))

lemma rowSplit_ofData {n : SimplexCategoryᵒᵖ} {p : ℕ} (x : G.obj n) (K : ComposableArrows (ActCat (pointAct M) n) p) :
    (rowSplitHom f p).app n (ofData (actVia f) ((toData (pointAct M) K).1, x)) = (x, K) := by
  refine (rowSplit_app f _).trans ?_
  simp only [toData_ofData]
  exact Prod.ext rfl ((congrArg (ofData (pointAct M)) (Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _))).trans
      (ofData_toData (pointAct M) K))

lemma rowSplit_inv_apply {n : SimplexCategoryᵒᵖ} {p : ℕ} (x : G.obj n) (K : ComposableArrows (ActCat (pointAct M) n) p) :
    (inv (rowSplitHom f p)).app n (x, K) = ofData (actVia f) ((toData (pointAct M) K).1, x) := by
  have h := rowSplit_ofData f x K
  have h2 : (inv (rowSplitHom f p)).app n ((rowSplitHom f p).app n
      (ofData (actVia f) ((toData (pointAct M) K).1, x))) = ofData (actVia f) ((toData (pointAct M) K).1, x) := by
    change ((rowSplitHom f p ≫ inv (rowSplitHom f p)).app n) _ = _
    rw [IsIso.hom_inv_id]
    rfl
  exact (congrArg ((inv (rowSplitHom f p)).app n) h).symm.trans h2

/-! ### Left translations and orbit maps -/

/-- Left translation of `G` by `f c`. -/
def lTr (c : M.obj (op ⦋0⦌)) : (G ⋙ forget MonCat) ⟶ (G ⋙ forget MonCat) where
  app n := TypeCat.ofHom fun x => f.app n (vert c n) * (show G.obj n from x)
  naturality n n' θ := by
    ext x
    change f.app n' (vert c n') * G.map θ x = G.map θ (f.app n (vert c n) * (show G.obj n from x))
    rw [map_mul, ← map_vert c θ]
    congr 1
    exact (ConcreteCategory.congr_hom (f.naturality θ) (vert c n))

/-- The orbit map `x ↦ a_{j-1} ⋯ a_0 · x`. -/
def orbMap {p : ℕ} (a : Fin p → M.obj (op ⦋0⦌)) (j : ℕ) : (G ⋙ forget MonCat) ⟶ (G ⋙ forget MonCat) :=
  Nat.rec (𝟙 _) (fun j o => if h : j < p then o ≫ lTr f (a ⟨j, h⟩) else o) j

lemma orbMap_app {p : ℕ} (a : Fin p → M.obj (op ⦋0⦌)) (n : SimplexCategoryᵒᵖ) (x : G.obj n) (j : ℕ) :
    (orbMap f a j).app n x = orb (actVia f) (fun i => vert (a i) n) x j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    by_cases h : j < p
    · change (if h : j < p then orbMap f a j ≫ lTr f (a ⟨j, h⟩) else orbMap f a j).app n x = _
      rw [dite_eq_left h]
      change (lTr f (a ⟨j, h⟩)).app n ((orbMap f a j).app n x) = _
      rw [ih]
      change _ = (if h : j < p then (actVia f).act n (vert (a ⟨j, h⟩) n) _ else _)
      rw [dite_eq_left h]
      rfl
    · change (if h : j < p then orbMap f a j ≫ lTr f (a ⟨j, h⟩) else orbMap f a j).app n x = _
      rw [dite_eq_right h, ih]
      change _ = (if h : j < p then (actVia f).act n (vert (a ⟨j, h⟩) n) _ else _)
      rw [dite_eq_right h]
      rfl

variable {f} in
lemma weak_orbMap (hL : ∀ c : M.obj (op ⦋0⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr f c)) {p : ℕ}
    (a : Fin p → M.obj (op ⦋0⦌)) (j : ℕ) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (orbMap f a j) := by
  induction j with
  | zero => exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _
  | succ j ih =>
    by_cases h : j < p
    · change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (if h : j < p then orbMap f a j ≫ lTr f (a ⟨j, h⟩) else orbMap f a j)
      rw [dite_eq_left h]; exact ih.comp (hL _)
    · change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (if h : j < p then orbMap f a j ≫ lTr f (a ⟨j, h⟩) else orbMap f a j)
      rw [dite_eq_right h]; exact ih

/-! ### The outer squares -/

variable {f} in
/-- **The projection of bars has homotopy cartesian outer squares.** -/
theorem outerHC_projVia (hL : ∀ c : M.obj (op ⦋0⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr f c)) :
    ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.OuterHC (barMap (projVia f)) θ := by
  intro q q' θ
  obtain ⟨⟨p⟩⟩ := q
  obtain ⟨⟨p'⟩⟩ := q'
  set e := rowSplitHom f p
  set e' := rowSplitHom f p'
  set Φ := inv e ≫ (barB (actVia f)).map θ ≫ e'
  have he : e ≫ snd _ _ = (barMap (projVia f)).app (op ⦋p⦌) := lift_snd _ _
  have he' : e' ≫ snd _ _ = (barMap (projVia f)).app (op ⦋p'⦌) := lift_snd _ _
  have hΦ : snd _ _ ≫ (barB (pointAct M)).map θ = Φ ≫ snd _ _ :=
    calc snd _ _ ≫ (barB (pointAct M)).map θ = inv e ≫ e ≫ snd _ _ ≫ (barB (pointAct M)).map θ := by
          rw [IsIso.inv_hom_id_assoc]
      _ = inv e ≫ (barMap (projVia f)).app (op ⦋p⦌) ≫ (barB (pointAct M)).map θ := by
          rw [← Category.assoc e, he]
      _ = inv e ≫ (barB (actVia f)).map θ ≫ (barMap (projVia f)).app (op ⦋p'⦌) := by
          rw [(barMap (projVia f)).naturality θ]
      _ = Φ ≫ snd _ _ := by simp only [Φ, Category.assoc, he']
  have hfib : ∀ k : ((barB (pointAct M)).obj (op ⦋p⦌)) _⦋0⦌,
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence.fibIncl (G ⋙ forget MonCat) k ≫ Φ ≫ fst _ _) := by
    intro k
    have e2 : StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence.fibIncl (G ⋙ forget MonCat) k ≫ Φ ≫ fst _ _ =
        orbMap f (toData (pointAct M) (n := op ⦋0⦌) (p := p) k).1 (θ.unop.toOrderHom 0).val := by
      ext n x
      change ((e'.app n) (((barB (actVia f)).map θ).app n ((inv e).app n
        (x, ((barB (pointAct M)).obj (op ⦋p⦌)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op k)))).1 = _
      have key := rowSplit_inv_apply f (p := p) x
        (((barB (pointAct M)).obj (op ⦋p⦌)).map (SimplexCategory.const n.unop ⦋0⦌ 0).op k)
      erw [key]
      exact (orbMap_app f (toData (pointAct M) k).1 n x (θ.unop.toOrderHom 0).val).symm
    rw [e2]
    exact weak_orbMap hL _ _
  have hc := StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence.hc_of_fibrewise _ Φ hΦ hfib
  refine (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (𝟙 _) e' (𝟙 _) e (by simp) (by rw [Category.comp_id, he']) (by rw [Category.comp_id, he])
    (by simp [Φ]) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_id _) (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)).2 hc

variable {f} in
/-- **The fibre square of the strict bar**: over the vertex chart, the row `B_0(*, M, G) = G` (degree `0`) of the
two-sided bar is the homotopy fibre of `diag B(*, M, G) → diag B(*, M, *)` (`ConstantPositiveRunCompletion.vertex_hc`). -/
theorem vertex_hc_projVia (hL : ∀ c : M.obj (op ⦋0⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (lTr f c)) :
    IsHomotopyCartesian sSetFact (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.vertexChart (barB (pointAct M)) 0 0)
      (StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.map (barMap (projVia f))) ((barMap (projVia f)).app (op ⦋0⦌))
      (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.vertexChart (barB (actVia f)) 0 0) (StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.vertexChart_nat 0 0 _) :=
  StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.vertex_hc _ (outerHC_projVia hL) 0 0

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar
