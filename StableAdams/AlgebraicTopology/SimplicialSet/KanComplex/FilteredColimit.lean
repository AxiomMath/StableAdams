module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Std.Internal.Order.Automation
public import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.KanComplex
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Filtered colimits of Kan complexes and their homotopy groups

For a small filtered category `J` and `F : J ⥤ SSet` with Kan values:

* `colimit F` is a Kan complex (`kanComplex_colimit`), for arbitrary transition maps;
* for compatible basepoints `x j`, the maps `π (F j) r (x j) ⟶ π (colimit F) r x∞` form a colimit
  cocone of types (`isColimit_πCocone`), each leg a group homomorphism in positive degrees.

Proof: finite simplices factor
through a stage and their finitely many face equations descend to a common later stage.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanCx

open SSet SSet.PtSimplex

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ SSet.{u})

instance coyoneda_finite_preservesColimitsOfShape_filtered' (X : SSet.{u}) [X.Finite] :
    PreservesColimitsOfShape J (coyoneda.obj (op X)) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (coyoneda.obj (op X)) :=
    preservesFilteredColimitsOfSize_shrink _
  infer_instance

/-- A map from a finite simplicial set to a filtered colimit factors through a stage. -/
lemma exists_factor (A : SSet.{u}) [A.Finite] (f : A ⟶ colimit F) :
    ∃ (j : J) (g : A ⟶ F.obj j), g ≫ colimit.ι F j = f := by
  have hA := isColimitOfPreserves (coyoneda.obj (op A)) (colimit.isColimit F)
  obtain ⟨j, g, hg⟩ := Types.jointly_surjective_of_isColimit hA f
  exact ⟨j, g, hg⟩

/-- Two maps from a finite simplicial set agreeing in the colimit agree at a later stage. -/
lemma exists_map_eq (A : SSet.{u}) [A.Finite] {j : J} (f g : A ⟶ F.obj j)
    (h : f ≫ colimit.ι F j = g ≫ colimit.ι F j) : ∃ (k : J) (u : j ⟶ k), f ≫ F.map u = g ≫ F.map u := by
  have hA := isColimitOfPreserves (coyoneda.obj (op A)) (colimit.isColimit F)
  exact (Types.FilteredColimit.isColimit_eq_iff' hA f g).1 h

/-- Finitely many such equations descend simultaneously. -/
lemma exists_map_eq_fin (A : SSet.{u}) [A.Finite] {j : J} (N : ℕ) (f g : Fin N → (A ⟶ F.obj j))
    (h : ∀ i, f i ≫ colimit.ι F j = g i ≫ colimit.ι F j) :
    ∃ (k : J) (u : j ⟶ k), ∀ i, f i ≫ F.map u = g i ≫ F.map u := by
  induction N with
  | zero => exact ⟨j, 𝟙 j, fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨k, u, hu⟩ := ih (fun i => f i.castSucc) (fun i => g i.castSucc) fun i => h _
    obtain ⟨k', u', hu'⟩ := exists_map_eq F A (f (Fin.last N)) (g (Fin.last N)) (h _)
    obtain ⟨m, w, w', -⟩ := IsFilteredOrEmpty.cocone_objs k k'
    obtain ⟨m', v, hv⟩ := IsFilteredOrEmpty.cocone_maps (u ≫ w) (u' ≫ w')
    refine ⟨m', u ≫ w ≫ v, fun i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      have e : u ≫ w ≫ v = u' ≫ w' ≫ v := by simpa only [Category.assoc] using hv
      rw [e, F.map_comp, ← Category.assoc, hu', Category.assoc]
    | cast i =>
      rw [F.map_comp, ← Category.assoc, hu i, Category.assoc]

/-- **Filtered colimits of Kan complexes are Kan.** -/
instance kanComplex_colimit [∀ j, KanComplex (F.obj j)] : KanComplex (colimit F) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨σ, hσ⟩ := hf.exists_desc
  obtain ⟨j, g, hg⟩ := exists_factor F _ σ
  obtain ⟨τ, hτ⟩ := KanComplex.hornFilling g
  refine ⟨τ ≫ colimit.ι F j, fun k hk => ?_⟩
  rw [← hσ k hk, ← hg, hτ]
  simp only [Category.assoc]
  rw [← Category.assoc (horn.ι i k hk) Λ[n + 1, i].ι, horn.ι_ι]

/-! ### Homotopy groups -/

section Pi

variable (x : ∀ j, (F.obj j) _⦋0⦌)
  (hx : ∀ ⦃j k : J⦄ (u : j ⟶ k), (F.map u).app _ (x j) = x k)

include hx in
lemma ι_x (j k : J) : (colimit.ι F j).app _ (x j) = (colimit.ι F k).app _ (x k) := by
  obtain ⟨m, v, w, -⟩ := IsFilteredOrEmpty.cocone_objs j k
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F v) (op ⦋0⦌)) (x j)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F w) (op ⦋0⦌)) (x k)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
  rw [← h1, ← h2, hx, hx]

/-- The basepoint of the colimit. -/
noncomputable def xInf : (colimit F) _⦋0⦌ :=
  (colimit.ι F (IsFiltered.nonempty (C := J)).some).app _ (x (IsFiltered.nonempty (C := J)).some)

include hx in
lemma ι_x_eq (j : J) : (colimit.ι F j).app _ (x j) = xInf F x := ι_x F x hx _ _

lemma push_congr {X Y : SSet.{u}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {r : ℕ} {f g : X ⟶ Y}
    (hfg : f = g) (hf : f.app _ x₀ = y₀) (p : X.PtSimplex r x₀) :
    push f hf p = push g (hfg ▸ hf) p := by
  subst hfg; rfl

variable [∀ j, KanComplex (F.obj j)] (r : ℕ)

/-- The diagram of homotopy groups. -/
noncomputable def πDiagram : J ⥤ Type u where
  obj j := π (F.obj j) r (x j)
  map u := TypeCat.ofHom (mapπ (F.map u) (hx u))
  map_id j := by
    ext a
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    change π.mk (push _ _ p) = π.mk p
    congr 1
    ext : 1
    change p.map ≫ F.map (𝟙 j) = p.map
    rw [F.map_id, Category.comp_id]
  map_comp u v := by
    ext a
    obtain ⟨p, rfl⟩ := π.mk_surjective a
    change π.mk (push _ _ p) = π.mk (push _ _ (push _ _ p))
    congr 1
    ext : 1
    change p.map ≫ F.map (u ≫ v) = (p.map ≫ F.map u) ≫ F.map v
    rw [F.map_comp, Category.assoc]

/-- The cocone of homotopy groups over the colimit. -/
noncomputable def πCocone : Cocone (πDiagram F x hx r) where
  pt := π (colimit F) r (xInf F x)
  ι :=
    { app := fun j => TypeCat.ofHom (mapπ (colimit.ι F j) (ι_x_eq F x hx j))
      naturality := fun j k u => by
        ext a
        obtain ⟨p, rfl⟩ := π.mk_surjective a
        change π.mk (push _ _ (push _ _ p)) = π.mk (push _ _ p)
        congr 1
        ext : 1
        change (p.map ≫ F.map u) ≫ colimit.ι F k = p.map ≫ colimit.ι F j
        rw [Category.assoc, colimit.w] }

omit [∀ j, KanComplex (F.obj j)] in
include hx in
lemma const_comp_ι (j : J) {A : SSet.{u}} :
    (SSet.const (x j) : A ⟶ F.obj j) ≫ colimit.ι F j = SSet.const (xInf F x) := by
  rw [const_comp, ι_x_eq F x hx]

/-- **Filtered colimits commute with simplicial homotopy groups of Kan complexes.** -/
noncomputable def isColimit_πCocone : IsColimit (πCocone F x hx r) := by
  refine Types.FilteredColimit.isColimitOf' _ _ (fun a => ?_) (fun j b b' hbb' => ?_)
  · obtain ⟨p, rfl⟩ := π.mk_surjective a
    obtain ⟨j, g, hg⟩ := exists_factor F _ p.map
    have hb : ((boundary r).ι ≫ g) ≫ colimit.ι F j =
        (SSet.const (x j) : (∂Δ[r] : SSet.{u}) ⟶ _) ≫ colimit.ι F j := by
      rw [Category.assoc, hg, const_comp_ι F x hx, p.comm, Subcomplex.ofSimplex_ι, comp_const]
    obtain ⟨k, u, hu⟩ := exists_map_eq F _ _ _ hb
    let q : (F.obj k).PtSimplex r (x k) :=
      { map := g ≫ F.map u
        comm := by
          rw [← Category.assoc, hu, const_comp, hx, Subcomplex.ofSimplex_ι, comp_const] }
    refine ⟨k, π.mk q, ?_⟩
    change π.mk p = π.mk (push _ _ q)
    congr 1
    ext : 1
    change p.map = (g ≫ F.map u) ≫ colimit.ι F k
    rw [Category.assoc, colimit.w, hg]
  · obtain ⟨q, rfl⟩ := π.mk_surjective b
    obtain ⟨q', rfl⟩ := π.mk_surjective b'
    obtain ⟨σ⟩ := π.mk_eq_mk_iff.1 hbb'
    obtain ⟨j', s, hs⟩ := exists_factor F _ σ.map
    obtain ⟨m, w, w', -⟩ := IsFilteredOrEmpty.cocone_objs j j'
    let tgt : Fin (r + 2) → ((Δ[r] : SSet.{u}) ⟶ F.obj m) := fun i =>
      if i = 0 then q.map ≫ F.map w else if i = 1 then q'.map ≫ F.map w else SSet.const (x m)
    have htgt : ∀ i, (stdSimplex.δ i ≫ s ≫ F.map w') ≫ colimit.ι F m = tgt i ≫ colimit.ι F m := by
      intro i
      rw [Category.assoc, Category.assoc, colimit.w, hs]
      by_cases h0 : i = 0
      · subst h0
        simp only [tgt, ite_eq_left]
        rw [Category.assoc, colimit.w]
        exact σ.δ_castSucc_map
      by_cases h1 : i = 1
      · subst h1
        simp only [tgt, ite_eq_right h0, ite_eq_left]
        rw [Category.assoc, colimit.w]
        exact σ.δ_succ_map
      · simp only [tgt, ite_eq_right h0, ite_eq_right h1]
        rw [const_comp_ι F x hx]
        refine σ.δ_map_of_gt i ?_
        rcases i with ⟨i, hi⟩
        simp [Fin.lt_def, Fin.ext_iff] at h0 h1 ⊢
        omega
    obtain ⟨k, u, hu⟩ := exists_map_eq_fin F _ (r + 2) _ _ htgt
    refine ⟨k, w ≫ u, π.mk_eq_mk_iff.2 ⟨?_⟩⟩
    exact {
      map := s ≫ F.map w' ≫ F.map u
      δ_castSucc_map := by
        have := hu 0
        simp only [tgt, ite_eq_left] at this
        change stdSimplex.δ 0 ≫ s ≫ F.map w' ≫ F.map u = q.map ≫ F.map (w ≫ u)
        rw [F.map_comp, ← Category.assoc q.map, ← this]
        simp only [Category.assoc]
      δ_succ_map := by
        have := hu 1
        simp only [tgt, ite_eq_right (show (1 : Fin (r + 2)) ≠ 0 from fun h => by simp at h),
          ite_eq_left] at this
        change stdSimplex.δ 1 ≫ s ≫ F.map w' ≫ F.map u = q'.map ≫ F.map (w ≫ u)
        rw [F.map_comp, ← Category.assoc q'.map, ← this]
        simp only [Category.assoc]
      δ_map_of_lt := fun i hi => absurd hi (Fin.not_lt_zero _)
      δ_map_of_gt := fun i hi => by
        have h0 : i ≠ 0 := by rintro rfl; exact absurd hi (Fin.not_lt_zero _)
        have h1 : i ≠ 1 := by rintro rfl; exact absurd hi (lt_irrefl _)
        have := hu i
        simp only [tgt, ite_eq_right h0, ite_eq_right h1] at this
        rw [← Category.assoc, ← Category.assoc, Category.assoc (stdSimplex.δ i), this, const_comp,
          hx] }

end Pi

/-! ### Components -/

section PiZero

/-- Vertices and edges of the colimit are computed in types. -/
noncomputable def isColimitEval (n : SimplexCategoryᵒᵖ) :
    IsColimit (((evaluation SimplexCategoryᵒᵖ (Type u)).obj n).mapCocone (colimit.cocone F)) :=
  isColimitOfPreserves _ (colimit.isColimit F)

lemma exists_rep (n : SimplexCategoryᵒᵖ) (v : (colimit F).obj n) :
    ∃ (j : J) (a : (F.obj j).obj n), (colimit.ι F j).app n a = v := by
  obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit (isColimitEval F n) v
  exact ⟨j, a, ha⟩

lemma exists_eq_of_ι {n : SimplexCategoryᵒᵖ} {j : J} (a b : (F.obj j).obj n)
    (h : (colimit.ι F j).app n a = (colimit.ι F j).app n b) :
    ∃ (k : J) (u : j ⟶ k), (F.map u).app n a = (F.map u).app n b :=
  (Types.FilteredColimit.isColimit_eq_iff' (isColimitEval F n) a b).1 h

lemma ι_app_map {n : SimplexCategoryᵒᵖ} {j k : J} (u : j ⟶ k) (a : (F.obj j).obj n) :
    (colimit.ι F k).app n ((F.map u).app n a) = (colimit.ι F j).app n a := by
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w F u) n) a
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply] using this

lemma π₀_mk_map {j k : J} (u : j ⟶ k) {a b : (F.obj j) _⦋0⦌}
    (h : π₀.mk a = π₀.mk b) : π₀.mk ((F.map u).app _ a) = π₀.mk ((F.map u).app _ b) := by
  have := congrArg (mapπ₀ (F.map u)) h
  simpa only [mapπ₀_mk] using this

/-- Transport along a diagram map. -/
abbrev M {n : SimplexCategoryᵒᵖ} {j k : J} (f : j ⟶ k) (y : (F.obj j).obj n) : (F.obj k).obj n :=
  (F.map f).app n y

omit [IsFiltered J] in
lemma M_comp {n : SimplexCategoryᵒᵖ} {p q r : J} (f : p ⟶ q) (g : q ⟶ r) (y : (F.obj p).obj n) :
    M F g (M F f y) = M F (f ≫ g) y := by
  simp only [M, F.map_comp]; rfl

omit [IsFiltered J] in
lemma app_δ {X Y : SSet.{u}} (f : X ⟶ Y) {n : ℕ} (i : Fin (n + 2)) (y : X _⦋n + 1⦌) :
    f.app _ (X.δ i y) = Y.δ i (f.app _ y) :=
  ConcreteCategory.congr_hom (f.naturality _) y

/-- The key descent statement for components. -/
lemma descend_π₀ {v w : (colimit F) _⦋0⦌} (hvw : Relation.EqvGen π₀Rel v w) :
    ∀ (j : J) (a b : (F.obj j) _⦋0⦌), (colimit.ι F j).app _ a = v →
      (colimit.ι F j).app _ b = w →
        ∃ (k : J) (u : j ⟶ k), π₀.mk (M F u a) = π₀.mk (M F u b) := by
  induction hvw with
  | rel v w hr =>
    intro j a b ha hb
    obtain ⟨e⟩ := hr
    obtain ⟨j', e', he'⟩ := exists_rep F _ e.edge
    obtain ⟨m, w₁, w₂, -⟩ := IsFilteredOrEmpty.cocone_objs j j'
    have hι : (colimit.ι F m).app _ (M F w₂ e') = e.edge := by rw [ι_app_map, he']
    have hs : (colimit.ι F m).app _ ((F.obj m).δ 1 (M F w₂ e')) =
        (colimit.ι F m).app _ (M F w₁ a) := by
      rw [app_δ, hι, e.src_eq, ι_app_map, ha]
    obtain ⟨k₁, u₁, hu₁⟩ := exists_eq_of_ι F _ _ hs
    have ht : (colimit.ι F k₁).app _ (M F u₁ ((F.obj m).δ 0 (M F w₂ e'))) =
        (colimit.ι F k₁).app _ (M F u₁ (M F w₁ b)) := by
      rw [ι_app_map, ι_app_map, app_δ, hι, e.tgt_eq, ι_app_map, hb]
    obtain ⟨k₂, u₂, hu₂⟩ := exists_eq_of_ι F _ _ ht
    refine ⟨k₂, w₁ ≫ u₁ ≫ u₂, π₀.sound (Edge.mk (M F (u₁ ≫ u₂) (M F w₂ e')) ?_ ?_)⟩
    · rw [← M_comp, ← app_δ, ← app_δ]
      refine (congrArg (M F u₂) hu₁).trans ?_
      simp only [M_comp, Category.assoc]
    · rw [← M_comp, ← app_δ, ← app_δ]
      refine hu₂.trans ?_
      simp only [M_comp, Category.assoc]
  | refl v =>
    intro j a b ha hb
    obtain ⟨k, u, hu⟩ := exists_eq_of_ι F a b (ha.trans hb.symm)
    exact ⟨k, u, by rw [M, hu]⟩
  | symm v w _ ih =>
    intro j a b ha hb
    obtain ⟨k, u, hu⟩ := ih j b a hb ha
    exact ⟨k, u, hu.symm⟩
  | trans v w z _ _ ih₁ ih₂ =>
    intro j a b ha hb
    obtain ⟨j', c, hc⟩ := exists_rep F _ w
    obtain ⟨m, w₁, w₂, -⟩ := IsFilteredOrEmpty.cocone_objs j j'
    obtain ⟨k₁, u₁, hu₁⟩ := ih₁ m (M F w₁ a) (M F w₂ c)
      (by rw [ι_app_map, ha]) (by rw [ι_app_map, hc])
    obtain ⟨k₂, u₂, hu₂⟩ := ih₂ m (M F w₂ c) (M F w₁ b)
      (by rw [ι_app_map, hc]) (by rw [ι_app_map, hb])
    obtain ⟨n, v₁, v₂, -⟩ := IsFilteredOrEmpty.cocone_objs k₁ k₂
    obtain ⟨n', t, ht⟩ := IsFilteredOrEmpty.cocone_maps (u₁ ≫ v₁) (u₂ ≫ v₂)
    have ht' : u₁ ≫ v₁ ≫ t = u₂ ≫ v₂ ≫ t := by simpa only [Category.assoc] using ht
    have e₁ := π₀_mk_map F (v₁ ≫ t) hu₁
    have e₂ := π₀_mk_map F (v₂ ≫ t) hu₂
    change π₀.mk (M F _ (M F _ _)) = π₀.mk (M F _ (M F _ _)) at e₁ e₂
    simp only [M_comp, Category.assoc] at e₁ e₂
    rw [ht'] at e₁
    refine ⟨n', w₁ ≫ u₁ ≫ v₁ ≫ t, ?_⟩
    rw [ht']
    exact e₁.trans e₂

/-- The diagram of components. -/
noncomputable def π₀Diagram : J ⥤ Type u := F ⋙ π₀Functor

/-- The cocone of components over the colimit. -/
noncomputable def π₀Cocone : Cocone (π₀Diagram F) := π₀Functor.mapCocone (colimit.cocone F)

/-- **Filtered colimits commute with simplicial components.** -/
noncomputable def isColimit_π₀Cocone : IsColimit (π₀Cocone F) := by
  refine Types.FilteredColimit.isColimitOf' _ _ (fun a => ?_) (fun j b b' hbb' => ?_)
  · obtain ⟨v, rfl⟩ := π₀.mk_surjective a
    obtain ⟨j, a, rfl⟩ := exists_rep F _ v
    exact ⟨j, π₀.mk a, rfl⟩
  · obtain ⟨a, rfl⟩ := π₀.mk_surjective b
    obtain ⟨a', rfl⟩ := π₀.mk_surjective b'
    have h : π₀.mk ((colimit.ι F j).app _ a) = π₀.mk ((colimit.ι F j).app _ a') := hbb'
    obtain ⟨k, u, hu⟩ := descend_π₀ F ((π₀.mk_eq_mk_iff _ _).1 h) j a a' rfl rfl
    exact ⟨k, u, hu⟩

end PiZero

end KanCx

end StableAdams.GammaSpaceHomotopyTheory
