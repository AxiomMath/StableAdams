module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.SplitSpherePoints
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.GradedZigzag
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic point simplicial space of a simplicial complex scheme

For a simplicial scheme `K` over `Spec ℂ` (`K : SimpOver SpecC`), the analytic point diagram is
`s ↦ ptFunctor.obj (Over.mk (K.str.app s))`, the complex points of `K_s` with their analytic
topology, with operators `Pt.map (K.X.map θ)`. It is a genuine functor
`SimplexCategoryᵒᵖ ⥤ TopCat`, and a map of simplicial schemes over `ℂ` induces a natural
transformation, functorially. This uses `ptFunctor`, not the discrete point simplicial set.

The mixed interval labels `Mixed s` (neither constant zero nor constant one) are exactly the
surjective monotone maps `[s] ↠ [1]`, by the identity on the underlying map; restricting a label
along an ordinal map gives again a surjective label, a constant-zero label or a constant-one
label, the last two told apart by the value at `0`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

/-! ### The analytic point diagram -/

namespace SimpOver

variable (K L M : SimpOver SpecC)

/-- The structure map of `K_s` as a complex scheme. -/
abbrev overObj (s : SimplexCategoryᵒᵖ) : Over SpecC := Over.mk (K.str.app s)

/-- The operator `K_s ⟶ K_r` as a morphism over `ℂ`. -/
def overMap {s r : SimplexCategoryᵒᵖ} (θ : s ⟶ r) : K.overObj s ⟶ K.overObj r :=
  Over.homMk (K.X.map θ) (by
    have := K.str.naturality θ
    simp only [Functor.const_obj_map, Category.comp_id] at this
    exact this)

/-- The analytic point simplicial space `s ↦ P(K_s)` (analytic topology). -/
def ptSimp : SimplexCategoryᵒᵖ ⥤ TopCat.{0} where
  obj s := ptFunctor.obj (K.overObj s)
  map θ := ptFunctor.map (K.overMap θ)
  map_id s := by
    rw [← ptFunctor.map_id]
    congr 1
    ext : 1
    exact K.X.map_id s
  map_comp θ θ' := by
    rw [← ptFunctor.map_comp]
    congr 1
    ext : 1
    exact K.X.map_comp θ θ'

lemma ptSimp_obj (s : SimplexCategoryᵒᵖ) : K.ptSimp.obj s = TopCat.of (Pt (K.str.app s)) := rfl

/-- The operators act by composition of complex points with the scheme operators. -/
lemma ptSimp_map_apply {s r : SimplexCategoryᵒᵖ} (θ : s ⟶ r) (x : Pt (K.str.app s)) :
    (K.ptSimp.map θ x : Pt (K.str.app r)) =
      Pt.map (K.str.app s) (K.X.map θ) (K.overMap θ).w x := rfl

lemma ptSimp_map_val {s r : SimplexCategoryᵒᵖ} (θ : s ⟶ r) (x : Pt (K.str.app s)) :
    Subtype.val (show Pt (K.str.app r) from K.ptSimp.map θ x) = x.1 ≫ K.X.map θ := rfl

variable {K L M}

/-- The analytic point map of a map of simplicial schemes over `ℂ`. -/
def ptSimpMap (φ : Hom K L) : K.ptSimp ⟶ L.ptSimp where
  app s := ptFunctor.map (Over.homMk (φ.f.app s) (by
    have := congrArg (fun t => t.app s) φ.w
    exact this))
  naturality s r θ := by
    show ptFunctor.map (K.overMap θ) ≫ ptFunctor.map _ = ptFunctor.map _ ≫ ptFunctor.map (L.overMap θ)
    rw [← ptFunctor.map_comp, ← ptFunctor.map_comp]
    congr 1
    ext : 1
    exact φ.f.naturality θ

lemma ptSimpMap_val (φ : Hom K L) (s : SimplexCategoryᵒᵖ) (x : Pt (K.str.app s)) :
    Subtype.val (show Pt (L.str.app s) from (ptSimpMap φ).app s x) = x.1 ≫ φ.f.app s := rfl

end SimpOver

/-! ### Mixed labels are the surjective labels -/

section labels

variable {s r : SimplexCategory}

/-- The surjective interval labels `[s] ↠ [1]` (the label set of the split interval cone). -/
abbrev SurjLab (s : SimplexCategory) : Type := {a : s ⟶ ⦋1⦌ // Function.Surjective a}

instance (s : SimplexCategory) : TopologicalSpace (SurjLab s) := ⊥
instance (s : SimplexCategory) : DiscreteTopology (SurjLab s) := ⟨rfl⟩

instance (s : SimplexCategory) : TopologicalSpace (Mixed s) := ⊥
instance (s : SimplexCategory) : DiscreteTopology (Mixed s) := ⟨rfl⟩

lemma fin_two_cases (z : Fin 2) : z = 0 ∨ z = 1 := by fin_cases z <;> simp

lemma isConst_of_not_surjective (b : s ⟶ ⦋1⦌) (h : ¬ Function.Surjective b) :
    IsConst0 b ∨ IsConst1 b := by
  by_contra hc
  simp only [IsConst0, IsConst1, not_or, not_forall] at hc
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
  apply h
  intro y
  rcases fin_two_cases y with rfl | rfl
  · exact ⟨j, (fin_two_cases _).resolve_right hj⟩
  · exact ⟨i, (fin_two_cases _).resolve_left hi⟩

lemma surjective_iff_mixed (b : s ⟶ ⦋1⦌) : Function.Surjective b ↔ ¬ IsConst0 b ∧ ¬ IsConst1 b := by
  constructor
  · intro hs
    refine ⟨fun h0 => ?_, fun h1 => ?_⟩
    · obtain ⟨i, hi⟩ := hs 1
      have := h0 i
      exact absurd (hi.symm.trans this) (by decide)
    · obtain ⟨i, hi⟩ := hs 0
      have := h1 i
      exact absurd (hi.symm.trans this) (by decide)
  · rintro ⟨h0, h1⟩
    by_contra hs
    rcases isConst_of_not_surjective b hs with h | h
    exacts [h0 h, h1 h]

/-- Mixed labels are exactly the surjective labels, by the identity on the underlying map. -/
def mixedEquivSurj (s : SimplexCategory) : Mixed s ≃ SurjLab s where
  toFun a := ⟨a.1, (surjective_iff_mixed a.1).2 a.2⟩
  invFun a := ⟨a.1, (surjective_iff_mixed a.1).1 a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma mixedEquivSurj_val (a : Mixed s) : (mixedEquivSurj s a).1 = a.1 := rfl

/-- A non-surjective label is constant at its value at `0`. -/
lemma const0_iff_of_not_surjective (b : s ⟶ ⦋1⦌) (h : ¬ Function.Surjective b) :
    IsConst0 b ↔ b 0 ≠ 1 := by
  rcases isConst_of_not_surjective b h with h0 | h1
  · refine ⟨fun _ => ?_, fun _ => h0⟩
    rw [show b 0 = b.toOrderHom 0 from rfl, h0 0]; decide
  · refine ⟨fun h0 => absurd h0 (not_isConst0_of_isConst1 h1), fun hne => absurd ?_ hne⟩
    exact h1 0

lemma const1_iff_of_not_surjective (b : s ⟶ ⦋1⦌) (h : ¬ Function.Surjective b) :
    IsConst1 b ↔ b 0 = 1 := by
  rcases isConst_of_not_surjective b h with h0 | h1
  · refine ⟨fun h1 => absurd h0 (not_isConst0_of_isConst1 h1), fun he => ?_⟩
    have := h0 0
    exact absurd (he.symm.trans this) (by decide)
  · exact ⟨fun _ => h1 0, fun _ => h1⟩

end labels


/-! ### Coordinates of the analytic points of an interval cone -/

section coneCoord

variable {U V : Scheme.{0}} (pU : U ⟶ SpecC) (pV : V ⟶ SpecC) (f : U ⟶ V) (hf : f ≫ pV = pU)

/-- `Σ_{a mixed} P ≃ₜ SurjLab s × P` (discrete labels). -/
def labelSigmaHomeo (s : SimplexCategory) (P : Type) [TopologicalSpace P] :
    (Σ _ : Mixed s, P) ≃ₜ SurjLab s × P where
  toFun q := (mixedEquivSurj s q.1, q.2)
  invFun q := ⟨(mixedEquivSurj s).symm q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun a =>
    show Continuous fun x : P => (mixedEquivSurj s a, x) from continuous_const.prodMk continuous_id
  continuous_invFun := continuous_prod_of_discrete_left.2 fun a =>
    show Continuous (Sigma.mk (β := fun _ : Mixed s => P) ((mixedEquivSurj s).symm a)) from continuous_sigmaMk

/-- The coordinate space `* ⊔ P(V) ⊔ (SurjLab s × P(U))` of the points of `C(f)_s`. -/
abbrev ConeCoord (s : SimplexCategory) : Type := Unit ⊕ Pt pV ⊕ (SurjLab s × Pt pU)

/-- The analytic points of `C(f)_s = ℂ ⨿ (V ⨿ ∐_{mixed} U)` in coordinates. -/
def coneCoordHomeo (s : SimplexCategory) : ConeCoord pU pV s ≃ₜ Pt (coneStrApp pU pV s) :=
  (Homeomorph.sumCongr (Homeomorph.refl Unit)
    (Homeomorph.sumCongr (Homeomorph.refl _) (labelSigmaHomeo s _).symm)).trans
  ((Homeomorph.sumCongr (Homeomorph.refl Unit)
    ((Homeomorph.sumCongr (Homeomorph.refl _)
      (sigmaPtHomeomorph (fun _ : Mixed s => U) (fun _ => pU))).trans
      (coprodPtHomeomorph pV (Sigma.desc fun _ : Mixed s => pU)))).trans
    (splitPtHomeomorph (coprod.desc pV (Sigma.desc fun _ : Mixed s => pU))))

/-- The complement points `P(V ⨿ ∐_{mixed} U) ≃ₜ P(V) ⊔ (SurjLab s × P(U))`, inverse direction. -/
def coneComplHomeo (s : SimplexCategory) :
    Pt pV ⊕ (SurjLab s × Pt pU) ≃ₜ Pt (coprod.desc pV (Sigma.desc fun _ : Mixed s => pU)) :=
  ((Homeomorph.sumCongr (Homeomorph.refl _) (labelSigmaHomeo s _).symm)).trans
    ((Homeomorph.sumCongr (Homeomorph.refl _)
      (sigmaPtHomeomorph (fun _ : Mixed s => U) (fun _ => pU))).trans
      (coprodPtHomeomorph pV (Sigma.desc fun _ : Mixed s => pU)))

lemma coneCoordHomeo_eq (s : SimplexCategory) (p : ConeCoord pU pV s) :
    coneCoordHomeo pU pV s p =
      splitPtHomeomorph _ (Sum.map id (coneComplHomeo pU pV s) p) := by
  rcases p with ⟨⟩ | q
  · rfl
  · rfl

variable {pU pV}

lemma coneCoordHomeo_base (s : SimplexCategory) :
    (coneCoordHomeo pU pV s (Sum.inl ())).1 = coprod.inl := splitPtHomeomorph_inl _

lemma coneCoordHomeo_end (s : SimplexCategory) (v : Pt pV) :
    (coneCoordHomeo pU pV s (Sum.inr (Sum.inl v))).1 =
      v.1 ≫ (coprod.inl : V ⟶ V ⨿ ∐ fun _ : Mixed s => U) ≫ coprod.inr := by
  show (v.1 ≫ coprod.inl) ≫ coprod.inr = _
  rw [Category.assoc]

lemma coneCoordHomeo_mixed (s : SimplexCategory) (a : SurjLab s) (u : Pt pU) :
    (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))).1 =
      u.1 ≫ Sigma.ι (fun _ : Mixed s => U) ((mixedEquivSurj s).symm a) ≫ coprod.inr ≫ coprod.inr := by
  show ((u.1 ≫ Sigma.ι (fun _ : Mixed s => U) ((mixedEquivSurj s).symm a)) ≫
    (coprod.inr : (∐ fun _ : Mixed s => U) ⟶ V ⨿ ∐ fun _ : Mixed s => U)) ≫ coprod.inr = _
  simp only [Category.assoc]

/-- The analytic operator of `θ : [r] ⟶ [s]` on the points of the cone. -/
abbrev conePtOp {r s : SimplexCategory} (θ : r ⟶ s) : Pt (coneStrApp pU pV s) → Pt (coneStrApp pU pV r) :=
  Pt.map _ (coneMap pU f θ) (coneMap_coneStrApp pU pV f hf θ)

variable {r s : SimplexCategory} (θ : r ⟶ s)

/-- Operator case: the basepoint stays the basepoint. -/
theorem conePtOp_base :
    conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inl ())) = coneCoordHomeo pU pV r (Sum.inl ()) := by
  apply Subtype.ext
  show (coneCoordHomeo pU pV s (Sum.inl ())).1 ≫ coneMap pU f θ = _
  rw [coneCoordHomeo_base, coneCoordHomeo_base, inl_coneMap]

/-- Operator case: the constant `V` end is preserved pointwise. -/
theorem conePtOp_end (v : Pt pV) :
    conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inr (Sum.inl v))) =
      coneCoordHomeo pU pV r (Sum.inr (Sum.inl v)) := by
  apply Subtype.ext
  show (coneCoordHomeo pU pV s (Sum.inr (Sum.inl v))).1 ≫ coneMap pU f θ = _
  rw [coneCoordHomeo_end, coneCoordHomeo_end]
  simp only [Category.assoc]
  rw [inr_inl_coneMap]

lemma conePtOp_mixed_val (a : SurjLab s) (u : Pt pU) :
    (conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u))))).1 =
      u.1 ≫ coneLabelMap pU f (θ ≫ a.1) := by
  show (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))).1 ≫ coneMap pU f θ = _
  rw [coneCoordHomeo_mixed]
  simp only [Category.assoc]
  rw [ι_inr_inr_coneMap]
  rfl

/-- Operator case: a mixed label whose restriction is surjective stays mixed. -/
theorem conePtOp_mixed_surj (a : SurjLab s) (u : Pt pU) (h : Function.Surjective (θ ≫ a.1)) :
    conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))) =
      coneCoordHomeo pU pV r (Sum.inr (Sum.inr (⟨θ ≫ a.1, h⟩, u))) := by
  classical
  apply Subtype.ext
  rw [conePtOp_mixed_val, coneCoordHomeo_mixed]
  obtain ⟨h0, h1⟩ := (surjective_iff_mixed _).1 h
  unfold coneLabelMap
  rw [dite_eq_right h0, dite_eq_right h1]
  rfl

/-- Operator case: a mixed label restricting to the constant-one label goes to the `V` end by `f`. -/
theorem conePtOp_mixed_one (a : SurjLab s) (u : Pt pU) (h : ¬ Function.Surjective (θ ≫ a.1))
    (h1 : (θ ≫ a.1) 0 = 1) :
    conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))) =
      coneCoordHomeo pU pV r (Sum.inr (Sum.inl (Pt.map pU f hf u))) := by
  classical
  apply Subtype.ext
  rw [conePtOp_mixed_val, coneCoordHomeo_end]
  have hc1 := (const1_iff_of_not_surjective _ h).2 h1
  unfold coneLabelMap
  rw [dite_eq_right (not_isConst0_of_isConst1 hc1), dite_eq_left hc1]
  rfl

/-- Operator case: a mixed label restricting to the constant-zero label goes to the basepoint. -/
theorem conePtOp_mixed_zero (a : SurjLab s) (u : Pt pU) (h : ¬ Function.Surjective (θ ≫ a.1))
    (h1 : ¬ (θ ≫ a.1) 0 = 1) :
    conePtOp f hf θ (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))) =
      coneCoordHomeo pU pV r (Sum.inl ()) := by
  classical
  apply Subtype.ext
  rw [conePtOp_mixed_val, coneCoordHomeo_base]
  have hc0 := (const0_iff_of_not_surjective _ h).2 h1
  unfold coneLabelMap
  rw [dite_eq_left hc0, ← Category.assoc, u.2, Category.id_comp]

end coneCoord


/-! ### Square-induced maps of cones in coordinates -/

section coneHomCoord

variable {U V U' V' : Scheme.{0}} {pU : U ⟶ SpecC} {pV : V ⟶ SpecC} {pU' : U' ⟶ SpecC}
  {pV' : V' ⟶ SpecC} (g : U ⟶ U') (h : V ⟶ V') (hg : g ≫ pU' = pU) (hh : h ≫ pV' = pV)

/-- The analytic point map of the degreewise map `coneHomApp g h` induced by a square. -/
abbrev conePtHom (s : SimplexCategory) : Pt (coneStrApp pU pV s) → Pt (coneStrApp pU' pV' s) :=
  Pt.map _ (coneHomApp g h s) (coneHomApp_coneStrApp g h hg hh s)

theorem conePtHom_base (s : SimplexCategory) :
    conePtHom g h hg hh s (coneCoordHomeo pU pV s (Sum.inl ())) = coneCoordHomeo pU' pV' s (Sum.inl ()) := by
  apply Subtype.ext
  show (coneCoordHomeo pU pV s (Sum.inl ())).1 ≫ coneHomApp g h s = _
  rw [coneCoordHomeo_base, coneCoordHomeo_base, coneHomApp, coprod.inl_desc]

theorem conePtHom_end (s : SimplexCategory) (v : Pt pV) :
    conePtHom g h hg hh s (coneCoordHomeo pU pV s (Sum.inr (Sum.inl v))) =
      coneCoordHomeo pU' pV' s (Sum.inr (Sum.inl (Pt.map pV h hh v))) := by
  apply Subtype.ext
  show (coneCoordHomeo pU pV s (Sum.inr (Sum.inl v))).1 ≫ coneHomApp g h s = _
  rw [coneCoordHomeo_end, coneCoordHomeo_end, coneHomApp]
  simp only [Category.assoc, coprod.inr_desc, coprod.inl_desc]
  rfl

theorem conePtHom_mixed (s : SimplexCategory) (a : SurjLab s) (u : Pt pU) :
    conePtHom g h hg hh s (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))) =
      coneCoordHomeo pU' pV' s (Sum.inr (Sum.inr (a, Pt.map pU g hg u))) := by
  apply Subtype.ext
  show (coneCoordHomeo pU pV s (Sum.inr (Sum.inr (a, u)))).1 ≫ coneHomApp g h s = _
  rw [coneCoordHomeo_mixed, coneCoordHomeo_mixed, coneHomApp]
  simp only [Category.assoc, coprod.inr_desc, Sigma.ι_desc]
  rfl

end coneHomCoord

/-! ### The analytic `D^n` and `S` -/

section spheres

variable (n : ℕ)

/-- The structure map of the punctured affine space `U_n ⟶ Spec ℂ`. -/
abbrev punctStr : AffU SpecC n ⟶ SpecC := (puncturedOpens SpecC n).ι ≫ affStr n

/-- The puncture homeomorphism carries the actual inclusion `U_n ⊆ 𝔸^n` to the subtype inclusion
`ℂ^n ∖ 0 ⊆ ℂ^n` (the witness equation of `analytic_affine_puncture_coordinate_models`). -/
theorem punctHomeo_incl (u : Pt (punctStr n)) :
    ((punctHomeo n u : ({0}ᶜ : Set (Fin n → ℂ))) : Fin n → ℂ) =
      affHomeo n (Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl u) := by
  rw [affHomeo, affPtCoordHomeomorph_apply]
  exact ((analytic_affine_puncture_coordinate_models n).2.1).choose_spec u

/-- The analytic coordinate space of `D^n_s`: `* ⊔ ℂ^n ⊔ (SurjLab s × (ℂ^n ∖ 0))`. -/
abbrev DCoord (s : SimplexCategory) : Type :=
  Unit ⊕ (Fin n → ℂ) ⊕ (SurjLab s × ({0}ᶜ : Set (Fin n → ℂ)))

/-- The analytic coordinate space of `S_s`: `* ⊔ * ⊔ (SurjLab s × (ℂ ∖ 0))`. -/
abbrev SCoord (s : SimplexCategory) : Type :=
  Unit ⊕ Unit ⊕ (SurjLab s × ({0}ᶜ : Set (Fin 1 → ℂ)))

/-- The analytic points of
`D^n_s` in coordinates, the affine and punctured summands with their analytic topologies. -/
def DPtHomeo (s : SimplexCategory) :
    (Dover SpecC n).ptSimp.obj (op s) ≃ₜ DCoord n s :=
  (coneCoordHomeo (punctStr n) (affStr n) s).symm.trans
    (Homeomorph.sumCongr (Homeomorph.refl Unit)
      (Homeomorph.sumCongr (affHomeo n) (Homeomorph.prodCongr (Homeomorph.refl _) (punctHomeo n))))

/-- The analytic points of `S_s`
in coordinates. -/
def SPtHomeo (s : SimplexCategory) :
    (sphereSplitS SpecC).toOver.ptSimp.obj (op s) ≃ₜ SCoord s :=
  (coneCoordHomeo (punctStr 1) (𝟙 SpecC) s).symm.trans
    (Homeomorph.sumCongr (Homeomorph.refl Unit)
      (Homeomorph.sumCongr unitPt.symm (Homeomorph.prodCongr (Homeomorph.refl _) (punctHomeo 1))))

lemma DPtHomeo_symm_base (s : SimplexCategory) :
    (DPtHomeo n s).symm (Sum.inl ()) = coneCoordHomeo (punctStr n) (affStr n) s (Sum.inl ()) := rfl

lemma DPtHomeo_symm_end (s : SimplexCategory) (a : Fin n → ℂ) :
    (DPtHomeo n s).symm (Sum.inr (Sum.inl a)) =
      coneCoordHomeo (punctStr n) (affStr n) s (Sum.inr (Sum.inl ((affHomeo n).symm a))) := rfl

lemma DPtHomeo_symm_mixed (s : SimplexCategory) (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ))) :
    (DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v))) =
      coneCoordHomeo (punctStr n) (affStr n) s (Sum.inr (Sum.inr (l, (punctHomeo n).symm v))) := rfl

lemma SPtHomeo_symm_base (s : SimplexCategory) :
    (SPtHomeo s).symm (Sum.inl ()) = coneCoordHomeo (punctStr 1) (𝟙 SpecC) s (Sum.inl ()) := rfl

lemma SPtHomeo_symm_end (s : SimplexCategory) :
    (SPtHomeo s).symm (Sum.inr (Sum.inl ())) =
      coneCoordHomeo (punctStr 1) (𝟙 SpecC) s (Sum.inr (Sum.inl (unitPt ()))) := rfl

lemma SPtHomeo_symm_mixed (s : SimplexCategory) (l : SurjLab s) (v : ({0}ᶜ : Set (Fin 1 → ℂ))) :
    (SPtHomeo s).symm (Sum.inr (Sum.inr (l, v))) =
      coneCoordHomeo (punctStr 1) (𝟙 SpecC) s (Sum.inr (Sum.inr (l, (punctHomeo 1).symm v))) := rfl

variable {n} {r s : SimplexCategory} (θ : r ⟶ s)

lemma DPtHomeo_end_any (w : Pt (affStr n)) :
    DPtHomeo n s (coneCoordHomeo (punctStr n) (affStr n) s (Sum.inr (Sum.inl w))) =
      Sum.inr (Sum.inl (affHomeo n w)) := by
  conv_lhs => rw [show w = (affHomeo n).symm (affHomeo n w) by simp]
  rw [← DPtHomeo_symm_end, Homeomorph.apply_symm_apply]

lemma SPtHomeo_end_any (w : Pt (𝟙 SpecC)) :
    SPtHomeo s (coneCoordHomeo (punctStr 1) (𝟙 SpecC) s (Sum.inr (Sum.inl w))) = Sum.inr (Sum.inl ()) := by
  rw [Subsingleton.elim w (unitPt ()), ← SPtHomeo_symm_end, Homeomorph.apply_symm_apply]

lemma SPtHomeo_mixed_any (l : SurjLab s) (w : Pt (punctStr 1)) :
    SPtHomeo s (coneCoordHomeo (punctStr 1) (𝟙 SpecC) s (Sum.inr (Sum.inr (l, w)))) =
      Sum.inr (Sum.inr (l, punctHomeo 1 w)) := by
  conv_lhs => rw [show w = (punctHomeo 1).symm (punctHomeo 1 w) by simp]
  rw [← SPtHomeo_symm_mixed, Homeomorph.apply_symm_apply]

/-- The analytic operator of `D^n` along `θ : [r] ⟶ [s]`. -/
abbrev DOp (x : (Dover SpecC n).ptSimp.obj (op s)) : (Dover SpecC n).ptSimp.obj (op r) :=
  (Dover SpecC n).ptSimp.map θ.op x

lemma DOp_eq (p : ConeCoord (punctStr n) (affStr n) s) :
    DOp θ (coneCoordHomeo (punctStr n) (affStr n) s p) =
      conePtOp (puncturedOpens SpecC n).ι rfl θ (coneCoordHomeo (punctStr n) (affStr n) s p) := rfl

/-- Operator cases for the analytic `D^n`: the
basepoint, the affine end and a mixed label with surjective restriction. -/
theorem DPt_op_base : DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inl ()))) = Sum.inl () := by
  rw [DPtHomeo_symm_base, DOp_eq, conePtOp_base, ← DPtHomeo_symm_base, Homeomorph.apply_symm_apply]

theorem DPt_op_end (a : Fin n → ℂ) :
    DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inl a)))) = Sum.inr (Sum.inl a) := by
  rw [DPtHomeo_symm_end, DOp_eq, conePtOp_end]
  show DPtHomeo n r ((DPtHomeo n r).symm (Sum.inr (Sum.inl a))) = _
  rw [Homeomorph.apply_symm_apply]

theorem DPt_op_mixed_surj (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ)))
    (h : Function.Surjective (θ ≫ l.1)) :
    DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v))))) =
      Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v)) := by
  rw [DPtHomeo_symm_mixed, DOp_eq, conePtOp_mixed_surj _ _ _ _ _ h]
  show DPtHomeo n r ((DPtHomeo n r).symm (Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v)))) = _
  rw [Homeomorph.apply_symm_apply]

/-- Operator case for `D^n`: a mixed label restricting to the constant-one label goes to the
affine end by the actual inclusion `ℂ^n ∖ 0 ⊆ ℂ^n`. -/
theorem DPt_op_mixed_one (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ)))
    (h : ¬ Function.Surjective (θ ≫ l.1)) (h1 : (θ ≫ l.1) 0 = 1) :
    DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v))))) =
      Sum.inr (Sum.inl (v : Fin n → ℂ)) := by
  rw [DPtHomeo_symm_mixed, DOp_eq, conePtOp_mixed_one _ _ _ _ _ h h1, DPtHomeo_end_any,
    ← punctHomeo_incl, Homeomorph.apply_symm_apply]

/-- Operator case for `D^n`: a mixed label restricting to the constant-zero label goes to the
basepoint. -/
theorem DPt_op_mixed_zero (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ)))
    (h : ¬ Function.Surjective (θ ≫ l.1)) (h1 : ¬ (θ ≫ l.1) 0 = 1) :
    DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr (Sum.inr (l, v))))) = Sum.inl () := by
  rw [DPtHomeo_symm_mixed, DOp_eq, conePtOp_mixed_zero _ _ _ _ _ h h1, ← DPtHomeo_symm_base,
    Homeomorph.apply_symm_apply]

/-- The analytic operator of `S` along `θ`. -/
abbrev SOp (x : (sphereSplitS SpecC).toOver.ptSimp.obj (op s)) :
    (sphereSplitS SpecC).toOver.ptSimp.obj (op r) :=
  (sphereSplitS SpecC).toOver.ptSimp.map θ.op x

lemma SOp_eq (p : ConeCoord (punctStr 1) (𝟙 SpecC) s) :
    SOp θ (coneCoordHomeo (punctStr 1) (𝟙 SpecC) s p) =
      conePtOp (punctStr 1) (Category.comp_id _) θ (coneCoordHomeo (punctStr 1) (𝟙 SpecC) s p) := rfl

/-- Operator cases for the analytic `S`. -/
theorem SPt_op_base : SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inl ()))) = Sum.inl () := by
  rw [SPtHomeo_symm_base, SOp_eq, conePtOp_base, ← SPtHomeo_symm_base, Homeomorph.apply_symm_apply]

theorem SPt_op_end : SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inl ())))) =
    Sum.inr (Sum.inl ()) := by
  rw [SPtHomeo_symm_end, SOp_eq, conePtOp_end, ← SPtHomeo_symm_end, Homeomorph.apply_symm_apply]

theorem SPt_op_mixed_surj (l : SurjLab s) (v : ({0}ᶜ : Set (Fin 1 → ℂ)))
    (h : Function.Surjective (θ ≫ l.1)) :
    SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v))))) =
      Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v)) := by
  rw [SPtHomeo_symm_mixed, SOp_eq, conePtOp_mixed_surj _ _ _ _ _ h]
  show SPtHomeo r ((SPtHomeo r).symm (Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v)))) = _
  rw [Homeomorph.apply_symm_apply]

theorem SPt_op_mixed_one (l : SurjLab s) (v : ({0}ᶜ : Set (Fin 1 → ℂ)))
    (h : ¬ Function.Surjective (θ ≫ l.1)) (h1 : (θ ≫ l.1) 0 = 1) :
    SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v))))) = Sum.inr (Sum.inl ()) := by
  rw [SPtHomeo_symm_mixed, SOp_eq, conePtOp_mixed_one _ _ _ _ _ h h1, SPtHomeo_end_any]

theorem SPt_op_mixed_zero (l : SurjLab s) (v : ({0}ᶜ : Set (Fin 1 → ℂ)))
    (h : ¬ Function.Surjective (θ ≫ l.1)) (h1 : ¬ (θ ≫ l.1) 0 = 1) :
    SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr (Sum.inr (l, v))))) = Sum.inl () := by
  rw [SPtHomeo_symm_mixed, SOp_eq, conePtOp_mixed_zero _ _ _ _ _ h h1, ← SPtHomeo_symm_base,
    Homeomorph.apply_symm_apply]

/-! ### The analytic collapse `z` -/

/-- The analytic point map of `z : D^1 ⟶ S` in degree `s`. -/
abbrev zPt (s : SimplexCategory) (x : (Dover SpecC 1).ptSimp.obj (op s)) :
    (sphereSplitS SpecC).toOver.ptSimp.obj (op s) :=
  (SimpOver.ptSimpMap (zHom SpecC).toOver).app (op s) x

/-- The analytic collapse: in coordinates
`z` is the identity on the basepoint and on mixed labels (`g = id` on `ℂ ∖ 0`), and collapses the
affine end `ℂ` to the terminal end (`h` terminal). -/
theorem zPt_coord (s : SimplexCategory) :
    SPtHomeo s (zPt s ((DPtHomeo 1 s).symm (Sum.inl ()))) = Sum.inl () ∧
    (∀ a : Fin 1 → ℂ, SPtHomeo s (zPt s ((DPtHomeo 1 s).symm (Sum.inr (Sum.inl a)))) =
      Sum.inr (Sum.inl ())) ∧
    ∀ (l : SurjLab s) (v : ({0}ᶜ : Set (Fin 1 → ℂ))),
      SPtHomeo s (zPt s ((DPtHomeo 1 s).symm (Sum.inr (Sum.inr (l, v))))) = Sum.inr (Sum.inr (l, v)) := by
  have hz : ∀ p, zPt s (coneCoordHomeo (punctStr 1) (affStr 1) s p) =
      conePtHom (𝟙 (AffU SpecC 1)) (AffA SpecC 1 ↘ SpecC) (Category.id_comp _) (Category.comp_id _) s
        (coneCoordHomeo (punctStr 1) (affStr 1) s p) := fun _ => rfl
  refine ⟨?_, fun a => ?_, fun l v => ?_⟩
  · rw [DPtHomeo_symm_base, hz, conePtHom_base, ← SPtHomeo_symm_base, Homeomorph.apply_symm_apply]
  · rw [DPtHomeo_symm_end, hz, conePtHom_end, SPtHomeo_end_any]
  · rw [DPtHomeo_symm_mixed, hz, conePtHom_mixed, SPtHomeo_mixed_any,
      show Pt.map (punctStr 1) (𝟙 (AffU SpecC 1)) (Category.id_comp _) ((punctHomeo 1).symm v) =
        (punctHomeo 1).symm v from Subtype.ext (Category.comp_id _), Homeomorph.apply_symm_apply]

end spheres

end

end StableAdams.AlgebraicPermutativeCategories
