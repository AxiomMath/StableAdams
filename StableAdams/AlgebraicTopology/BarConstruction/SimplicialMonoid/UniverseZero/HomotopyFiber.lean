module

public import StableAdams.AlgebraicTopology.BarConstruction.SimplicialMonoid.UniverseZero.HomotopyCartesian
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyFiber.ContractibleCorner
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.WeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
public import Mathlib

@[expose] public section

/-!
# The homotopy fibres of `BM → BG` for strict simplicial monoids

For a map `f : M ⟶ G` of simplicial monoids (universe `0`):

* `pointHom f : (M on *) → (G on *)`, `toSelfVia f : (M on G through f) → (G on G)`; the strict square
  `B(*, M, G) → B(*, G, G)` over **`BM → BG`** (`bMap f`, the diagonal of the bars);
* `r0`, `t0`: the degree-`0` rows `G ≅ B_0(*, M, G)` and `Δ⁰ ≅ B_0(*, M, *)`;
* **`hc_vertex`**: if left translations of `G` by vertices are weak, `G → diag B(*, M, G)` is the homotopy fibre of
  `diag B(*, M, G) → BM` over its unique vertex (`ConstantPositiveRunCompletion.vertex_hc` through `vertex_hc_projVia` and
  `StrongCotensorPrefixRefinement.hc_of_iso_left`);
* **`hc_bSquare`**: the square `B(*, M, G) → B(*, G, G)` over `BM → BG` is homotopy cartesian
  (`FreeCategoryGroupoidCompletion.hc_of_fibres`: both fibres are `G`, and the map of fibres is the identity);
* **`wcontr_bar_self`**: `B(*, G, G)` is weakly contractible (`1` is initial in every action category);
* **`surjective_rz_projVia`**: the realized projection `|B(*, M, G)| → |BM|` is onto;
* **`tAcyclic_hofib_bMap`**: **if in addition the McDuff–Segal hypotheses hold** (right translation by
  `f ℓ` is an integral quasi-isomorphism and `H_*(f)` is the localization of `H_*(M)` at right translation by `ℓ`),
  **every homotopy fibre of `|BM| → |BG|` is integrally acyclic** (`acyclic_bar_actVia` and the generic
  `Hofib.tAcyclic_hofib_of_hc`).

No grouplike hypothesis on `M` is used.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar

open StableAdams.ConnectiveComplexKTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.ConnectiveComplexKTheory.HomologicalFibre
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Hofib

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {M G : SimplexCategoryᵒᵖ ⥤ MonCat.{0}} (f : M ⟶ G)

/-! ### The comparison maps -/

/-- The map of point actions given by `f`. -/
def pointHom : SActHom (pointAct M) (pointAct G) where
  φ := f
  g := 𝟙 _
  equiv _ _ _ := rfl

/-- The map of actions `(M on G through f) → (G on G)` given by `f` and the identity of `G`. -/
def toSelfVia : SActHom (actVia f) (actVia (𝟙 G)) where
  φ := f
  g := 𝟙 _
  equiv _ _ _ := rfl

/-- **The map of classifying spaces** `BM → BG`. -/
abbrev bMap : Bisimplicial.diag.obj (barB (pointAct M)) ⟶ Bisimplicial.diag.obj (barB (pointAct G)) :=
  Bisimplicial.diag.map (barMap (pointHom f))

lemma bSquare_w : Bisimplicial.diag.map (barMap (projVia f)) ≫ bMap f =
    Bisimplicial.diag.map (barMap (toSelfVia f)) ≫ Bisimplicial.diag.map (barMap (projVia (𝟙 G))) := by
  rw [← Functor.map_comp, ← Functor.map_comp, barMap_comp, barMap_comp]
  congr 2

/-! ### Degree-zero rows -/

variable {f}

lemma row0_pt_subsingleton (n : SimplexCategoryᵒᵖ) :
    Subsingleton (((barB (pointAct M)).obj (op ⦋0⦌)).obj n) :=
  ⟨fun _ _ => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit) _ _)⟩

/-- The unique vertex of `B_0(*, M, *)`. -/
def v0pt : ((barB (pointAct M)).obj (op ⦋0⦌)) _⦋0⦌ :=
  ComposableArrows.mk₀ (show ActCat (pointAct M) (op ⦋0⦌) from PUnit.unit)

/-- `Δ⁰ ≅ B_0(*, M, *)`. -/
def t0 (M : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) : (Δ[0] : SSet.{0}) ⟶ (barB (pointAct M)).obj (op ⦋0⦌) :=
  SSet.const v0pt

instance isIso_t0 : IsIso (t0 M) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  rw [isIso_iff_bijective]
  have := row0_pt_subsingleton (M := M) n
  have := subsingleton_pt_obj n
  exact ⟨fun a b _ => Subsingleton.elim a b, fun z => ⟨(Δ[0] : SSet.{0}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
    (SSet.stdSimplex.obj₀Equiv.symm 0), Subsingleton.elim _ _⟩⟩

variable (f)

/-- `G ≅ B_0(*, M, G)`: the strings of length zero. -/
def r0 : (G ⋙ forget MonCat) ⟶ (barB (actVia f)).obj (op ⦋0⦌) where
  app n := TypeCat.ofHom fun x => ComposableArrows.mk₀ (show ActCat (actVia f) n from x)
  naturality _ _ _ := by
    ext x
    exact ComposableArrows.ext₀ rfl

instance isIso_r0 : IsIso (r0 f) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun n => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => ?_, fun F => ⟨(F : ComposableArrows (ActCat (actVia f) n) 0).obj' 0, ?_⟩⟩
  · exact congrArg (fun F : ComposableArrows (ActCat (actVia f) n) 0 => F.obj' 0) h
  · exact ComposableArrows.ext₀ rfl

lemma r0_toSelfVia : r0 f ≫ (barMap (toSelfVia f)).app (op ⦋0⦌) = r0 (𝟙 G) := by
  ext n x
  exact ComposableArrows.ext₀ rfl

lemma r0_proj : StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt (G ⋙ forget MonCat) ≫ t0 M = r0 f ≫ (barMap (projVia f)).app (op ⦋0⦌) := by
  ext n x
  exact (row0_pt_subsingleton n).elim _ _

/-! ### The fibre squares -/

lemma diag_pt_subsingleton : Subsingleton ((Bisimplicial.diag.obj (barB (pointAct M))) _⦋0⦌) :=
  row0_pt_subsingleton _

/-- The fibre inclusion `G → diag B(*, M, G)`. -/
def iota : (G ⋙ forget MonCat) ⟶ Bisimplicial.diag.obj (barB (actVia f)) :=
  r0 f ≫ ConstantPositiveRunCompletion.vertexChart (barB (actVia f)) 0 0

lemma const_eq (b : (Bisimplicial.diag.obj (barB (pointAct M))) _⦋0⦌) :
    t0 M ≫ ConstantPositiveRunCompletion.vertexChart (barB (pointAct M)) 0 0 = SSet.const b :=
  SSet.yonedaEquiv.injective (diag_pt_subsingleton.elim _ _)

lemma iota_w (b : (Bisimplicial.diag.obj (barB (pointAct M))) _⦋0⦌) :
    StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt (G ⋙ forget MonCat) ≫ SSet.const b =
      iota f ≫ Bisimplicial.diag.map (barMap (projVia f)) := by
  rw [← const_eq b, ← Category.assoc, r0_proj, iota, Category.assoc, Category.assoc,
    ConstantPositiveRunCompletion.vertexChart_nat]

/-- Left translation by `f c` is left translation by the vertex `f c` of `G`. -/
lemma lTr_eq (c : M.obj (op ⦋0⦌)) : lTr f c = lTr (𝟙 G) (f.app _ c) := by
  ext n x
  change f.app n (vert c n) * (show G.obj n from x) = vert (f.app _ c) n * x
  rw [f_vert]

variable {f}

/-- **The fibre square over the vertex**: `G` is the homotopy fibre of `diag B(*, M, G) → BM`. -/
theorem hc_vertex (hL : ∀ c : M.obj (op ⦋0⦌), SSetW.IsWeakEquivalence (lTr f c))
    (b : (Bisimplicial.diag.obj (barB (pointAct M))) _⦋0⦌) :
    IsHomotopyCartesian sSetFact (SSet.const b) (Bisimplicial.diag.map (barMap (projVia f)))
      (StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion.pt (G ⋙ forget MonCat)) (iota f) (iota_w f b) :=
  StrongCotensorPrefixRefinement.hc_of_iso_left (vertex_hc_projVia hL) (r0 f) (t0 M) (const_eq b) (r0_proj f) rfl _

/-! ### The comparison square -/

/-- **The square `B(*, M, G) → B(*, G, G)` over `BM → BG` is homotopy cartesian.** -/
theorem hc_bSquare (hLG : ∀ c : G.obj (op ⦋0⦌), SSetW.IsWeakEquivalence (lTr (𝟙 G) c)) :
    IsHomotopyCartesian sSetFact (bMap f) (Bisimplicial.diag.map (barMap (projVia (𝟙 G))))
      (Bisimplicial.diag.map (barMap (projVia f))) (Bisimplicial.diag.map (barMap (toSelfVia f)))
      (bSquare_w f) := by
  have hL : ∀ c : M.obj (op ⦋0⦌), SSetW.IsWeakEquivalence (lTr f c) := fun c => by
    rw [lTr_eq]; exact hLG _
  refine FreeCategoryGroupoidCompletion.hc_of_fibres _ _ _ _ (bSquare_w f) (fun _ => G ⋙ forget MonCat) (fun _ => iota f)
    (fun b => iota_w f b) (fun b => hc_vertex hL b) (fun _ => G ⋙ forget MonCat) (fun _ => iota (𝟙 G))
    (fun b => iota_w (𝟙 G) b) (fun b => hc_vertex hLG b) (fun _ => 𝟙 _) (fun _ => ?_)
    (fun _ => SSetW.isWeakEquivalence_id _)
  rw [Category.id_comp, iota, iota, Category.assoc, ← ConstantPositiveRunCompletion.vertexChart_nat, ← Category.assoc, r0_toSelfVia]

/-! ### `B(*, G, G)` is weakly contractible -/

/-- `1` is initial in the action category of `G` on itself. -/
def isInitial_one_via (n : SimplexCategoryᵒᵖ) :
    IsInitial (C := ActCat (actVia (𝟙 G)) n) (show ActCat (actVia (𝟙 G)) n from (1 : G.obj n)) :=
  IsInitial.ofUniqueHom (fun y => ⟨show G.obj n from y, mul_one (show G.obj n from y)⟩)
    (fun y g => Subtype.ext (by
      have h := g.2
      change (show G.obj n from g.1) * (1 : G.obj n) = (show G.obj n from y) at h
      rw [mul_one] at h
      exact h))

/-- The bar of `G` acting on itself to the point (outer index the action degree). -/
def barNToPtVia (G : SimplexCategoryᵒᵖ ⥤ MonCat.{0}) :
    barN (actVia (𝟙 G)) ⟶ (Functor.const _).obj (Δ[0] : SSet.{0}) where
  app _ := SignedWordHammockDiagram.ThmA.toPt _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable (G) in
/-- **`B(*, G, G)` is weakly contractible.** -/
theorem wcontr_bar_self : SignedWordHammockDiagram.ThmA.WContr (Bisimplicial.diag.obj (barB (actVia (𝟙 G)))) := by
  have hcol : SSetW.IsWeakEquivalence (diagSSetMap (barNToPtVia G)) :=
    weak_diag_cols _ fun p => by
      change SSetW.IsWeakEquivalence (SignedWordHammockDiagram.ThmA.toPt _)
      exact SignedWordHammockDiagram.ThmA.toPoint_weak_of_initial (isInitial_one_via (G := G) (op ⦋p⦌))
  have hpt : IsIso (SignedWordHammockDiagram.ThmA.toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})))) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro K
    rw [isIso_iff_bijective]
    have := subsingleton_pt_obj K
    exact ⟨fun a b _ => Subsingleton.elim (α := (Δ[0] : SSet.{0}).obj K) a b,
      fun b => ⟨b, Subsingleton.elim (α := (Δ[0] : SSet.{0}).obj K) _ _⟩⟩
  have e : SignedWordHammockDiagram.ThmA.toPt (Bisimplicial.diag.obj (barB (actVia (𝟙 G)))) =
      (diagFlipIso (actVia (𝟙 G))).hom ≫ diagSSetMap (barNToPtVia G) ≫
        SignedWordHammockDiagram.ThmA.toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0}))) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold SignedWordHammockDiagram.ThmA.WContr
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso (diagFlipIso (actVia (𝟙 G))).hom).comp
    (hcol.comp (SSetW.isWeakEquivalence_of_isIso _))

/-! ### Surjectivity of the realized projection -/

variable (f)

theorem surjective_projVia_app (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((Bisimplicial.diag.map (barMap (projVia f))).app n) := by
  obtain ⟨⟨k⟩⟩ := n
  intro K
  refine ⟨ofData (actVia f) ((toData (pointAct M) (n := op ⦋k⦌) (p := k) K).1, show G.obj (op ⦋k⦌) from 1), ?_⟩
  refine (proj_eq f (n := op ⦋k⦌) (p := k) _).trans ?_
  simp only [toData_ofData]
  exact (congrArg (ofData (pointAct M)) (Prod.ext rfl (Subsingleton.elim (α := PUnit) _ _))).trans
    (ofData_toData (pointAct M) K)

theorem surjective_rz_projVia : Function.Surjective (RestrictedEndRoofComparison.rz (Bisimplicial.diag.map (barMap (projVia f)))) := by
  have : Epi (Bisimplicial.diag.map (barMap (projVia f))) := by
    refine @NatTrans.epi_of_epi_app _ _ _ _ _ _ _ fun n => ?_
    exact (epi_iff_surjective _).2 (surjective_projVia_app f n)
  have : SSet.toTop.IsLeftAdjoint := sSetTopAdj.isLeftAdjoint
  have : Epi (SSet.toTop.map (Bisimplicial.diag.map (barMap (projVia f)))) := inferInstance
  exact (TopCat.epi_iff_surjective _).1 this

/-! ### The homotopy fibres of `BM → BG` -/

/-- **McDuff–Segal for strict simplicial monoids, fibre form.** Let `f : M ⟶ G` be a map of simplicial monoids and
`ℓ` a vertex of `M`. Assume that left translations of `G` by vertices are weak equivalences, that right translation
by `f ℓ` is an integral quasi-isomorphism of `G`, and that `H_*(f)` is the localization of `H_*(M)` at right
translation by `ℓ`. Then every homotopy fibre of `|BM| → |BG|` is integrally acyclic. -/
theorem tAcyclic_hofib_bMap (ℓ : M.obj (op ⦋0⦌))
    (hLG : ∀ c : G.obj (op ⦋0⦌), SSetW.IsWeakEquivalence (lTr (𝟙 G) c))
    (hq : QuasiIso (SSet.chainComplexMap (rTrVia f ℓ).g Zc))
    (ha : ∀ q (y : ((SSet.homologyFunctor Zc q).obj (G ⋙ forget MonCat))), ∃ k,
      ∃ x : ((SSet.homologyFunctor Zc q).obj (M ⋙ forget MonCat)),
      (⇑(SSet.homologyMap (rTrVia f ℓ).g Zc q))^[k] y = SSet.homologyMap (kVia f).g Zc q x)
    (hb : ∀ q (x x' : ((SSet.homologyFunctor Zc q).obj (M ⋙ forget MonCat))),
      SSet.homologyMap (kVia f).g Zc q x = SSet.homologyMap (kVia f).g Zc q x' →
      ∃ k, (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x = (⇑(SSet.homologyMap (rTr ℓ).g Zc q))^[k] x')
    (b : SSet.toTop.obj (Bisimplicial.diag.obj (barB (pointAct M)))) :
    TAcyclic (StableAdams.ArithmeticFractureSquare.SerreSingularTransport.fiberTop (HZ.Whitehead.endP (RestrictedEndRoofComparison.rz (bMap f))) (RestrictedEndRoofComparison.rz (bMap f) b)) :=
  tAcyclic_hofib_of_hc _ _ _ _ (bSquare_w f) (hc_bSquare hLG) (acyclic_bar_actVia f ℓ hq ha hb)
    (wcontr_bar_self G) (surjective_rz_projVia f) b

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.SBar
