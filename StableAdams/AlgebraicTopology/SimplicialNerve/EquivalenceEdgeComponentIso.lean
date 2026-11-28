module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Degreewise
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivalence edges of the coherent nerve are component isomorphisms

For a simplicial category `C` (`C : Type u`, `Category.{u} C`) and a `1`-simplex `G` of
`N_hc C = SimplicialNerve C`, `cl1 G ∈ π₀ C(G 0, G 1)` is the component of the vertex of its unique
arrow. For a `2`-simplex `σ`, the actual edge of `C(σ 0, σ 2)` which is the image under `σ` of the
inclusion `{0, 2} ⊆ {0, 1, 2}` of paths joins the long-face vertex to the composite of the two short
faces, so `cl1 (d₁ σ) = cl1 (d₂ σ) ≫ cl1 (d₀ σ)` (`cl1_face`). Consequently every triangle gives a
composite in `π₀ C`, and an equivalence edge `E f` of `N_hc C` (`C` locally Kan) has `f` a component
isomorphism (`isIso_mk0_of_isEquivEdge`); with `isEquivEdge_of_isIso_mk0` this identifies
component-isomorphism vertices with equivalence edges (`isIso_mk0_iff_isEquivEdge`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition

open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 SSet SimplicialThickening

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- The full path of `T[1]`. -/
def P01 : (t0 : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ t1 :=
  ⟨Set.univ, trivial, trivial, fun k _ => Fin.zero_le k.down,
    fun k _ => by have := k.down.isLt; change k.down.val ≤ 1; omega⟩

lemma p01_eq : (p01 : (sHom (t0 : SimplicialThickening (ULift.{u} (Fin 2))) t1 : SSet.{u}) _⦋0⦌) =
    ComposableArrows.mk₀ P01 := rfl

/-- **The component of a `1`-simplex of the coherent nerve.** -/
def cl1 (G : (SimplicialNerve C) _⦋1⦌) : toPi0 (G.obj t0) ⟶ toPi0 (G.obj t1) :=
  mk0 ((G.map t0 t1).app _ p01)

/-- The image path of a face map. -/
abbrev dmap (i : Fin 3) : ULift.{u} (Fin 2) →o ULift.{u} (Fin 3) := (SimplexCategory.δ i).toOrderHom.uliftMap

/-- The image path of a face map. -/
abbrev qf (i : Fin 3) :
    (functor (dmap.{u} i)).obj (t0 : SimplicialThickening (ULift.{u} (Fin 2))) ⟶ (functor (dmap.{u} i)).obj t1 :=
  (functorMap (dmap.{u} i) t0 t1).obj P01.{u}

/-- The image vertex of a face map. -/
abbrev vq (i : Fin 3) : (sHom ((functor (dmap.{u} i)).obj (t0 : SimplicialThickening (ULift.{u} (Fin 2))))
    ((functor (dmap.{u} i)).obj t1) : SSet.{u}) _⦋0⦌ := ComposableArrows.mk₀ (qf.{u} i)

lemma face_vertex (σ : (SimplicialNerve C) _⦋2⦌) (i : Fin 3) :
    (((SimplicialNerve C).δ i σ).map t0 t1).app _ p01 =
      (σ.map _ _).app _ (vq.{u} i) := by
  change (σ.map _ _).app _ ((nerveMap (functorMap _ t0 t1)).app _ p01) = _
  congr 1

/-- **Triangles compose in `π₀`**: for a `2`-simplex `σ` of `N_hc C`, the image of
`{0, 2} ⊆ {0, 1, 2}` is an actual edge of `C(σ 0, σ 2)` from the long-face vertex to the composite
of the two short-face vertices. -/
theorem face_joined (σ : (SimplicialNerve C) _⦋2⦌) :
    StandardLocalizationComparison.CohNerve.Joined (((SimplicialNerve C).δ 1 σ).map t0 t1 |>.app _ p01)
      (vcomp (((SimplicialNerve C).δ 2 σ).map t0 t1 |>.app _ p01)
        (((SimplicialNerve C).δ 0 σ).map t0 t1 |>.app _ p01)) := by
  rw [face_vertex, face_vertex, face_vertex]
  have hsub : (qf.{u} 1).I ⊆ (qf.{u} 2 ≫ qf.{u} 0).I := by
    rintro _ ⟨⟨k⟩, -, rfl⟩
    fin_cases k
    · exact Or.inl ⟨⟨0⟩, trivial, rfl⟩
    · exact Or.inr ⟨⟨1⟩, trivial, rfl⟩
  let φ : qf.{u} 1 ⟶ qf.{u} 2 ≫ qf.{u} 0 := ⟨⟨⟨hsub⟩⟩⟩
  have key : ∀ (i : Fin 2) (ψ : (sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟨⟨2⟩⟩ : SSet.{u}) _⦋1⦌),
      (sHom (σ.obj ⟨⟨0⟩⟩) (σ.obj ⟨⟨2⟩⟩) : SSet.{u}).δ i ((σ.map _ _).app _ ψ) =
        (σ.map _ _).app _ ((sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟨⟨2⟩⟩ : SSet.{u}).δ i ψ) :=
    fun i ψ => (NatTrans.naturality_apply (σ.map _ _) _ ψ).symm
  refine ⟨(σ.map _ _).app (op ⦋1⦌) (ComposableArrows.mk₁ φ), ?_, ?_⟩
  · refine (key 1 _).trans ?_
    congr 1
    exact ComposableArrows.ext₀ rfl
  · refine (key 0 _).trans ?_
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (σ.map_comp
      (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟨⟨1⟩⟩ ⟨⟨2⟩⟩) (op ⦋0⦌))
      (show ((sHom (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟨⟨1⟩⟩ : SSet.{u}) ⊗
        (sHom (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟨⟨2⟩⟩ : SSet.{u})).obj (op ⦋0⦌) from
        (ComposableArrows.mk₀ (qf.{u} 2), ComposableArrows.mk₀ (qf.{u} 0)))
    refine Eq.trans ?_ h
    change (σ.map _ _).app _ _ = (σ.map _ _).app _ _
    congr 1
    exact ComposableArrows.ext₀ rfl

/-- **`cl1` is compatible with triangles**: `cl1 (d₁ σ) = cl1 (d₂ σ) ≫ cl1 (d₀ σ)`. -/
theorem cl1_face (σ : (SimplicialNerve C) _⦋2⦌) :
    cl1 ((SimplicialNerve C).δ 1 σ) = cl1 ((SimplicialNerve C).δ 2 σ) ≫ cl1 ((SimplicialNerve C).δ 0 σ) := by
  obtain ⟨e, h1, h0⟩ := face_joined σ
  exact SSet.π₀.sound ⟨e, h1, h0⟩

/-! ### Transport lemmas in `π₀ C` -/

lemma comp_heq {a b c a' b' c' : StandardLocalizationComparison.Pi0.Pi0 C} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : a' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (e : h = f ≫ g) : h' = f' ≫ g' := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  exact e

lemma heq_eqToHom {a b a' b' : StandardLocalizationComparison.Pi0.Pi0 C} (f : a ⟶ b) (ha : a' = a) (hb : b = b') :
    HEq f (eqToHom ha ≫ f ≫ eqToHom hb) := by
  subst ha hb
  simp

/-- `cl1` of the coherent edge of an arrow is the component of its vertex. -/
lemma cl1_E {x y : C} (φ : x ⟶ y) : cl1 (E φ).edge = mk0 (homEquiv' x y φ) :=
  congrArg SSet.π₀.mk (nTC_vertex φ)

lemma cl1_id_heq (x : C) : HEq (cl1 (SSet.Edge.id (vt x)).edge) (𝟙 (toPi0 x)) := by
  have h := congr_arg_heq (fun e : (SimplicialNerve C).Edge (vt x) (vt x) => cl1 e.edge) (E_id x)
  refine h.symm.trans (heq_of_eq ?_)
  rw [cl1_E, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock.homEquiv'_id]
  rfl

/-- **Triangles give composites in `π₀ C`** (edge form). -/
lemma tri_pi0 {x y z : C} {e₁ : (SimplicialNerve C).Edge (vt x) (vt y)}
    {e₂ : (SimplicialNerve C).Edge (vt y) (vt z)} {e₃ : (SimplicialNerve C).Edge (vt x) (vt z)}
    (T : SSet.Edge.CompStruct e₁ e₂ e₃) {f : toPi0 x ⟶ toPi0 y} {g : toPi0 y ⟶ toPi0 z}
    {h : toPi0 x ⟶ toPi0 z} (hf : HEq (cl1 e₁.edge) f) (hg : HEq (cl1 e₂.edge) g)
    (hh : HEq (cl1 e₃.edge) h) : h = f ≫ g := by
  have h2 := T.d₂
  have h0 := T.d₀
  have h1 := T.d₁
  have ox : T.simplex.obj ⟨⟨0⟩⟩ = x := (congrArg (fun G : (SimplicialNerve C) _⦋1⦌ => G.obj t0) h2).trans
    (congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => z.obj ⟨⟨0⟩⟩) e₁.src_eq)
  have oy : T.simplex.obj ⟨⟨1⟩⟩ = y := (congrArg (fun G : (SimplicialNerve C) _⦋1⦌ => G.obj t1) h2).trans
    (congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => z.obj ⟨⟨0⟩⟩) e₁.tgt_eq)
  have oz : T.simplex.obj ⟨⟨2⟩⟩ = z := (congrArg (fun G : (SimplicialNerve C) _⦋1⦌ => G.obj t1) h0).trans
    (congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => z.obj ⟨⟨0⟩⟩) e₂.tgt_eq)
  refine comp_heq (congrArg toPi0 ox) (congrArg toPi0 oy) (congrArg toPi0 oz) ?_ ?_ ?_
    (cl1_face T.simplex)
  · exact (congr_arg_heq cl1 h2).trans hf
  · exact (congr_arg_heq cl1 h0).trans hg
  · exact (congr_arg_heq cl1 h1).trans hh

section Kan

variable [∀ a b : C, KanComplex (sHom a b : SSet.{u})]

/-- **Equivalence edges are component isomorphisms**: if the coherent edge of `φ : x → y` is an
equivalence edge of `N_hc C`, its vertex is invertible in `π₀ C`. -/
theorem isIso_mk0_of_isEquivEdge {x y : C} (φ : x ⟶ y) (h : QCat.IsEquivEdge (E φ)) :
    IsIso (mk0 (homEquiv' x y φ)) := by
  obtain ⟨g', ⟨T₁⟩, ⟨T₂⟩⟩ := (QCat.isEquivEdge_iff _).1 h
  have hy : toPi0 y = toPi0 (g'.edge.obj t0) :=
    congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => toPi0 (z.obj ⟨⟨0⟩⟩)) g'.src_eq.symm
  have hx : toPi0 (g'.edge.obj t1) = toPi0 x :=
    congrArg (fun z : (SimplicialNerve C) _⦋0⦌ => toPi0 (z.obj ⟨⟨0⟩⟩)) g'.tgt_eq
  let ψ : toPi0 y ⟶ toPi0 x := eqToHom hy ≫ cl1 g'.edge ≫ eqToHom hx
  have hψ : HEq (cl1 g'.edge) ψ := heq_eqToHom _ hy hx
  have e₁ := tri_pi0 T₁ (heq_of_eq (cl1_E φ)) hψ (cl1_id_heq x)
  have e₂ := tri_pi0 T₂ hψ (heq_of_eq (cl1_E φ)) (cl1_id_heq y)
  exact ⟨ψ, e₁.symm, e₂.symm⟩

/-- **Component isomorphisms are exactly the equivalence edges of the coherent nerve.** -/
theorem isIso_mk0_iff_isEquivEdge {x y : C} (v : (sHom x y : SSet.{u}) _⦋0⦌) :
    IsIso (mk0 v) ↔ QCat.IsEquivEdge (E ((homEquiv' x y).symm v)) := by
  refine ⟨isEquivEdge_of_isIso_mk0 v, fun h => ?_⟩
  have := isIso_mk0_of_isEquivEdge _ h
  rwa [Equiv.apply_symm_apply] at this

end Kan

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition
