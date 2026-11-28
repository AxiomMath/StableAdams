module

public import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.EdgeFunctorLift
public import StableAdams.AlgebraicTopology.SimplicialNerve.TriangleComponentComposite
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edge classes of a coherent nerve in `π₀`

For an `SSet`-enriched category `O` (objects in `Type u`, homs in `SSet.{v}`, no relation between
`u` and `v`) and `N_hc O = hcNerve.{v, u} O`:

* `ob x`: the object of a vertex; `edgeCls e : ob x ⟶ ob y` in `π₀ O = StandardLocalizationComparison.Pi0.Pi0 O`: the
  component of the arrow vertex of an edge `e : x → y` (transported along the face equations);
* `edgeData O`: these are edge-functor data (`edgeCls (1_x) = 1`, `Face.av_degen`; every triangle
  `T(f, g, h)` gives `edgeCls f ≫ edgeCls g = edgeCls h`, `Face.face_joined`), hence for a locally
  Kan `O` an ordinary functor `Φ : h₂ N_hc O ⥤ π₀ O` (`phi`) with `Φ [e] = edgeCls e`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-- The object of a vertex of `N_hc O`. -/
abbrev ob (x : (hcNerve.{v, u} O) _⦋0⦌) : O := (x : EnrichedFunctor SSet.{v} (Binerve.T.{v} 0) O).obj ⟨⟨0⟩⟩

/-- The component class of the arrow vertex of a `1`-simplex. -/
abbrev cl1 (G : (hcNerve.{v, u} O) _⦋1⦌) :
    toPi0 ((G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s0) ⟶
      toPi0 ((G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s1) :=
  mk0 (av G)

lemma ob_src (G : (hcNerve.{v, u} O) _⦋1⦌) :
    ob ((hcNerve.{v, u} O).δ 1 G) = (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s0 := rfl

lemma ob_tgt (G : (hcNerve.{v, u} O) _⦋1⦌) :
    ob ((hcNerve.{v, u} O).δ 0 G) = (G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O).obj s1 := rfl

/-- **The component class of an edge**, between the objects of its end vertices. -/
def edgeCls {x y : (hcNerve.{v, u} O) _⦋0⦌} (e : (hcNerve.{v, u} O).Edge x y) :
    toPi0 (ob x) ⟶ toPi0 (ob y) :=
  eqToHom (congrArg (fun z => toPi0 (ob z)) e.src_eq.symm) ≫ cl1 e.edge ≫
    eqToHom (congrArg (fun z => toPi0 (ob z)) e.tgt_eq)

/-- On an edge built from a `1`-simplex the class is `cl1`. -/
lemma edgeCls_mk' (G : (hcNerve.{v, u} O) _⦋1⦌) : edgeCls (SSet.Edge.mk' G) = cl1 G := by
  unfold edgeCls
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

lemma edgeCls_heq {x y : (hcNerve.{v, u} O) _⦋0⦌} (e : (hcNerve.{v, u} O).Edge x y) :
    HEq (edgeCls e) (cl1 e.edge) := by
  rcases e with ⟨G, hs, ht⟩
  subst hs ht
  exact heq_of_eq (edgeCls_mk' G)

lemma comp_heq' {a b c a' b' c' : Pi0 O} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    {f' : a' ⟶ b'} {g' : b' ⟶ c'} {h' : a' ⟶ c'} (ha : a = a') (hb : b = b') (hc : c = c')
    (hf : HEq f f') (hg : HEq g g') (hh : HEq h h') (e : f ≫ g = h) : f' ≫ g' = h' := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hh
  exact e

/-- **Triangles compose component classes**: `cl1 (d₂ σ) ≫ cl1 (d₀ σ) = cl1 (d₁ σ)`. -/
theorem cl1_face (σ : (hcNerve.{v, u} O) _⦋2⦌) :
    cl1 ((hcNerve.{v, u} O).δ 2 σ) ≫ cl1 ((hcNerve.{v, u} O).δ 0 σ) = cl1 ((hcNerve.{v, u} O).δ 1 σ) := by
  obtain ⟨e, h1, h0⟩ := face_joined σ
  exact (SSet.π₀.sound ⟨e, h1, h0⟩).symm

/-- **The edge classes are edge-functor data.** -/
def edgeData (O : Type u) [EnrichedCategory SSet.{v} O] : EdgeFunctorData (hcNerve.{v, u} O) (Pi0 O) where
  obj x := toPi0 (ob x)
  map e := edgeCls e
  map_id x := by
    refine eq_of_heq ((edgeCls_heq _).trans ?_)
    have hσ : (SSet.Edge.id x).edge = (hcNerve.{v, u} O).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x := by
      rw [SSet.Edge.id_edge]
      exact congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (hcNerve.{v, u} O).map φ.op x)
        (by ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _)
    refine (congr_arg_heq cl1 hσ).trans ?_
    change HEq (mk0 (av ((hcNerve.{v, u} O).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x))) _
    rw [av_degen]
    rfl
  map_comp {x y z f g h} T := by
    have h2 := T.d₂
    have h0 := T.d₀
    have h1 := T.d₁
    have ox : toPi0 (ob ((hcNerve.{v, u} O).δ 1 ((hcNerve.{v, u} O).δ 2 T.simplex))) = toPi0 (ob x) := by
      rw [h2]; exact congrArg (fun z => toPi0 (ob z)) f.src_eq
    have oy : toPi0 (ob ((hcNerve.{v, u} O).δ 0 ((hcNerve.{v, u} O).δ 2 T.simplex))) = toPi0 (ob y) := by
      rw [h2]; exact congrArg (fun z => toPi0 (ob z)) f.tgt_eq
    have oz : toPi0 (ob ((hcNerve.{v, u} O).δ 0 ((hcNerve.{v, u} O).δ 0 T.simplex))) = toPi0 (ob z) := by
      rw [h0]; exact congrArg (fun z => toPi0 (ob z)) g.tgt_eq
    refine comp_heq' ox oy oz ?_ ?_ ?_ (cl1_face T.simplex)
    · exact (congr_arg_heq cl1 h2).trans (edgeCls_heq f).symm
    · exact (congr_arg_heq cl1 h0).trans (edgeCls_heq g).symm
    · exact (congr_arg_heq cl1 h1).trans (edgeCls_heq h).symm

section Kan

variable [(hcNerve.{v, u} O).Quasicategory]

/-- **The component functor** `Φ : h₂ N_hc O ⥤ π₀ O`. -/
def phi (O : Type u) [EnrichedCategory SSet.{v} O] [(hcNerve.{v, u} O).Quasicategory] :
    QCat.h2 (hcNerve.{v, u} O) ⥤ Pi0 O :=
  (edgeData O).lift

lemma phi_map_cls {x y : (hcNerve.{v, u} O) _⦋0⦌} (e : (hcNerve.{v, u} O).Edge x y) :
    (phi O).map (QCat.cls e) = edgeCls e := rfl

end Kan

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass
