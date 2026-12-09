module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.OverBaseHomEquiv
public import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.Reversal
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import StableAdams.AlgebraicTopology.Quasicategory.LeftFibration.FiberwiseWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fiberwise weak left fibrations give mapping homotopy equivalences

Let `p : E → N B`, `q : F → N B` be left fibrations and `f : E → F` a map over `N B` which is a
Kan–Quillen weak equivalence on every strict vertex fiber. Then for every `c : C → N B` the actual
postcomposition map `Map_{NB}(C, E) → Map_{NB}(C, F)` is a weak equivalence between Kan complexes
(`FibWeak.weak_post`). Taking `C = F`, surjectivity on components gives `g : F → E` over `N B` and an
edge from `f g` to `1_F` in `Map_{NB}(F, F)`; precomposing that edge with `f` and using injectivity on
components for `C = E` gives an edge from `g f` to `1_E` in `Map_{NB}(E, E)`. Edges of the Kan mapping
complexes are the simplicial homotopies `X × Δ[1] → X` over `N B`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet MapOver StableAdams.GammaSpaceHomotopyTheory FibWeak

/-- **Fiberwise weak left fibrations give actual mapping homotopy equivalences.**
Let `p : E → N B` and `q : F → N B` be left fibrations and `f : E → F` a map over `N B` whose
fiber map `E_b → F_b` (`FibWeak.fibMap`, the restriction of `f` to strict vertex fibers) is a weak
equivalence for every vertex `b` of `N B`. Then for every `c : C → N B` the mapping complexes
`Map_{NB}(C, E)` and `Map_{NB}(C, F)` (`MapOver.MapS`) are Kan complexes and postcomposition with `f`
(`FibWeak.post`) is a weak equivalence between them; and `f` has a simplicial homotopy inverse over
`N B`: a map `g : F → E` over `N B` and homotopies `H₁ : E × Δ[1] → E`, `H₂ : F × Δ[1] → F` over
`N B` (`H ≫ base = pr₁ ≫ base`) from `f ≫ g` (that is `g ∘ f`) to `𝟙 E` and from `g ≫ f` to `𝟙 F`
(`ι₀`, `ι₁` the inclusions at the vertices `0`, `1` of `Δ[1]`). -/
theorem fiberwise_weak_left_fibrations_mapping_equivalence {B : Type u} [SmallCategory B]
    {E F : SSet.{u}} (p : E ⟶ nerve B) (q : F ⟶ nerve B) (hp : leftFibrations p)
    (hq : leftFibrations q) (f : E ⟶ F) (hf : f ≫ q = p)
    (hw : ∀ b : (nerve B) _⦋0⦌, SSetW.IsWeakEquivalence (fibMap p q f hf b)) :
    (∀ (C : SSet.{u}) (c : C ⟶ nerve B), KanComplex (MapS p C c) ∧ KanComplex (MapS q C c) ∧
      SSetW.IsWeakEquivalence (post p q f hf C c)) ∧
    ∃ (g : F ⟶ E), g ≫ p = q ∧ ∃ (H₁ : E ⊗ Δ[1] ⟶ E) (H₂ : F ⊗ Δ[1] ⟶ F),
      H₁ ≫ p = fst _ _ ≫ p ∧ H₂ ≫ q = fst _ _ ≫ q ∧
      SSet.ι₀ ≫ H₁ = f ≫ g ∧ SSet.ι₁ ≫ H₁ = 𝟙 E ∧
      SSet.ι₀ ≫ H₂ = g ≫ f ∧ SSet.ι₁ ≫ H₂ = 𝟙 F := by
  refine ⟨fun C c => ⟨lf_kan hp C c, lf_kan hq C c, weak_post hp hq hf hw C c⟩, ?_⟩
  -- `C = F`: a vertex over the component of `1_F`.
  have hF := (weak_post hp hq hf hw F q).bijective_mapπ₀
  let idF : (MapS q F q) _⦋0⦌ := ofMap (𝟙 F) (Category.id_comp q)
  obtain ⟨a, ha⟩ := hF.2 (π₀.mk idF)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective a
  rw [mapπ₀_mk] at ha
  have : KanComplex (MapS q F q) := lf_kan hq F q
  obtain ⟨e⟩ := SimpComp.edge_of_π₀_eq ha
  have hg : toMap x ≫ p = q := toMap_over x
  have h₂₀ : SSet.ι₀ ≫ toHtpy e.edge = toMap x ≫ f := by
    rw [ι₀_toHtpy, e.src_eq, toMap_post]
  have h₂₁ : SSet.ι₁ ≫ toHtpy e.edge = 𝟙 F := by
    rw [ι₁_toHtpy, e.tgt_eq, toMap_ofMap]
  refine ⟨toMap x, hg, ?_⟩
  -- `C = E`: the edge `f ≫ H₂` joins the images of `f g` and `1_E`.
  have hfg : (f ≫ toMap x) ≫ p = p := by rw [Category.assoc, hg, hf]
  let v₁ : (MapS p E p) _⦋0⦌ := ofMap (f ≫ toMap x) hfg
  let v₂ : (MapS p E p) _⦋0⦌ := ofMap (𝟙 E) (Category.id_comp p)
  have hK : (f ▷ Δ[1] ≫ toHtpy e.edge) ≫ q = fst _ _ ≫ p := by
    rw [Category.assoc, toHtpy_over, whiskerRight_fst_assoc, hf]
  let k := ofHtpy (f ▷ Δ[1] ≫ toHtpy e.edge) hK
  have ek : (MapS q E p).Edge ((post p q f hf E p).app _ v₁) ((post p q f hf E p).app _ v₂) := by
    refine SSet.Edge.mk k (eq_of_toMap ?_) (eq_of_toMap ?_)
    · rw [← ι₀_toHtpy, toHtpy_ofHtpy, toMap_post, toMap_ofMap, ι₀_comp_assoc, h₂₀, Category.assoc]
    · rw [← ι₁_toHtpy, toHtpy_ofHtpy, toMap_post, toMap_ofMap, ι₁_comp_assoc, h₂₁, Category.comp_id,
        Category.id_comp]
  have hE := (weak_post hp hq hf hw E p).bijective_mapπ₀
  have h12 : π₀.mk v₁ = π₀.mk v₂ := hE.1 (by rw [mapπ₀_mk, mapπ₀_mk]; exact π₀.sound ek)
  have : KanComplex (MapS p E p) := lf_kan hp E p
  obtain ⟨e'⟩ := SimpComp.edge_of_π₀_eq h12
  refine ⟨toHtpy e'.edge, toHtpy e.edge, toHtpy_over _, toHtpy_over _, ?_, ?_, h₂₀, h₂₁⟩
  · rw [ι₀_toHtpy, e'.src_eq, toMap_ofMap]
  · rw [ι₁_toHtpy, e'.tgt_eq, toMap_ofMap]

end StableAdams.SectionedFibrationClassification
