module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HomotopyCategoryFactorization
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.HomotopyCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HomotopyCategoryTransport
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.LeftFibrationPrism
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# CoCartesian composites over base triangles and fibre isomorphisms

For an inner fibration `p : E ⟶ nerve C` from a quasicategory:

* **`exists_tri_coCart`**: two composable `p`-coCartesian edges over the spine of a base triangle `B`
  have a `p`-coCartesian composite over `δ₁ B` (`CompFilt.isCoCartesian_comp`);
* **`isCoCartesian_of_cls_iso`**: an edge whose class in `h₂E` is invertible is `p`-coCartesian;
* **`fib_hom_ext`**, **`fibIso_of_vertical`**, **`same_base_iso`**: the fibre inclusion is faithful
  on `h₂`; vertical edges with mutually inverse classes, and two coCartesian edges from one vertex
  over one base edge, each give an isomorphism in `h₂` of the fibre.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.PrefixSlice

variable {E : SSet.{u}} [E.Quasicategory] {C : Type u} [SmallCategory C] (p : E ⟶ nerve C)
  [InnerFibration p]

lemma ye_symm_face {X : SSet.{u}} {n : ℕ} (k : Fin (n + 2)) (τ : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    SSet.yonedaEquiv.symm (X.δ k (SSet.yonedaEquiv τ)) = stdSimplex.δ k ≫ τ := by
  rw [Core.face_of_map, Equiv.symm_apply_apply]

/-- **CoCartesian composites over a base triangle.** -/
theorem exists_tri_coCart {x y z : E _⦋0⦌} (a : E.Edge x y) (b : E.Edge y z) (B : (nerve C) _⦋2⦌)
    (h2 : (nerve C).δ 2 B = p.app _ a.edge) (h0 : (nerve C).δ 0 B = p.app _ b.edge)
    (ha : IsCoCartesian p (SSet.yonedaEquiv.symm a.edge)) (hb : IsCoCartesian p (SSet.yonedaEquiv.symm b.edge)) :
    ∃ d : E.Edge x z, p.app _ d.edge = (nerve C).δ 1 B ∧ cls a ≫ cls b = cls d ∧
      IsCoCartesian p (SSet.yonedaEquiv.symm d.edge) := by
  have := (mem_innerFibrations p) _ ⟨(1 : Fin 3), by decide, by decide⟩
  obtain ⟨τ, t2, t0, tp⟩ := lift₂₁ p (SSet.yonedaEquiv.symm a.edge) (SSet.yonedaEquiv.symm b.edge)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_δ]
      exact a.tgt_eq.trans b.src_eq.symm) (SSet.yonedaEquiv.symm B)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]; exact h2)
    (by
      apply SSet.yonedaEquiv.injective
      rw [ye_δ, ye_symm_comp_app]; exact h0)
  have e2 : E.δ 2 (SSet.yonedaEquiv τ) = a.edge := by
    rw [Core.face_of_map, t2]; exact Equiv.apply_symm_apply _ _
  have e0 : E.δ 0 (SSet.yonedaEquiv τ) = b.edge := by
    rw [Core.face_of_map, t0]; exact Equiv.apply_symm_apply _ _
  have s1 : E.δ 1 (E.δ 1 (SSet.yonedaEquiv τ)) = x := by
    have hc : E.δ 1 (E.δ 1 (SSet.yonedaEquiv τ)) = E.δ 1 (E.δ 2 (SSet.yonedaEquiv τ)) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e2]; exact a.src_eq
  have s0 : E.δ 0 (E.δ 1 (SSet.yonedaEquiv τ)) = z := by
    have hc : E.δ 0 (E.δ 1 (SSet.yonedaEquiv τ)) = E.δ 0 (E.δ 0 (SSet.yonedaEquiv τ)) :=
      map_map_congr _ _ _ _ _ (by ext j : 3; fin_cases j; rfl)
    rw [hc, e0]; exact b.tgt_eq
  let d : E.Edge x z := SSet.Edge.mk (E.δ 1 (SSet.yonedaEquiv τ)) s1 s0
  refine ⟨d, ?_, (tri_iff a b d).1 ⟨SSet.Edge.CompStruct.mk _ e2 e0 rfl⟩, ?_⟩
  · change p.app _ (E.δ 1 (SSet.yonedaEquiv τ)) = _
    rw [← map_δ, ← ye_comp_app, tp, Equiv.apply_symm_apply]
  · change IsCoCartesian p (SSet.yonedaEquiv.symm (E.δ 1 (SSet.yonedaEquiv τ)))
    rw [ye_symm_face]
    exact CompFilt.isCoCartesian_comp p τ (by rw [t2]; exact ha) (by rw [t0]; exact hb)

/-- **An edge with invertible class is coCartesian.** -/
theorem isCoCartesian_of_cls_iso {x y : E _⦋0⦌} (ε : E.Edge x y) (g : E.Edge y x)
    (h1 : cls ε ≫ cls g = 𝟙 _) (h2 : cls g ≫ cls ε = 𝟙 _) :
    IsCoCartesian p (SSet.yonedaEquiv.symm ε.edge) := by
  obtain ⟨α⟩ := (tri_iff ε g (SSet.Edge.id x)).2 (by rw [h1, cls_id])
  obtain ⟨β⟩ := (tri_iff g ε (SSet.Edge.id y)).2 (by rw [h2, cls_id])
  refine CompFilt.isCoCartesian_of_inverse' p _ (SSet.yonedaEquiv.symm g.edge) (SSet.yonedaEquiv.symm α.simplex)
    (SSet.yonedaEquiv.symm β.simplex) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← ye_symm_face, Equiv.apply_symm_apply, α.d₂]
  · rw [← ye_symm_face, Equiv.apply_symm_apply, α.d₀]
  · apply SSet.yonedaEquiv.injective
    rw [ye_δσ0, Equiv.apply_symm_apply, ← Core.face_of_map, Equiv.apply_symm_apply, α.d₁,
      SSet.Edge.id_edge, ε.src_eq]
  · rw [← ye_symm_face, Equiv.apply_symm_apply, β.d₂]
  · rw [← ye_symm_face, Equiv.apply_symm_apply, β.d₀]
  · apply SSet.yonedaEquiv.injective
    rw [ye_δσ0, Equiv.apply_symm_apply, ← Core.face_of_map, Equiv.apply_symm_apply, β.d₁,
      SSet.Edge.id_edge, ε.tgt_eq]

/-! ### Fibre isomorphisms from vertical data -/

section Fibre

variable (s : (nerve C) _⦋0⦌) [(CoCart.fib p s : SSet.{u}).Quasicategory]

omit [E.Quasicategory] [InnerFibration p] [(CoCart.fib p s : SSet.{u}).Quasicategory] in
lemma vert_mem {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌} (ψ : E.Edge x.1 y.1)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 s) : ψ.edge ∈ (CoCart.fib p s).obj (op ⦋1⦌) := by
  change p.app _ ψ.edge = (nerve C).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s
  rw [hψ, c10σ]; rfl

omit [E.Quasicategory] [InnerFibration p] [(CoCart.fib p s : SSet.{u}).Quasicategory] in
/-- A vertical edge between fibre vertices, as a fibre edge. -/
def fibEdge {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌} (ψ : E.Edge x.1 y.1)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 s) : (CoCart.fib p s : SSet.{u}).Edge x y :=
  SSet.Edge.mk ⟨ψ.edge, vert_mem p s ψ hψ⟩ (Subtype.ext ψ.src_eq) (Subtype.ext ψ.tgt_eq)

omit [InnerFibration p] in
lemma fibEdge_cls {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌} (ψ : E.Edge x.1 y.1)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 s) : (hMap (fibι p s)).map (cls (fibEdge p s ψ hψ)) = cls ψ := rfl

/-- **The fibre inclusion is faithful on `h₂`.** -/
theorem fib_hom_ext {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌}
    (φ φ' : (Truncated.HomotopyCategory₂.mk x : h2 (CoCart.fib p s : SSet.{u})) ⟶ Truncated.HomotopyCategory₂.mk y)
    (h : (hMap (fibι p s)).map φ = (hMap (fibι p s)).map φ') : φ = φ' := by
  obtain ⟨f, rfl⟩ := cls_surjective φ
  obtain ⟨g, rfl⟩ := cls_surjective φ'
  obtain ⟨t⟩ := (cls_eq_iff (f.map (fibι p s)) (g.map (fibι p s))).1 h
  have hmem : t.simplex ∈ (CoCart.fib p s).obj (op ⦋2⦌) := by
    apply tri_mem_fib p s
    · rw [map_δ, t.d₂]
      exact fib_edge p s x y f
    · rw [map_δ, t.d₀]
      change p.app _ (E.σ 0 y.1) = (nerve C).σ 0 s
      exact (NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op y.1).trans
        (congrArg _ (fib_vertex p s y))
  let tF : (CoCart.fib p s : SSet.{u}) _⦋2⦌ := ⟨t.simplex, hmem⟩
  have := (tri_iff f (SSet.Edge.id y) g).1 ⟨SSet.Edge.CompStruct.mk tF
    (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)⟩
  rwa [cls_id, Category.comp_id] at this

/-- **Vertical edges with mutually inverse classes give a fibre isomorphism.** -/
theorem fibIso_of_vertical {x y : (CoCart.fib p s : SSet.{u}) _⦋0⦌} (ψ : E.Edge x.1 y.1) (ψ' : E.Edge y.1 x.1)
    (hψ : p.app _ ψ.edge = (nerve C).σ 0 s) (hψ' : p.app _ ψ'.edge = (nerve C).σ 0 s)
    (k1 : cls ψ ≫ cls ψ' = 𝟙 _) (k2 : cls ψ' ≫ cls ψ = 𝟙 _) :
    Nonempty ((Truncated.HomotopyCategory₂.mk x : h2 (CoCart.fib p s : SSet.{u})) ≅ Truncated.HomotopyCategory₂.mk y) :=
  ⟨⟨cls (fibEdge p s ψ hψ), cls (fibEdge p s ψ' hψ'),
    fib_hom_ext p s _ _ (by rw [Functor.map_comp, fibEdge_cls, fibEdge_cls]; exact k1.trans ((hMap (fibι p s)).map_id _).symm),
    fib_hom_ext p s _ _ (by rw [Functor.map_comp, fibEdge_cls, fibEdge_cls]; exact k2.trans ((hMap (fibι p s)).map_id _).symm)⟩⟩

/-- **Two coCartesian edges from one vertex over one base edge have isomorphic targets.** -/
theorem same_base_iso {z : E _⦋0⦌} {y y' : (CoCart.fib p s : SSet.{u}) _⦋0⦌} (e : E.Edge z y.1) (e' : E.Edge z y'.1)
    (he : IsCoCartesian p (SSet.yonedaEquiv.symm e.edge)) (he' : IsCoCartesian p (SSet.yonedaEquiv.symm e'.edge))
    (hb : p.app _ e.edge = p.app _ e'.edge) :
    Nonempty ((Truncated.HomotopyCategory₂.mk y : h2 (CoCart.fib p s : SSet.{u})) ≅ Truncated.HomotopyCategory₂.mk y') := by
  obtain ⟨ψ, hψ, hc⟩ := cc_exists p e he e' hb.symm
  obtain ⟨ψ', hψ', hc'⟩ := cc_exists p e' he' e hb
  rw [fib_vertex p s y] at hψ
  rw [fib_vertex p s y'] at hψ'
  have hy : p.app _ y.1 = s := fib_vertex p s y
  have hy' : p.app _ y'.1 = s := fib_vertex p s y'
  obtain ⟨d, hd, hdc⟩ := exists_tri_base p ψ ψ' ((nerve C).σ 0 ((nerve C).σ 0 s))
    (by rw [face_σ0σ0, hψ]) (by rw [face_σ0σ0, hψ'])
  obtain ⟨d', hd', hdc'⟩ := exists_tri_base p ψ' ψ ((nerve C).σ 0 ((nerve C).σ 0 s))
    (by rw [face_σ0σ0, hψ']) (by rw [face_σ0σ0, hψ])
  rw [face_σ0σ0] at hd hd'
  have hid : ∀ v : E _⦋0⦌, p.app _ v = s → p.app _ (SSet.Edge.id v).edge = (nerve C).σ 0 s := fun v hv => by
    rw [SSet.Edge.id_edge]
    exact (NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op v).trans (congrArg _ hv)
  have k1 : cls ψ ≫ cls ψ' = 𝟙 _ := by
    rw [hdc, ← cls_id]
    apply cc_unique p e he d (SSet.Edge.id y.1) (by rw [hd, hy]) (by rw [hid _ hy, hy])
    rw [← hdc, ← Category.assoc, hc, hc', cls_id, Category.comp_id]
  have k2 : cls ψ' ≫ cls ψ = 𝟙 _ := by
    rw [hdc', ← cls_id]
    apply cc_unique p e' he' d' (SSet.Edge.id y'.1) (by rw [hd', hy']) (by rw [hid _ hy', hy'])
    rw [← hdc', ← Category.assoc, hc', hc, cls_id, Category.comp_id]
  exact fibIso_of_vertical p s ψ ψ' hψ hψ' k1 k2

end Fibre

end StableAdams.PicardFundamentalGroup
