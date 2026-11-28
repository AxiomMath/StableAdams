module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Components
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.PointConcentratedLifting
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftKanComplex
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.LoopClass
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Change of vertex for loop mapping objects of a quasicategory

For a quasicategory `V` and an equivalence edge `e : z → w`, the higher homotopy groups of
`M^L_V(z, z)` and `M^L_V(w, w)` at the identity loops are isomorphic, as groups:

`π_{n+1}(M^L_V(z,z)) ≅ π_{n+1}(M^L_{V^≃}(z,z)) ≅ π_{n+2}(V^≃, z) ≅ π_{n+2}(|V^≃|, z) ≅ π_{n+2}(|V^≃|, w) ≅ …`

through the core `V^≃` (`lmap_coreι_lift`, the same point-concentrated lifting as link 1), the
loop–shift `lmapHigherPiMulEquiv`, Milnor's unit, and the change of base point along a path
joining the realized vertices (the edge `e` lies in the core). The path is chosen (`somePath`);
the isomorphism depends on its homotopy class only through the usual conjugation action.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.LMapVertex

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx
  StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.PicardFundamentalGroup StableAdams.PLocalStableAdamsConjecture.PiLift

variable {V : SSet.{u}} [V.Quasicategory]

instance coreKanV : KanComplex (core V : SSet.{u}) := Core.core_kanComplex

attribute [local instance] Core.LMap_kanComplex

/-- The degenerate edge at a vertex. -/
abbrev degE (v : V _⦋0⦌) : V _⦋1⦌ := V.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v

lemma map_const_one {m : ℕ} (σ : V _⦋m⦌) (v : V _⦋0⦌)
    (h : V.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op σ = v) (α : ⦋1⦌ ⟶ ⦋m⦌)
    (hα : α = SimplexCategory.const ⦋1⦌ ⦋m⦌ 0) :
    V.map α.op σ = V.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v := by
  subst hα
  rw [← h, ← Functor.map_comp_apply, ← op_comp]
  rfl

/-- Every edge of a loop simplex whose vertices are identity loops is degenerate. -/
lemma edge_degenerate {v : V _⦋0⦌} {m : ℕ} (s : (Core.LMap v v) _⦋m⦌)
    (hv : ∀ k : Fin (m + 1), V.map (ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op s.1 = degE v)
    (α : ⦋1⦌ ⟶ ⦋m + 1⦌) : V.map α.op s.1 = degE v := by
  by_cases h0 : α.toOrderHom 0 = 0
  · by_cases h1 : α.toOrderHom 1 = 0
    · apply map_const_one s.1 _ s.2.1
      ext t : 3
      fin_cases t
      · exact h0
      · exact h1
    · obtain ⟨k, hk⟩ := Fin.exists_succ_eq.2 h1
      have : α = ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k) := by
        ext t : 3
        fin_cases t
        · exact h0
        · exact hk.symm
      rw [this]
      exact hv k
  · have hne : ∀ t, α.toOrderHom t ≠ 0 := by
      intro t ht
      apply h0
      have := α.toOrderHom.monotone (Fin.zero_le t)
      rw [ht] at this
      exact Fin.le_zero_iff.1 this
    obtain ⟨θ, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' α 0 hne
    rw [op_comp, Functor.map_comp_apply]
    change V.map θ.op (V.map (SimplexCategory.δ (0 : Fin (m + 2))).op s.1) = _
    rw [s.2.2, ← Functor.map_comp_apply, ← op_comp]
    rfl

/-- The comparison along the core inclusion. -/
abbrev cmp (x : (core V : SSet.{u}) _⦋0⦌) :
    Core.LMap x x ⟶ Core.LMap ((core V).ι.app _ x) ((core V).ι.app _ x) :=
  NLMap.lmapMap (core V).ι x x

instance cmp_mono (x : (core V : SSet.{u}) _⦋0⦌) : Mono (cmp x) := by
  have : ∀ U, Mono ((cmp x).app U) := fun U => by
    rw [mono_iff_injective]
    intro σ τ h
    exact Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))
  exact NatTrans.mono_of_mono_app _

theorem lmap_coreι_lift (x : (core V : SSet.{u}) _⦋0⦌) (m : ℕ)
    (g : (Δ[m] : SSet.{u}) ⟶ Core.LMap ((core V).ι.app _ x) ((core V).ι.app _ x))
    (hg : AllAt g ((cmp x).app _ (ofPt x RelativeMorphism.const))) : ∃ g', g' ≫ cmp x = g := by
  let s := SSet.yonedaEquiv g
  have ha : ((cmp x).app _ (ofPt x RelativeMorphism.const)).1 = degE x.1 := by
    change (core V).ι.app _ (SSet.yonedaEquiv (SSet.const x)) = _
    rw [Core.yoneda_const, NatTrans.naturality_apply]
    rfl
  have hv : ∀ k : Fin (m + 1), V.map (ext0 (SimplexCategory.const ⦋0⦌ ⦋m⦌ k)).op s.1 = degE x.1 := by
    intro k
    have h := congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ Core.LMap ((core V).ι.app _ x)
        ((core V).ι.app _ x) => (SSet.yonedaEquiv z).1)
      (hg (SSet.yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ k))))
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h
    rw [NLMap.app_eq_map, Equiv.apply_symm_apply, Core.yoneda_const] at h
    refine h.trans ?_
    change V.map _ ((cmp x).app _ (ofPt x RelativeMorphism.const)).1 = _
    rw [ha, ← Functor.map_comp_apply, ← op_comp]
    rfl
  have hcore : s.1 ∈ (core V).obj (op ⦋m + 1⦌) := by
    intro α
    rw [edge_degenerate s hv α, degE, StableAdams.PicardFundamentalGroup.const_one_zero_eq_σ]
    exact isEquivEdge_degen _
  let t : (Core.LMap x x) _⦋m⦌ :=
    ⟨⟨s.1, hcore⟩, Subtype.ext s.2.1, Subtype.ext s.2.2⟩
  refine ⟨SSet.yonedaEquiv.symm t, ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

lemma cmp_idLoop (x : (core V : SSet.{u}) _⦋0⦌) :
    (cmp x).app _ (ofPt x RelativeMorphism.const) = ofPt x.1 RelativeMorphism.const := by
  apply Subtype.ext
  change (core V).ι.app _ (SSet.yonedaEquiv (SSet.const x)) = SSet.yonedaEquiv (SSet.const x.1)
  rw [Core.yoneda_const, Core.yoneda_const, NatTrans.naturality_apply]
  rfl

/-- **The core and the quasicategory have the same loop-mapping homotopy groups.** -/
def coreMulEquiv (x : (core V : SSet.{u}) _⦋0⦌) (n : ℕ) :
    π (Core.LMap x x) (n + 1) (ofPt x RelativeMorphism.const) ≃*
      π (Core.LMap x.1 x.1) (n + 1) (ofPt x.1 RelativeMorphism.const) :=
  MulEquiv.ofBijective (KanCx.mapπHom (n := n) (cmp x) (cmp_idLoop x))
    (by
      have h := mapπ_bijective (cmp x) (ofPt x RelativeMorphism.const) (lmap_coreι_lift x) n
      have e : ∀ {b : (Core.LMap x.1 x.1) _⦋0⦌} (hb : (cmp x).app _ (ofPt x RelativeMorphism.const) = b),
          Function.Bijective (mapπ (n := n + 1) (x := ofPt x RelativeMorphism.const) (cmp x) rfl) →
            Function.Bijective (mapπ (n := n + 1) (x := ofPt x RelativeMorphism.const) (cmp x) hb) := by
        intro b hb hh; subst hb; exact hh
      exact e (cmp_idLoop x) h)

/-- The core vertex of a vertex. -/
abbrev cv (z : V _⦋0⦌) : (core V : SSet.{u}) _⦋0⦌ := ⟨z, vertex_mem_core z⟩

end StableAdams.PLocalStableAdamsConjecture.LMapVertex
