module

public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.VertexStringFiber
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.SpineFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full mapping spaces are the strict string fibers over two vertices

For a quasicategory `X` and a two-vertex string `z`, the full mapping space `Map_X(z₀, z₁)` is,
by the inclusion `f ↦ f ∘ swap` into `core(X^{Δ[1]})` (its vertical edges are degenerate, hence in the
core), the actual pullback of the core restriction `core(X^{Δ[1]}) → core(X^{V_1})` along the vertex
string `z`. The identification is natural in postcomposition, so postcomposition with a `J`-inverse
map is weak on full mapping spaces.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace JEqv

universe u

open SSet QCat StableAdams.SectionedFibrationClassification.Core SliceEnrich CoreRes MappingSpace SpineFib

variable (X : SSet.{u}) [X.Quasicategory] (z : Fin 2 → X _⦋0⦌)

/-- The swapped map `Δ[1] × Δ[n] → X` of a full mapping simplex is in the core. -/
lemma fmap_mem_core {U : SimplexCategoryᵒᵖ} (f : (FMap (z 0) (z 1)).obj U) :
    ((β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom ≫ f.1 : (Fun (Δ[1] : SSet.{u}) X).obj U) ∈
      (core (Fun (Δ[1] : SSet.{u}) X)).obj U := by
  refine (mem_core_iff_ys X _).2 fun a e => ?_
  obtain ⟨b, rfl⟩ : ∃ b : Fin 2, (stdSimplex.obj₀Equiv (n := 1)).symm b = a :=
    ⟨stdSimplex.obj₀Equiv a, Equiv.symm_apply_apply _ _⟩
  have h : lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm b)) (SSet.yonedaEquiv.symm e) ≫
      (β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom = SSet.yonedaEquiv.symm e ≫ endIncl U.unop b := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst, lift_snd, Category.assoc, endIncl,
        lift_fst, Category.comp_id]
    · rw [Category.assoc, CartesianMonoidalCategory.braiding_hom_snd, lift_fst, Category.assoc, endIncl,
        lift_snd]
      apply FFB.ext_vertices
      intro y
      apply FFB.vertex_ext
      rfl
  have hc : ∃ w, endIncl U.unop b ≫ f.1 = SSet.const w := by
    fin_cases b
    · exact ⟨_, f.2.1⟩
    · exact ⟨_, f.2.2⟩
  obtain ⟨w, hw⟩ := hc
  change IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (_ ≫ _ ≫ f.1)))
  rw [← Category.assoc, h, Category.assoc, hw, SSet.comp_const]
  change IsEquivEdge (SSet.Edge.mk' (X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op _))
  rw [show SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 from by
    ext t : 3; exact Subsingleton.elim (α := Fin 1) _ _]
  exact Core.isEquivEdge_degen _

/-- **The inclusion** `Map_X(z₀, z₁) → core(X^{Δ[1]})`. -/
def fincl : FMap (z 0) (z 1) ⟶ FCore (Δ[1] : SSet.{u}) X where
  app U := ↾fun f => ⟨(β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom ≫ f.1, fmap_mem_core X z f⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (by
    change (β_ Δ[1] (SSet.stdSimplex.obj V.unop)).hom ≫ (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ f.1 =
      (Δ[1] ◁ SSet.stdSimplex.map θ.unop) ≫ (β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom ≫ f.1
    rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right])

/-- The vertex `b` of `V_1`. -/
def vV (b : Fin 2) (U : SimplexCategoryᵒᵖ) :
    ((MarkedY.V.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj U :=
  ⟨stdSimplex.const 1 b U, ⟨{b}, ⟨b, rfl⟩, fun t ht => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 ht
    exact Finset.mem_singleton_self _⟩⟩

lemma vertOf_vV (b : Fin 2) (U : SimplexCategoryᵒᵖ) : vertOf (vV b U) = b := rfl

lemma fmap_w : RelNerve.toPt (FMap (z 0) (z 1)) ≫ vpt X z = fincl X z ≫ cr X (MarkedY.V.{u} 1).ι := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun f => Subtype.ext ?_)
  refine NatTrans.ext (funext fun U' => ConcreteCategory.hom_ext _ _ fun ⟨s, t⟩ => ?_)
  have key : ∀ b : Fin 2, endIncl U.unop b ≫ f.1 = SSet.const (z b) := by
    intro b
    fin_cases b
    · exact f.2.1
    · exact f.2.2
  have hs : (t, s.1) = (endIncl U.unop (vertOf s)).app U' t := by
    refine Prod.ext rfl ?_
    apply stdSimplex.objEquiv.injective
    ext l : 3
    exact vertOf_const s l
  change X.map _ (z (vertOf s)) = f.1.app U' (t, s.1)
  rw [hs]
  exact (congrArg (fun F => F.app U' t) (key (vertOf s))).symm

lemma end_of_cr {U : SimplexCategoryᵒᵖ} (σ : (FCore (Δ[1] : SSet.{u}) X).obj U) (p : (Δ[0] : SSet.{u}).obj U)
    (h : (cr X (MarkedY.V.{u} 1).ι).app U σ = (vpt X z).app U p) (b : Fin 2) :
    endIncl U.unop b ≫ (β_ (SSet.stdSimplex.obj U.unop) Δ[1]).hom ≫
      (σ.1 : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ X) = SSet.const (z b) := by
  refine NatTrans.ext (funext fun U' => ConcreteCategory.hom_ext _ _ fun t => ?_)
  have := congrArg (fun F : (Fun ((MarkedY.V.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) X).obj U =>
    F.app U' (vV b U', t)) (congrArg Subtype.val h)
  exact this

omit [X.Quasicategory] in
lemma braid_nat {U V : SimplexCategory} (θ : V ⟶ U) (σ : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U ⟶ X) :
    (β_ (SSet.stdSimplex.obj V) Δ[1]).hom ≫ (Δ[1] ◁ SSet.stdSimplex.map θ) ≫ σ =
      (SSet.stdSimplex.map θ ▷ Δ[1]) ≫ (β_ (SSet.stdSimplex.obj U) Δ[1]).hom ≫ σ := by
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_left]

lemma toPt_ext {T : SSet.{u}} (a b : T ⟶ (Δ[0] : SSet.{u})) : a = b :=
  stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **`Map_X(z₀, z₁)` is the strict string fiber over `z`.** -/
theorem fmap_isPullback :
    IsPullback (RelNerve.toPt (FMap (z 0) (z 1))) (fincl X z) (vpt X z) (cr X (MarkedY.V.{u} 1).ι) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (fmap_w X z)
    (fun s => { app U := ↾fun t => ⟨(β_ (SSet.stdSimplex.obj U.unop) Δ[1]).hom ≫ ((s.snd.app U t).1 :
          (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ X), by
        have h := congrArg (fun F => F.app U t) s.condition.symm
        exact ⟨end_of_cr X z _ _ h 0, end_of_cr X z _ _ h 1⟩⟩
                naturality U V θ := ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (by
                  change (β_ (SSet.stdSimplex.obj V.unop) Δ[1]).hom ≫ ((s.snd.app V (s.pt.map θ t)).1 :
                      (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj V.unop ⟶ X) =
                    (SSet.stdSimplex.map θ.unop ▷ Δ[1]) ≫ (β_ (SSet.stdSimplex.obj U.unop) Δ[1]).hom ≫
                      ((s.snd.app U t).1 : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ X)
                  have hn := congrArg Subtype.val (NatTrans.naturality_apply s.snd θ t)
                  change ((s.snd.app V (s.pt.map θ t)).1 : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj V.unop ⟶ X) =
                    (Δ[1] ◁ SSet.stdSimplex.map θ.unop) ≫ (s.snd.app U t).1 at hn
                  rw [hn]
                  exact braid_nat X _ _) })
    (fun s => toPt_ext _ _) (fun s => ?_) (fun s m _ h₂ => ?_))
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_)
    change (β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom ≫ (β_ (SSet.stdSimplex.obj U.unop) Δ[1]).hom ≫
      ((s.snd.app U t).1 : (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ X) = (s.snd.app U t).1
    exact SymmetricCategory.symmetry_assoc _ _ _
  · refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun t => Subtype.ext ?_)
    have h := congrArg Subtype.val (congrArg (fun F => F.app U t) h₂)
    change (β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom ≫ (m.app U t).1 = ((s.snd.app U t).1 :
      (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj U.unop ⟶ X) at h
    change (m.app U t).1 = (β_ (SSet.stdSimplex.obj U.unop) Δ[1]).hom ≫ (s.snd.app U t).1
    rw [← h, SymmetricCategory.symmetry_assoc]

variable {X} {Y : SSet.{u}} [Y.Quasicategory] (f : X ⟶ Y)

lemma fincl_post : fincl X z ≫ coreMap (postMap (Δ[1] : SSet.{u}) f) =
    CoherentMapRes.fmapPost f (z 0) (z 1) ≫ fincl Y (fun j => f.app _ (z j)) :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun g => Subtype.ext
    (Category.assoc (β_ Δ[1] (SSet.stdSimplex.obj U.unop)).hom g.1 f))

/-- **The fiber identification is natural**: `Map(z₀, z₁) ≅ StrFib z` carries postcomposition to the
induced map of strict string fibers. -/
lemma fmapPost_eq : CoherentMapRes.fmapPost f (z 0) (z 1) =
    (fmap_isPullback X z).isoPullback.hom ≫ strFibMap f z ≫
      (fmap_isPullback Y (fun j => f.app _ (z j))).isoPullback.inv := by
  rw [← cancel_mono (fmap_isPullback Y (fun j => f.app _ (z j))).isoPullback.hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext
  · exact toPt_ext _ _
  · rw [Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc, strFibMap_snd,
      IsPullback.isoPullback_hom_snd_assoc, fincl_post]

/-- **Postcomposition is weak on full mapping spaces** whenever it is weak on the cores of
`X^{Δ[1]}` and `X^{V_1}`. -/
theorem fmapPost_weak
    (hΔ : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (coreMap (postMap (Δ[1] : SSet.{u}) f)))
    (hV : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (coreMap (postMap ((MarkedY.V.{u} 1 : (Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) f))) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (CoherentMapRes.fmapPost f (z 0) (z 1)) := by
  rw [fmapPost_eq]
  exact (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp
    ((strFibMap_weak f z hΔ hV).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _))

end JEqv

end StableAdams.SectionedFibrationClassification
