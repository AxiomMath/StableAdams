module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitComparison
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitSigmaPi
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Coproduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Column comparisons of binary sums and of discrete families of copies

* `chainQI_colG_sum`: the column comparison of the action on `Y₁ ⊕ Y₂` is a chain quasi-isomorphism when both
  summand comparisons are (singular simplices are connected, so each lies in one summand: `isIso_sumSingIncl`).
* `chainQI_colG_discProd`: for a discrete set `M` acted on trivially, the column comparison of `M × Y` is a chain
  quasi-isomorphism when that of `Y` is (`M × Y ≅ Σ_{m ∈ M} Y`, `chainQI_colG_sigma`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {Hd H : Type} [Group Hd] [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- The action on a binary sum. -/
def sumRA {Z₁ Z₂ : Type} {G : Type} [Group G] (A₁ : RightActData Z₁ G) (A₂ : RightActData Z₂ G) :
    RightActData (Z₁ ⊕ Z₂) G where
  act x g := Sum.map (fun y => A₁.act y g) (fun y => A₂.act y g) x
  act_one x := by cases x <;> simp [RightActData.act_one]
  act_mul x g h := by cases x <;> simp [RightActData.act_mul]

section sum

variable {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] (B₁ : RightActData Y₁ H) (B₂ : RightActData Y₂ H)
  (hB₁ : Continuous fun p : Y₁ × H => B₁.act p.1 p.2) (hB₂ : Continuous fun p : Y₂ × H => B₂.act p.1 p.2)

include hB₁ hB₂ in
lemma continuous_sumRA : Continuous fun p : (Y₁ ⊕ Y₂) × H => (sumRA B₁ B₂).act p.1 p.2 := by
  have e : (fun p : (Y₁ ⊕ Y₂) × H => (sumRA B₁ B₂).act p.1 p.2) =
      Sum.elim (fun q => Sum.inl (B₁.act q.1 q.2)) (fun q => Sum.inr (B₂.act q.1 q.2)) ∘
        (Homeomorph.sumProdDistrib (X := Y₁) (Y := Y₂) (Z := H)) := by
    funext p
    obtain ⟨y | y, g⟩ := p <;> rfl
  rw [e]
  exact ((_root_.continuous_inl.comp hB₁).sumElim (_root_.continuous_inr.comp hB₂)).comp
    (Homeomorph.sumProdDistrib (X := Y₁) (Y := Y₂) (Z := H)).continuous

/-- The left summand inclusion. -/
def inlC : TopSimpCoord (orbAct B₁ hB₁) (orbAct (sumRA B₁ B₂) (continuous_sumRA B₁ B₂ hB₁ hB₂)) where
  Ψ :=
    { Φ := fun _ => CoordFunctor.ofEquivariant Sum.inl (MonoidHom.id H) fun _ _ => rfl
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := _root_.continuous_inl
  contL _ := continuous_snd

/-- The right summand inclusion. -/
def inrC : TopSimpCoord (orbAct B₂ hB₂) (orbAct (sumRA B₁ B₂) (continuous_sumRA B₁ B₂ hB₁ hB₂)) where
  Ψ :=
    { Φ := fun _ => CoordFunctor.ofEquivariant Sum.inr (MonoidHom.id H) fun _ _ => rfl
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := _root_.continuous_inr
  contL _ := continuous_snd

/-- The two summand families of singular simplices, indexed by `Bool`. -/
abbrev sumFam : Bool → SSet.{0} := fun b =>
  cond b (diagSing (topDiag (orbAct B₂ hB₂))) (diagSing (topDiag (orbAct B₁ hB₁)))

/-- The singular simplices of the summands, into those of the sum. -/
def sumSingIncl : sigmaSSet (sumFam B₁ B₂ hB₁ hB₂) ⟶
    diagSing (topDiag (orbAct (sumRA B₁ B₂) (continuous_sumRA B₁ B₂ hB₁ hB₂))) where
  app n := TypeCat.ofHom fun x => match x with
    | ⟨false, y⟩ => (diagSingMap (inlC B₁ B₂ hB₁ hB₂).topDiagHom).app n y
    | ⟨true, y⟩ => (diagSingMap (inrC B₁ B₂ hB₁ hB₂).topDiagHom).app n y
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨b, y⟩ := x
    cases b
    · exact (diagSingMap_natural_apply (inlC B₁ B₂ hB₁ hB₂).topDiagHom θ y).symm
    · exact (diagSingMap_natural_apply (inrC B₁ B₂ hB₁ hB₂).topDiagHom θ y).symm

instance isIso_sumSingIncl : IsIso (sumSingIncl B₁ B₂ hB₁ hB₂) := by
  have : ∀ n, IsIso ((sumSingIncl B₁ B₂ hB₁ hB₂).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · have h' := congrArg (fun z => TopCat.toSSetObjEquivSet _ n z) h
      obtain ⟨b, y⟩ := x
      obtain ⟨b', y'⟩ := x'
      have hv := congrArg Prod.fst (DFunLike.congr_fun h' (stdSimplex.vertex 0))
      cases b <;> cases b'
      · refine Sigma.ext rfl (heq_of_eq ?_)
        apply (TopCat.toSSetObjEquivSet _ n).injective
        ext t : 1
        have ht : ((Sum.inl (TopCat.toSSetObjEquivSet _ n y t).1 : Y₁ ⊕ Y₂), (TopCat.toSSetObjEquivSet _ n y t).2) =
            (Sum.inl (TopCat.toSSetObjEquivSet _ n y' t).1, (TopCat.toSSetObjEquivSet _ n y' t).2) := DFunLike.congr_fun h' t
        have h2 := congrArg Prod.snd ht
        exact Prod.ext (Sum.inl_injective (congrArg Prod.fst ht)) h2
      · have hv' : (Sum.inl ((TopCat.toSSetObjEquivSet _ n y) (stdSimplex.vertex 0)).1 : Y₁ ⊕ Y₂) =
            Sum.inr ((TopCat.toSSetObjEquivSet _ n y') (stdSimplex.vertex 0)).1 := hv
        exact absurd hv' Sum.inl_ne_inr
      · have hv' : (Sum.inr ((TopCat.toSSetObjEquivSet _ n y) (stdSimplex.vertex 0)).1 : Y₁ ⊕ Y₂) =
            Sum.inl ((TopCat.toSSetObjEquivSet _ n y') (stdSimplex.vertex 0)).1 := hv
        exact absurd hv' Sum.inr_ne_inl
      · refine Sigma.ext rfl (heq_of_eq ?_)
        apply (TopCat.toSSetObjEquivSet _ n).injective
        ext t : 1
        have ht : ((Sum.inr (TopCat.toSSetObjEquivSet _ n y t).1 : Y₁ ⊕ Y₂), (TopCat.toSSetObjEquivSet _ n y t).2) =
            (Sum.inr (TopCat.toSSetObjEquivSet _ n y' t).1, (TopCat.toSSetObjEquivSet _ n y' t).2) := DFunLike.congr_fun h' t
        have h2 := congrArg Prod.snd ht
        exact Prod.ext (Sum.inr_injective (congrArg Prod.fst ht)) h2
    · let c := TopCat.toSSetObjEquivSet _ n z
      have hc : Continuous fun t => (c t).1 := continuous_fst.comp c.continuous
      rcases Sum.isPreconnected_iff.1 (isPreconnected_range hc) with ⟨T, -, hT⟩ | ⟨T, -, hT⟩
      · have hl : ∀ t, ∃ y, (c t).1 = Sum.inl y := fun t => by
          have : (c t).1 ∈ Set.range fun t => (c t).1 := ⟨t, rfl⟩
          rw [hT] at this
          obtain ⟨y, -, hy⟩ := this
          exact ⟨y, hy.symm⟩
        obtain ⟨y0, -⟩ := hl (stdSimplex.vertex 0)
        let g : stdSimplex ℝ (Fin (n.unop.len + 1)) → Y₁ := fun t => Sum.elim id (fun _ => y0) (c t).1
        have hg : Continuous g := (continuous_id.sumElim continuous_const).comp hc
        refine ⟨⟨false, (TopCat.toSSetObjEquivSet _ n).symm ⟨fun t => (g t, (c t).2),
          hg.prodMk (continuous_snd.comp c.continuous)⟩⟩, ?_⟩
        apply (TopCat.toSSetObjEquivSet _ n).injective
        ext t : 1
        refine Prod.ext ?_ rfl
        obtain ⟨y, hy⟩ := hl t
        change Sum.inl (g t) = (c t).1
        simp only [g, hy, Sum.elim_inl, id]
      · have hr : ∀ t, ∃ y, (c t).1 = Sum.inr y := fun t => by
          have : (c t).1 ∈ Set.range fun t => (c t).1 := ⟨t, rfl⟩
          rw [hT] at this
          obtain ⟨y, -, hy⟩ := this
          exact ⟨y, hy.symm⟩
        obtain ⟨y0, -⟩ := hr (stdSimplex.vertex 0)
        let g : stdSimplex ℝ (Fin (n.unop.len + 1)) → Y₂ := fun t => Sum.elim (fun _ => y0) id (c t).1
        have hg : Continuous g := (continuous_const.sumElim continuous_id).comp hc
        refine ⟨⟨true, (TopCat.toSSetObjEquivSet _ n).symm ⟨fun t => (g t, (c t).2),
          hg.prodMk (continuous_snd.comp c.continuous)⟩⟩, ?_⟩
        apply (TopCat.toSSetObjEquivSet _ n).injective
        ext t : 1
        refine Prod.ext ?_ rfl
        obtain ⟨y, hy⟩ := hr t
        change Sum.inr (g t) = (c t).1
        simp only [g, hy, Sum.elim_inr, id]
  exact NatIso.isIso_of_isIso_app _

variable {Yd₁ Yd₂ : Type} (Bd₁ : RightActData Yd₁ Hd) (Bd₂ : RightActData Yd₂ Hd)

/-- The nerve families of the summands, indexed by `Bool`. -/
abbrev sumNerveFam : Bool → SSet.{0} := fun b => cond b (ptNerve Bd₂) (ptNerve Bd₁)

/-- The nerve of a sum of actions, into the tagged union of the nerves. -/
def sumNerveSplit : ptNerve (sumRA Bd₁ Bd₂) ⟶ sigmaSSet (sumNerveFam Bd₁ Bd₂) where
  app _ := TypeCat.ofHom fun p => match p with
    | (Sum.inl y, g) => ⟨false, (y, g)⟩
    | (Sum.inr y, g) => ⟨true, (y, g)⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨y | y, g⟩ := p <;> rfl

instance isIso_sumNerveSplit : IsIso (sumNerveSplit Bd₁ Bd₂) := by
  have : ∀ n, IsIso ((sumNerveSplit Bd₁ Bd₂).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' h => ?_, fun z => ?_⟩
    · obtain ⟨y | y, g⟩ := p <;> obtain ⟨y' | y', g'⟩ := p'
      · have h1 := Sigma.mk.inj h
        have h2 := eq_of_heq h1.2
        have h3 := congrArg Prod.snd h2
        exact Prod.ext (congrArg Sum.inl (congrArg Prod.fst h2)) h3
      · exact absurd (Sigma.mk.inj h).1 (by simp)
      · exact absurd (Sigma.mk.inj h).1 (by simp)
      · have h1 := Sigma.mk.inj h
        have h2 := eq_of_heq h1.2
        have h3 := congrArg Prod.snd h2
        exact Prod.ext (congrArg Sum.inr (congrArg Prod.fst h2)) h3
    · obtain ⟨b, w⟩ := z
      cases b
      · obtain ⟨y, g⟩ := w
        exact ⟨(Sum.inl y, g), rfl⟩
      · obtain ⟨y, g⟩ := w
        exact ⟨(Sum.inr y, g), rfl⟩
  exact NatIso.isIso_of_isIso_app _

variable (ψ : Hd →* H) (f₁ : Yd₁ → Y₁) (f₂ : Yd₂ → Y₂)
  (hf₁ : ∀ y g, f₁ (Bd₁.act y g) = B₁.act (f₁ y) (ψ g)) (hf₂ : ∀ y g, f₂ (Bd₂.act y g) = B₂.act (f₂ y) (ψ g))

/-- The coordinate functor of a sum of equivariant maps. -/
def sumCoord : CoordFunctor (sumRA Bd₁ Bd₂) (sumRA B₁ B₂) :=
  CoordFunctor.ofEquivariant (Sum.map f₁ f₂) ψ fun x g => by
    cases x
    · exact congrArg Sum.inl (hf₁ _ _)
    · exact congrArg Sum.inr (hf₂ _ _)

/-- The summand comparisons, indexed by `Bool`. -/
def sumColFam : ∀ b : Bool, sumNerveFam Bd₁ Bd₂ b ⟶ sumFam B₁ B₂ hB₁ hB₂ b
  | false => colG Bd₁ B₁ hB₁ (CoordFunctor.ofEquivariant f₁ ψ hf₁)
  | true => colG Bd₂ B₂ hB₂ (CoordFunctor.ofEquivariant f₂ ψ hf₂)

theorem colG_sum :
    colG (sumRA Bd₁ Bd₂) (sumRA B₁ B₂) (continuous_sumRA B₁ B₂ hB₁ hB₂) (sumCoord B₁ B₂ Bd₁ Bd₂ ψ f₁ f₂ hf₁ hf₂) =
      sumNerveSplit Bd₁ Bd₂ ≫ sigmaSSetMap (sumColFam B₁ B₂ hB₁ hB₂ Bd₁ Bd₂ ψ f₁ f₂ hf₁ hf₂) ≫
        sumSingIncl B₁ B₂ hB₁ hB₂ :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => by
    obtain ⟨y | y, g⟩ := p
    · apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      rfl
    · apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      rfl)

variable (R : Type) [CommRing R]

/-- **Sums of column comparisons.** -/
theorem chainQI_colG_sum (h₁ : ChainQI R (colG Bd₁ B₁ hB₁ (CoordFunctor.ofEquivariant f₁ ψ hf₁)))
    (h₂ : ChainQI R (colG Bd₂ B₂ hB₂ (CoordFunctor.ofEquivariant f₂ ψ hf₂))) :
    ChainQI R (colG (sumRA Bd₁ Bd₂) (sumRA B₁ B₂) (continuous_sumRA B₁ B₂ hB₁ hB₂)
      (sumCoord B₁ B₂ Bd₁ Bd₂ ψ f₁ f₂ hf₁ hf₂)) := by
  rw [colG_sum B₁ B₂ hB₁ hB₂ Bd₁ Bd₂ ψ f₁ f₂ hf₁ hf₂]
  refine chainQI_comp R (chainQI_of_isIso R _) (chainQI_comp R (chainQI_sigmaSSetMap R _ fun b => ?_)
    (chainQI_of_isIso R _))
  cases b
  · exact h₁
  · exact h₂

end sum

/-! ### Discrete families of copies -/

section discProd

variable (M : Type) [TopologicalSpace M] [DiscreteTopology M]

/-- `M` acted on trivially, times an action. -/
def discProdRA {Z G : Type} [Group G] (A : RightActData Z G) : RightActData (M × Z) G where
  act x g := (x.1, A.act x.2 g)
  act_one x := by rw [A.act_one]
  act_mul x g h := by rw [A.act_mul]

variable {Y : Type} [TopologicalSpace Y] (B : RightActData Y H) (hB : Continuous fun p : Y × H => B.act p.1 p.2)

include hB in
lemma continuous_discProdRA : Continuous fun p : (M × Y) × H => (discProdRA M B).act p.1 p.2 :=
  (continuous_fst.comp continuous_fst).prodMk (hB.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))

/-- `M × Y ≃ₜ Σ_{m ∈ M} Y` for discrete `M`. -/
def discProdHomeo : (M × Y) ≃ₜ (Σ _ : M, Y) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_left.2 fun _ => continuous_sigmaMk (σ := fun _ : M => Y)
  continuous_invFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id

variable {Yd : Type} (Bd : RightActData Yd Hd) (ψ : Hd →* H) (f : Yd → Y)
  (hf : ∀ y g, f (Bd.act y g) = B.act (f y) (ψ g))

/-- `M × Y_d ≃ Σ_{m ∈ M} Y_d`. -/
def discEquiv (Z : Type) : (M × Z) ≃ (Σ _ : M, Z) where
  toFun x := ⟨x.1, x.2⟩
  invFun x := (x.1, x.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable (R : Type) [CommRing R]

/-- **Discrete families of copies of a column comparison.** -/
theorem chainQI_colG_discProd (h : ChainQI R (colG Bd B hB (CoordFunctor.ofEquivariant f ψ hf))) :
    ChainQI R (colG (discProdRA M Bd) (discProdRA M B) (continuous_discProdRA M B hB)
      (CoordFunctor.ofEquivariant (Prod.map id f) ψ fun x g => Prod.ext rfl (hf x.2 g))) := by
  have hS := chainQI_colG_sigma (fun _ : M => B) (fun _ => hB) (fun _ : M => Bd) ψ (fun _ => f)
    (fun _ => hf) R fun _ => h
  exact chainQI_colG_transport (continuous_discProdRA M B hB) (continuous_sigmaRA (fun _ : M => B) fun _ => hB)
    (discProdHomeo M) (fun _ _ => rfl) (discEquiv M Yd) (fun _ _ => rfl) R _ _ (fun _ => rfl) (fun _ _ => rfl) hS

end discProd

end StableAdams.ArithmeticFractureSquare.PointNerve
