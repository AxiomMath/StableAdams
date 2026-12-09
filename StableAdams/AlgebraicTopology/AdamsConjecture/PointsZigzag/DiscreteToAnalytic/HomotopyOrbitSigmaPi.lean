module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.HomotopyOrbitComparison
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Coproduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.Coproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Column comparisons of disjoint unions and finite products of actions

* **Disjoint unions.** For actions `B i` of `H` on spaces `Y i` and `Bd i` of `H_d` on sets `Y_d i`, equivariant
  maps `f i` for one homomorphism `ψ`, the column comparison of the disjoint union is the coproduct of the column
  comparisons (singular simplices are connected, so each lies in one summand: `isIso_sigmaSingIncl`), hence an
  `R`-chain quasi-isomorphism when every summand is (`chainQI_colG_sigma`).
* **Finite products.** For finitely many actions of groups `H i` on `Y i` and equivariant `(f i, ψ i)`, the column
  comparison of the product action of `∏ H i` on `∏ Y i` is the product of the column comparisons
  (`isIso_piSingProj`), hence an `R`-chain quasi-isomorphism when every factor is (`chainQI_colG_pi`).
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section

set_option linter.unusedSectionVars false

set_option maxHeartbeats 4000000

namespace StableAdams.ArithmeticFractureSquare.PointNerve

instance instConnectedStdSimplex (n : ℕ) : ConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := by
  have := isPreconnected_stdSimplex n
  exact { toPreconnectedSpace := this, toNonempty := ⟨stdSimplex.vertex 0⟩ }

/-! ### Disjoint unions -/

section sigma

variable {I : Type} {Hd H : Type} [Group Hd] [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
  {Y : I → Type} [∀ i, TopologicalSpace (Y i)] (B : ∀ i, RightActData (Y i) H)
  (hB : ∀ i, Continuous fun p : Y i × H => (B i).act p.1 p.2)

/-- The action on a disjoint union. -/
def sigmaRA {Z : I → Type} {G : Type} [Group G] (A : ∀ i, RightActData (Z i) G) : RightActData (Σ i, Z i) G where
  act x g := ⟨x.1, (A x.1).act x.2 g⟩
  act_one x := by rw [(A x.1).act_one]
  act_mul x g h := by rw [(A x.1).act_mul]

include hB in
lemma continuous_sigmaRA : Continuous fun p : (Σ i, Y i) × H => (sigmaRA B).act p.1 p.2 := by
  let g : (Sigma fun i => Y i × H) → Sigma Y := fun q => ⟨q.1, (B q.1).act q.2.1 q.2.2⟩
  have hg : Continuous g := continuous_sigma fun i => (continuous_sigmaMk (σ := Y)).comp (hB i)
  have e : (fun p : (Sigma Y) × H => (sigmaRA B).act p.1 p.2) =
      g ∘ (Homeomorph.sigmaProdDistrib (X := Y) (Y := H)) := by
    funext p; rfl
  rw [e]
  exact hg.comp (Homeomorph.sigmaProdDistrib (X := Y) (Y := H)).continuous

/-- The inclusion of a summand, as a continuous coordinate functor. -/
def sigmaIncl (i : I) : TopSimpCoord (orbAct (B i) (hB i)) (orbAct (sigmaRA B) (continuous_sigmaRA B hB)) where
  Ψ :=
    { Φ := fun _ => CoordFunctor.ofEquivariant (Sigma.mk i) (MonoidHom.id H) fun _ _ => rfl
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_sigmaMk (σ := Y)
  contL _ := continuous_snd

/-- The singular simplices of the summands, into those of the disjoint union. -/
def sigmaSingIncl : sigmaSSet (fun i => diagSing (topDiag (orbAct (B i) (hB i)))) ⟶
    diagSing (topDiag (orbAct (sigmaRA B) (continuous_sigmaRA B hB))) where
  app n := TypeCat.ofHom fun x => (diagSingMap (sigmaIncl B hB x.1).topDiagHom).app n x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    (diagSingMap_natural_apply (sigmaIncl B hB x.1).topDiagHom θ x.2).symm

instance isIso_sigmaSingIncl : IsIso (sigmaSingIncl B hB) := by
  have : ∀ n, IsIso ((sigmaSingIncl B hB).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · obtain ⟨i, x⟩ := x
      obtain ⟨i', x'⟩ := x'
      have h' := congrArg (fun z => TopCat.toSSetObjEquivSet _ n z) h
      have hv := congrArg (fun z => z.1.1) (DFunLike.congr_fun h' (stdSimplex.vertex 0))
      change i = i' at hv
      subst hv
      refine Sigma.ext rfl (heq_of_eq ?_)
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      have ht : ((⟨i, (TopCat.toSSetObjEquivSet _ n x t).1⟩ : Sigma Y), (TopCat.toSSetObjEquivSet _ n x t).2) =
          (⟨i, (TopCat.toSSetObjEquivSet _ n x' t).1⟩, (TopCat.toSSetObjEquivSet _ n x' t).2) := DFunLike.congr_fun h' t
      show (TopCat.toSSetObjEquivSet _ n x) t = (TopCat.toSSetObjEquivSet _ n x') t
      have h2 := congrArg Prod.snd ht
      exact Prod.ext (sigma_mk_injective (β := Y) (congrArg Prod.fst ht)) h2
    · let c := TopCat.toSSetObjEquivSet _ n z
      obtain ⟨i, g, hg, hfg⟩ := Continuous.exists_lift_sigma
        (continuous_fst.comp c.continuous : Continuous fun t => (c t).1)
      refine ⟨⟨i, (TopCat.toSSetObjEquivSet _ n).symm ⟨fun t => (g t, (c t).2),
        hg.prodMk (continuous_snd.comp c.continuous)⟩⟩, ?_⟩
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      refine Prod.ext ?_ rfl
      exact (congrFun hfg t).symm
  exact NatIso.isIso_of_isIso_app _

variable {Yd : I → Type} (Bd : ∀ i, RightActData (Yd i) Hd)

/-- The nerve of a disjoint union of actions is the disjoint union of the nerves. -/
def sigmaNerveIso : ptNerve (sigmaRA Bd) ≅ sigmaSSet fun i => ptNerve (Bd i) where
  hom := { app := fun _ => TypeCat.ofHom fun p => ⟨p.1.1, (p.1.2, p.2)⟩ }
  inv := { app := fun _ => TypeCat.ofHom fun p => (⟨p.1, p.2.1⟩, p.2.2) }

variable (ψ : Hd →* H) (f : ∀ i, Yd i → Y i) (hf : ∀ i y g, f i ((Bd i).act y g) = (B i).act (f i y) (ψ g))

/-- The coordinate functor of a disjoint union of equivariant maps. -/
def sigmaCoord : CoordFunctor (sigmaRA Bd) (sigmaRA B) :=
  CoordFunctor.ofEquivariant (fun x => ⟨x.1, f x.1 x.2⟩) ψ fun x g => by
    change (⟨x.1, f x.1 ((Bd x.1).act x.2 g)⟩ : Σ i, Y i) = ⟨x.1, (B x.1).act (f x.1 x.2) (ψ g)⟩
    rw [hf]

theorem colG_sigma :
    colG (sigmaRA Bd) (sigmaRA B) (continuous_sigmaRA B hB) (sigmaCoord B Bd ψ f hf) =
      (sigmaNerveIso Bd).hom ≫ sigmaSSetMap (fun i => colG (Bd i) (B i) (hB i)
        (CoordFunctor.ofEquivariant (f i) ψ (hf i))) ≫ sigmaSingIncl B hB :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun _ => by
    apply (TopCat.toSSetObjEquivSet _ n).injective
    ext t : 1
    rfl)

variable (R : Type) [CommRing R]

/-- **Disjoint unions of column comparisons.** -/
theorem chainQI_colG_sigma
    (h : ∀ i, ChainQI R (colG (Bd i) (B i) (hB i) (CoordFunctor.ofEquivariant (f i) ψ (hf i)))) :
    ChainQI R (colG (sigmaRA Bd) (sigmaRA B) (continuous_sigmaRA B hB) (sigmaCoord B Bd ψ f hf)) := by
  rw [colG_sigma B hB Bd ψ f hf]
  exact chainQI_comp R (chainQI_of_isIso R _)
    (chainQI_comp R (chainQI_sigmaSSetMap R _ h) (chainQI_of_isIso R _))

end sigma

/-! ### Finite products -/

section pi

variable {ι : Type} {Hd H : ι → Type} [∀ i, Group (Hd i)] [∀ i, TopologicalSpace (H i)] [∀ i, Group (H i)]
  [∀ i, IsTopologicalGroup (H i)] {Y : ι → Type} [∀ i, TopologicalSpace (Y i)] (B : ∀ i, RightActData (Y i) (H i))
  (hB : ∀ i, Continuous fun p : Y i × H i => (B i).act p.1 p.2)

include hB in
lemma continuous_piAct : Continuous fun p : (∀ i, Y i) × (∀ i, H i) => (piAct B).act p.1 p.2 :=
  continuous_pi fun i => (hB i).comp
    (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))

/-- The projection to a factor, as a continuous coordinate functor. -/
def piProjC (i : ι) : TopSimpCoord (orbAct (piAct B) (continuous_piAct B hB)) (orbAct (B i) (hB i)) where
  Ψ :=
    { Φ := fun _ => CoordFunctor.ofEquivariant (fun y => y i) (Pi.evalMonoidHom H i) fun _ _ => rfl
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_apply i
  contL _ := (continuous_apply i).comp continuous_snd

/-- The singular simplices of the product, into the product of those of the factors. -/
def piSingProj : diagSing (topDiag (orbAct (piAct B) (continuous_piAct B hB))) ⟶
    piSSet fun i => diagSing (topDiag (orbAct (B i) (hB i))) where
  app n := TypeCat.ofHom fun x =>
    (fun i => (diagSingMap (piProjC B hB i).topDiagHom).app n x : ∀ i, (diagSing (topDiag (orbAct (B i) (hB i)))).obj n)
  naturality n n' θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    funext i
    exact (diagSingMap_natural_apply (piProjC B hB i).topDiagHom θ x).symm

instance isIso_piSingProj : IsIso (piSingProj B hB) := by
  have : ∀ n, IsIso ((piSingProj B hB).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun x x' h => ?_, fun z => ?_⟩
    · apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      refine Prod.ext (funext fun i => ?_) (funext fun k => funext fun i => ?_)
      · exact congrArg Prod.fst (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquivSet _ n) (congrFun h i)) t)
      · exact congrFun (congrArg Prod.snd
          (DFunLike.congr_fun (congrArg (TopCat.toSSetObjEquivSet _ n) (congrFun h i)) t)) k
    · let c := fun i => TopCat.toSSetObjEquivSet _ n (z i)
      refine ⟨(TopCat.toSSetObjEquivSet _ n).symm ⟨fun t => (fun i => (c i t).1, fun k i => (c i t).2 k),
        (continuous_pi fun i => continuous_fst.comp (c i).continuous).prodMk
          (continuous_pi fun k => continuous_pi fun i =>
            (continuous_apply k).comp (continuous_snd.comp (c i).continuous))⟩, ?_⟩
      funext i
      apply (TopCat.toSSetObjEquivSet _ n).injective
      ext t : 1
      rfl
  exact NatIso.isIso_of_isIso_app _

variable {Yd : ι → Type} (Bd : ∀ i, RightActData (Yd i) (Hd i))

/-- The nerve of a product of actions, into the product of the nerves. -/
def piNerveProj : ptNerve (piAct Bd) ⟶ piSSet fun i => ptNerve (Bd i) where
  app _ := TypeCat.ofHom fun p i => (p.1 i, fun k => p.2 k i)
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p => funext fun i =>
    congrFun (congrArg (fun z => fun i => (z.1 i, fun k => z.2 k i))
      (nerveOp_piAct Bd α.unop p.1 p.2)) i

instance isIso_piNerveProj : IsIso (piNerveProj Bd) := by
  have : ∀ n, IsIso ((piNerveProj Bd).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' h => ?_, fun z => ⟨(fun i => (z i).1, fun k i => (z i).2 k), funext fun i => rfl⟩⟩
    refine Prod.ext (funext fun i => congrArg Prod.fst (congrFun h i)) (funext fun k => funext fun i => ?_)
    exact congrFun (congrArg Prod.snd (congrFun h i)) k
  exact NatIso.isIso_of_isIso_app _

variable (ψ : ∀ i, Hd i →* H i) (f : ∀ i, Yd i → Y i)
  (hf : ∀ i y g, f i ((Bd i).act y g) = (B i).act (f i y) (ψ i g))

/-- The coordinate functor of a product of equivariant maps. -/
def piCoordF : CoordFunctor (piAct Bd) (piAct B) :=
  CoordFunctor.ofEquivariant (fun y i => f i (y i)) (MonoidHom.piMap ψ) fun y g => funext fun i => hf i (y i) (g i)

theorem colG_pi :
    colG (piAct Bd) (piAct B) (continuous_piAct B hB) (piCoordF B Bd ψ f hf) ≫ piSingProj B hB =
      piNerveProj Bd ≫ piMap fun i => colG (Bd i) (B i) (hB i) (CoordFunctor.ofEquivariant (f i) (ψ i) (hf i)) :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => funext fun _ => rfl)

variable (R : Type) [CommRing R]

/-- **Finite products of column comparisons.** -/
theorem chainQI_colG_pi [Finite ι]
    (h : ∀ i, ChainQI R (colG (Bd i) (B i) (hB i) (CoordFunctor.ofEquivariant (f i) (ψ i) (hf i)))) :
    ChainQI R (colG (piAct Bd) (piAct B) (continuous_piAct B hB) (piCoordF B Bd ψ f hf)) := by
  have e : colG (piAct Bd) (piAct B) (continuous_piAct B hB) (piCoordF B Bd ψ f hf) =
      (piNerveProj Bd ≫ piMap fun i => colG (Bd i) (B i) (hB i) (CoordFunctor.ofEquivariant (f i) (ψ i) (hf i))) ≫
        inv (piSingProj B hB) := (IsIso.eq_comp_inv _).2 (colG_pi B hB Bd ψ f hf)
  rw [e]
  exact chainQI_comp R (chainQI_comp R (chainQI_of_isIso R _) (chainQI_piMap R _ h)) (chainQI_of_isIso R _)

end pi

end StableAdams.ArithmeticFractureSquare.PointNerve
