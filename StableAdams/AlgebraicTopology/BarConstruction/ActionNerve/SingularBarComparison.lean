module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.PointCoefficient
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerveOperators
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereFactorSplitting
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.DiscreteToAnalytic.SectionMap
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Tactic.Lemma
import StableAdams.Topology.FiberBundle.Join.Circle
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular classifying bar is the diagonal singular set of the bar nerve space

For a Hausdorff locally compact topological group `G`, the internal nerve of `* ⋊ G` (the singular-bar
model `B_sing G = BsingMon (cgwhMon G)`) maps by the coordinate homeomorphisms-onto-k-ifications
`ofLevel` to the bar nerve space `topDiag (trivTopAct G)` (`levelCoord`, natural by `ofLevel_levelMap`), and on
singular simplices this is a bijection (compact simplices see the k-ification), whence the
comparison `bsingHom G : BsingMon (cgwhMon G) ⟶ diagSing (topDiag (trivTopAct G))` is an isomorphism
(`isIso_bsingHom`), natural in continuous homomorphisms (`bsingHom_natural`).
-/

open CategoryTheory CategoryTheory.Limits Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.Bar
  StableAdams.ArithmeticFractureSquare.BarBorel

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (G : Type) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]

/-- The action of `G` on the point underlying `cgwhMon G`. -/
abbrev αG : ContRightAction PUnit.{1} G := (cgwhMon G).action

lemma label_zero_eq {n : ℕ} (p : PUnit.{1} × (Fin n → G)) (j : Fin (n + 1)) :
    (αG G).label ((αG G).toLevel p) 0 j (Fin.zero_le _) = prefixProd p.2 j := by
  induction j using Fin.induction with
  | zero => rw [ContRightAction.label_self, prefixProd_zero]
  | succ k ih =>
    rw [(αG G).label_trans _ 0 k.castSucc k.succ (Fin.zero_le _) (Fin.castSucc_le_succ k), ih,
      ContRightAction.label_toLevel_succ, prefixProd_succ]

lemma label_eq {n : ℕ} (p : PUnit.{1} × (Fin n → G)) (i j : Fin (n + 1)) (h : i ≤ j) :
    (αG G).label ((αG G).toLevel p) i j h = (prefixProd p.2 i)⁻¹ * prefixProd p.2 j := by
  have e := (αG G).label_trans ((αG G).toLevel p) 0 i j (Fin.zero_le _) h
  rw [label_zero_eq, label_zero_eq] at e
  rw [e, inv_mul_cancel_left]

/-- **The coordinate map from the internal nerve of `* ⋊ G` to the bar nerve space.** -/
def levelCoord : (cgwhMon G).cat.internalNerve ⟶ topDiag (trivTopAct G) where
  app s := TopCat.ofHom ⟨fun F => (PUnit.unit, ((αG G).ofLevel F).2),
    continuous_const.prodMk (continuous_snd.comp (continuous_kspace_val.comp (αG G).continuous_ofLevel))⟩
  naturality {s t} θ := ConcreteCategory.hom_ext _ _ fun F => by
      apply Prod.ext
      · rfl
      funext k
      have key : ∀ F' : (αG G).actionCat.Level s.unop.len,
          ((αG G).ofLevel ((αG G).actionCat.levelMap θ.unop F')).2 k =
            (prefixProd ((αG G).ofLevel F').2 (θ.unop.toOrderHom k.castSucc))⁻¹ *
              prefixProd ((αG G).ofLevel F').2 (θ.unop.toOrderHom k.succ) := by
        intro F'
        obtain ⟨p, rfl⟩ : ∃ p, (αG G).toLevel p = F' := ⟨_, (αG G).toLevel_ofLevel F'⟩
        rw [(αG G).ofLevel_toLevel]
        exact (congrArg (fun z => z.2 k) ((αG G).ofLevel_levelMap θ.unop p)).trans (label_eq G p _ _ _)
      exact key F

/-- **The comparison of the singular classifying bar with the diagonal singular bar nerve space.** -/
def bsingHom : BsingMon (cgwhMon G) ⟶ diagSing (topDiag (trivTopAct G)) :=
  StableAdams.ArithmeticFractureSquare.SimplicialFiltration.diagFunctor.map (Functor.whiskerRight (levelCoord G) TopCat.toSSet)

lemma levelCoord_injective (s : SimplexCategoryᵒᵖ) : Function.Injective ((levelCoord G).app s) := by
  intro F F' h
  rw [← (αG G).toLevel_ofLevel F, ← (αG G).toLevel_ofLevel F']
  congr 1

instance isIso_bsingHom : IsIso (bsingHom G) := by
  have : ∀ s, IsIso ((bsingHom G).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun τ => ?_⟩
    · apply (TopCat.toSSetObjEquivSet _ s).injective
      ext t
      apply levelCoord_injective G s
      have := congrArg (fun z => (TopCat.toSSetObjEquivSet _ s z) t) h
      exact this
    · let τ' := TopCat.toSSetObjEquivSet _ s τ
      have hc : Continuous fun t => (show KSpace (PUnit.{1} × (Fin s.unop.len → G)) from τ' t) :=
        (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _ (PUnit.{1} × (Fin s.unop.len → G)) _).1 τ'.continuous
      refine ⟨(TopCat.toSSetObjEquivSet _ s).symm ⟨fun t => (αG G).toLevel (τ' t), (αG G).continuous_toLevel.comp hc⟩, ?_⟩
      apply (TopCat.toSSetObjEquivSet _ s).injective
      ext t
      change ((PUnit.unit, ((αG G).ofLevel ((αG G).toLevel (τ' t))).2) : PUnit.{1} × (Fin s.unop.len → G)) = τ' t
      exact Prod.ext (Subsingleton.elim _ _) (congrArg Prod.snd ((αG G).ofLevel_toLevel (τ' t)))
  exact NatIso.isIso_of_isIso_app _

variable {G} {G' : Type} [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G'] [LocallyCompactSpace G']
  [T2Space G']

/-- The bar nerve-space map of a continuous homomorphism. -/
def trivTopCoord (φ : G →* G') (hφ : Continuous φ) : TopSimpCoord (trivTopAct G) (trivTopAct G') where
  Ψ :=
    { Φ := fun _ =>
        { F := fun x => x
          L := fun _ g => φ g
          tgt := fun _ _ => rfl
          one := fun _ => map_one φ
          mul := fun _ g h => map_mul φ g h }
      F_natural := fun _ _ => rfl
      L_natural := fun _ _ _ => rfl }
  contF _ := continuous_id
  contL _ := hφ.comp continuous_snd

/-- **Naturality of the bar comparison in continuous homomorphisms.** -/
theorem bsingHom_natural (φ : G →* G') (hφ : Continuous φ) :
    barMap (cgwhHom φ hφ) ≫ bsingHom G' = bsingHom G ≫ diagSingMap (trivTopCoord φ hφ).topDiagHom :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

lemma isPreconnected_stdSimplex (n : ℕ) : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
  isPreconnected_iff_preconnectedSpace.mp (convex_stdSimplex ℝ (Fin (n + 1))).isPreconnected

variable (G) in
/-- **For a discrete group, constant simplices identify the nerve with the singular bar nerve space.** -/
instance isIso_csA_discrete [DiscreteTopology G] : IsIso (csA (trivTopAct G)) := by
  have : ∀ s, IsIso ((csA (trivTopAct G)).app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => ?_, fun τ => ?_⟩
    · have := congrArg (fun z => (TopCat.toSSetObjEquivSet _ s z) (stdSimplex.vertex 0)) h
      exact this
    · have := isPreconnected_stdSimplex s.unop.len
      let τ' := TopCat.toSSetObjEquivSet _ s τ
      have hg : Continuous (X := stdSimplex ℝ (Fin (s.unop.len + 1))) (Y := PUnit.{1} × (Fin s.unop.len → G))
          fun t => τ' t := τ'.continuous
      obtain ⟨y, hy⟩ : ∃ y, ∀ t, τ' t = y :=
        ⟨τ' (stdSimplex.vertex 0), fun t => PreconnectedSpace.constant inferInstance hg⟩
      refine ⟨y, (TopCat.toSSetObjEquivSet _ s).injective (ContinuousMap.ext fun t => (hy t).symm)⟩
  exact NatIso.isIso_of_isIso_app _

variable (R : Type) [CommRing R]

/-- **The discrete-to-topological bar comparison is the singular bar map**: for a discrete group `G` and a continuous
homomorphism `φ : G → G'`, if `B_sing φ` is an `R`-chain quasi-isomorphism, so is the map
`B G → diag Sing B G'` (labels by `φ`, then constant singular simplices). -/
theorem chainQI_discBar_of_barMap [DiscreteTopology G] (φ : G →* G') (hφ : Continuous φ)
    (h : StableAdams.ArithmeticFractureSquare.Bar.ChainQI R (barMap (cgwhHom φ hφ))) :
    StableAdams.ArithmeticFractureSquare.Bar.ChainQI R ((trivTopCoord φ hφ).Ψ.ptDiagHom ≫ csA (trivTopAct G')) := by
  have e1 : (trivTopCoord φ hφ).Ψ.ptDiagHom ≫ csA (trivTopAct G') =
      csA (trivTopAct G) ≫ diagSingMap (trivTopCoord φ hφ).topDiagHom := rfl
  have e2 : diagSingMap (trivTopCoord φ hφ).topDiagHom =
      inv (bsingHom G) ≫ barMap (cgwhHom φ hφ) ≫ bsingHom G' := by
    rw [bsingHom_natural, IsIso.inv_hom_id_assoc]
  rw [e1, e2]
  exact StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)
    (StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)
      (StableAdams.ArithmeticFractureSquare.Bar.chainQI_comp R h (StableAdams.ArithmeticFractureSquare.Bar.chainQI_of_isIso R _)))

end StableAdams.ArithmeticFractureSquare.PointNerve
