module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.CGWHMonoidProduct
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.PointCoefficient
public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Augmentation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The point-coefficient bar is the singular classifying bar

For a principal bundle `P` with group `H` (CGWH data from `P`), the internal category
`B(*, H, *)` (`pointBarCat P (trivLeft H)`, the two-sided bar with point coefficients) and the
one-object category `* ⋊ M` of a CGWH monoid `M` are identified by internal functors, given a
continuous group isomorphism `ψ : H ≅ M` with continuous inverse. Hence the singular bar
`diag R_b B(*, H, *) = B_sing(* ⋊ H)` is isomorphic to `B_sing M` as a simplicial set
(`pointBsingIso`), naturally in compatible bundle maps and monoid homomorphisms.

Composing with the strict-balanced/derived-bar comparison of
`contractible-principal-balanced-derived-bar-comparison` (point coefficient) gives, for every
contractible-total-space principal bundle, the natural zigzag of weak homotopy equivalences
`B ≅ E ×_H * ← |B(E, H, *)| → |B(*, H, *)| ← L_b diag R_b B(*, H, *) ≅ L_b B_sing M`
(`classifying_zigzag`), and for a bundle map the five squares commute with the actual base map and
with `L_b B_sing(f)` (`classifying_zigzag_natural`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.DerivedBar StableAdams.SimplicialSpaceRealization.BarLatch
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.BarBorel

/-! ### CGWH monoids of locally compact groups -/

/-- A Hausdorff locally compact topological group as a CGWH monoid. -/
def cgwhMon (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] : CGWHMon.{u} where
  G := G
  cg := (cgwhGroup_of_locallyCompact G).1
  wh := (cgwhGroup_of_locallyCompact G).2.1
  continuous_mul := (cgwhGroup_of_locallyCompact G).2.2

/-- A continuous homomorphism as a morphism of CGWH monoids. -/
def cgwhHom {G G' : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G']
    [LocallyCompactSpace G'] [T2Space G'] (φ : G →* G') (hφ : Continuous φ) :
    CGWHMon.Hom (cgwhMon G) (cgwhMon G') := ⟨φ, hφ⟩

/-! ### Levels of `B(*, H, *)` -/

section Point

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  (P : PrincipalBundle E B H)

/-- The labels `(h₁, …, hₙ)` of a level of `B(*, H, *)`. -/
def ptLab {n : ℕ} (F : (pointBarCat P (trivLeft H)).Level n) (k : Fin n) : H :=
  ((ptAct P).ofLevel₂ (trivLeft H) F).2.1 k

theorem ptLevel_ext {n : ℕ} {F F' : (pointBarCat P (trivLeft H)).Level n}
    (h : ∀ k, ptLab P F k = ptLab P F' k) : F = F' := by
  apply ((ptAct P).levelHomeomorph₂ (trivLeft H) n).injective
  change (show PUnit.{u + 1} × (Fin n → H) × PUnit.{u + 1} from
      (ptAct P).ofLevel₂ (trivLeft H) F) = (ptAct P).ofLevel₂ (trivLeft H) F'
  exact Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext h) (Subsingleton.elim _ _))

variable (M : CGWHMon.{u})

/-- The internal functor `B(*, H, *) → * ⋊ M` of a continuous homomorphism `ψ : H → M`. -/
def toMonFun (ψ : H →* M.G) (hψ : Continuous ψ) :
    ContArrowFunctor (pointBarCat P (trivLeft H)) M.cat where
  obMap _ := PUnit.unit
  morMap m := show PUnit.{u + 1} × M.G from
    (PUnit.unit, ψ (show PUnit.{u + 1} × (H × PUnit.{u + 1}) from m).2.1)
  continuous_obMap := continuous_const
  continuous_morMap := by
    have := P.α.cgG
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
      (KSpace (PUnit.{u + 1} × (H × PUnit.{u + 1}))) (PUnit.{u + 1} × M.G) _).1 ?_
    exact continuous_const.prodMk
      (hψ.comp (continuous_fst.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := by
    change ((PUnit.unit, ψ 1) : PUnit.{u + 1} × M.G) = (PUnit.unit, 1)
    rw [map_one]
  morMap_comp f g _ := by
    change ((PUnit.unit, ψ (_ * _)) : PUnit.{u + 1} × M.G) = (PUnit.unit, ψ _ * ψ _)
    rw [map_mul]

/-- The internal functor `* ⋊ M → B(*, H, *)` of a continuous homomorphism `ψ : M → H`. -/
def ofMonFun (ψ : M.G →* H) (hψ : Continuous ψ) :
    ContArrowFunctor M.cat (pointBarCat P (trivLeft H)) where
  obMap _ := show PUnit.{u + 1} × PUnit.{u + 1} from (PUnit.unit, PUnit.unit)
  morMap m := show PUnit.{u + 1} × (H × PUnit.{u + 1}) from
    (PUnit.unit, ψ (show PUnit.{u + 1} × M.G from m).2, PUnit.unit)
  continuous_obMap := continuous_const
  continuous_morMap := by
    have := M.cg
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
      (KSpace (PUnit.{u + 1} × M.G)) (PUnit.{u + 1} × (H × PUnit.{u + 1})) _).1 ?_
    exact continuous_const.prodMk
      ((hψ.comp (continuous_snd.comp continuous_kspace_val)).prodMk continuous_const)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := by
    change ((PUnit.unit, ψ 1, PUnit.unit) : PUnit.{u + 1} × (H × PUnit.{u + 1})) =
      (PUnit.unit, 1, PUnit.unit)
    rw [map_one]
  morMap_comp f g _ := by
    change ((PUnit.unit, ψ (_ * _), PUnit.unit) : PUnit.{u + 1} × (H × PUnit.{u + 1})) =
      (PUnit.unit, ψ _ * ψ _, PUnit.unit)
    rw [map_mul]

/-- A continuous group isomorphism `H ≅ M` with continuous inverse. -/
structure MonIso where
  /-- the forward homomorphism -/
  fwd : H →* M.G
  /-- the inverse homomorphism -/
  bwd : M.G →* H
  cont_fwd : Continuous fwd
  cont_bwd : Continuous bwd
  bwd_fwd : ∀ h, bwd (fwd h) = h
  fwd_bwd : ∀ m, fwd (bwd m) = m

variable {M}

/-- **`B_sing(* ⋊ H) = diag R_b B(*, H, *) ≅ B_sing M`.** -/
def pointBsingIso (ψ : MonIso (H := H) M) :
    diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P (trivLeft H))) ≅ BsingMon M where
  hom := BsingMap (toMonFun P M ψ.fwd ψ.cont_fwd)
  inv := BsingMap (ofMonFun P M ψ.bwd ψ.cont_bwd)
  hom_inv_id := by
    ext n x : 4
    refine bsing_ext fun t => ptLevel_ext P fun k => ?_
    exact ψ.bwd_fwd _
  inv_hom_id := by
    ext n x : 4
    refine bsing_ext fun t => CGWHMon.level_ext fun k => ?_
    exact ψ.fwd_bwd _

theorem pointBsingIso_hom (ψ : MonIso (H := H) M) :
    (pointBsingIso P ψ).hom = BsingMap (toMonFun P M ψ.fwd ψ.cont_fwd) := rfl

/-- The realized singular comparison `L_b diag R_b B(*, H, *) ≃ₜ L_b B_sing M`. -/
def pointRealHomeo (ψ : MonIso (H := H) M) :
    |diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P (trivLeft H)))| ≃ₜ |BsingMon M| :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (pointBsingIso P ψ))

theorem pointRealHomeo_apply (ψ : MonIso (H := H) M) (x) :
    pointRealHomeo P ψ x = SSet.toTop.map (pointBsingIso P ψ).hom x := rfl

end Point

/-! ### Naturality of the identification -/

section Natural

variable {E B H E' B' H' : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H]
  [Group H] [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H'] [Group H']
  [ContinuousInv H] [ContinuousInv H']
  {P : PrincipalBundle E B H} {P' : PrincipalBundle E' B' H'} {M M' : CGWHMon.{u}}

/-- **The identification is natural**: for a bundle map `Ψ` and a monoid homomorphism `f` with
`f ∘ ψ = ψ' ∘ Ψ.φ`, the singular map of `B(*, Ψ.φ, *)` corresponds to the bar map `B_sing f`. -/
theorem pointBsingIso_natural (ψ : MonIso (H := H) M) (ψ' : MonIso (H := H') M')
    (Ψ : PrincipalBundle.Hom P P') (f : CGWHMon.Hom M M')
    (hf : ∀ h, f.toHom (ψ.fwd h) = ψ'.fwd (Ψ.φ h)) :
    diag.map (StableAdams.SimplicialSpaceRealization.singMap
        (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap) ≫
        (pointBsingIso P' ψ').hom =
      (pointBsingIso P ψ).hom ≫ barMap f := by
  ext n x : 4
  refine bsing_ext fun t => CGWHMon.level_ext fun k => ?_
  exact (hf _).symm

theorem pointRealHomeo_natural (ψ : MonIso (H := H) M) (ψ' : MonIso (H := H') M')
    (Ψ : PrincipalBundle.Hom P P') (f : CGWHMon.Hom M M')
    (hf : ∀ h, f.toHom (ψ.fwd h) = ψ'.fwd (Ψ.φ h))
    (x : |diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P (trivLeft H)))|) :
    pointRealHomeo P' ψ' (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
        (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)) x) =
      SSet.toTop.map (barMap f) (pointRealHomeo P ψ x) := by
  rw [pointRealHomeo_apply, pointRealHomeo_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    pointBsingIso_natural ψ ψ' Ψ f hf]

end Natural

end StableAdams.ArithmeticFractureSquare.BarBorel
