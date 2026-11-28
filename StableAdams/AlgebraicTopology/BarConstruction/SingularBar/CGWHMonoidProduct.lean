module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ActionNerve
public import Mathlib.AlgebraicTopology.SingularSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.BisimplicialDiagonal
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.ContinuousFunctionalCalculus
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification

@[expose] public section

/-!
# Singular bars of CGWH monoids

A CGWH monoid (in particular a CGWH group) `H` is the one-object internal category
`* ⋊ H` (`CGWHMon.cat`), with `N_n ≅ * ×ₖ Hⁿ`; `B_sing H` is its singular bar (`BsingMon`). A
continuous homomorphism induces an internal functor and hence the actual bar map (`barMap`),
compatibly with composition (`barMap_comp`).
-/

open CategoryTheory Limits Opposite StableAdams.SectionedFibrationClassification TopologicalSpace

open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Singular bars of internal categories -/

/-- The bisimplicial set `Sing (N_• C)` (outer index the nerve degree). -/
def singNerve (A : ContArrowCat.{u}) : SimplicialObject SSet.{u} :=
  A.internalNerve ⋙ TopCat.toSSet

/-- **The singular bar** `B_sing C = diag (Sing (N_• C))`. -/
def Bsing (A : ContArrowCat.{u}) : SSet.{u} := SimplicialFiltration.diagFunctor.obj (singNerve A)

/-- The map of singular bars induced by a continuous internal functor. -/
def BsingMap {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B) : Bsing A ⟶ Bsing B :=
  SimplicialFiltration.diagFunctor.map (Functor.whiskerRight Φ.nerveMap TopCat.toSSet)

/-- An `n`-simplex of `B_sing C` is a continuous `n`-simplex of `N_n C`. -/
def bsimp {A : ContArrowCat.{u}} {n : SimplexCategoryᵒᵖ} (x : (Bsing A).obj n) :
    SimplexCategory.toTop.{u}.obj n.unop ⟶ TopCat.of (A.Level n.unop.len) := x.down

theorem bsing_ext {A : ContArrowCat.{u}} {n : SimplexCategoryᵒᵖ} {x y : (Bsing A).obj n}
    (h : ∀ t, bsimp x t = bsimp y t) : x = y :=
  ULift.ext (ConcreteCategory.hom_ext (bsimp x) (bsimp y) h)

/-- The bar map acts on simplices by postcomposition with the level map. -/
theorem bsimp_BsingMap {A B : ContArrowCat.{u}} (Φ : ContArrowFunctor A B)
    {n : SimplexCategoryᵒᵖ} (x : (Bsing A).obj n) (t : SimplexCategory.toTop.{u}.obj n.unop) :
    bsimp ((BsingMap Φ).app n x) t = Φ.levelMap n.unop.len (bsimp x t) := rfl

/-! ### CGWH monoids -/

/-- A CGWH monoid: a monoid whose space is compactly generated weak Hausdorff and whose
multiplication is continuous on the `k`-product (the conventions of `ContRightAction`). -/
structure CGWHMon where
  /-- the carrier -/
  G : Type u
  [top : TopologicalSpace G]
  [mon : Monoid G]
  cg : UCompactlyGeneratedSpace.{u} G
  wh : IsWeakHausdorff G
  continuous_mul : KContinuous₂ (fun g h : G => g * h)

attribute [instance] CGWHMon.top CGWHMon.mon

namespace CGWHMon

variable (H : CGWHMon.{u})

/-- The terminal right `H`-space. -/
def action : ContRightAction PUnit.{u + 1} H.G where
  act _ _ := PUnit.unit
  act_one _ := rfl
  act_mul _ _ _ := rfl
  cgX := inferInstance
  cgG := H.cg
  whX := fun K f => by
    rcases isEmpty_or_nonempty K with hK | ⟨⟨k⟩⟩
    · rw [Set.range_eq_empty]; exact isClosed_empty
    · rw [show Set.range f = Set.univ from Set.eq_univ_of_forall fun _ => ⟨k, rfl⟩]
      exact isClosed_univ
  whG := H.wh
  continuous_mul := H.continuous_mul
  continuous_act := continuous_const

/-- The one-object internal category `* ⋊ H`. -/
abbrev cat : ContArrowCat.{u} := H.action.actionCat

/-- Continuous monoid homomorphisms. -/
structure Hom (H H' : CGWHMon.{u}) where
  /-- the homomorphism -/
  toHom : H.G →* H'.G
  cont : Continuous toHom

variable {H} {H' H'' : CGWHMon.{u}}

/-- Composition of homomorphisms. -/
def Hom.comp (f : Hom H H') (g : Hom H' H'') : Hom H H'' :=
  ⟨g.toHom.comp f.toHom, g.cont.comp f.cont⟩

/-- The internal functor `* ⋊ H ⟶ * ⋊ H'` of a homomorphism. -/
def Hom.functor (f : Hom H H') : ContArrowFunctor H.cat H'.cat where
  obMap := _root_.id
  morMap p := show PUnit.{u + 1} × H'.G from ((show PUnit.{u + 1} × H.G from p).1,
    f.toHom (show PUnit.{u + 1} × H.G from p).2)
  continuous_obMap := continuous_id
  continuous_morMap := by
    have := H.action.cgG
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (PUnit.{u + 1} × H.G))
      (PUnit.{u + 1} × H'.G) _).1 ?_
    exact (continuous_fst.comp continuous_kspace_val).prodMk
      (f.cont.comp (continuous_snd.comp continuous_kspace_val))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident a := by
    change ((a, f.toHom 1) : PUnit.{u + 1} × H'.G) = (a, 1)
    rw [map_one]; rfl
  morMap_comp p q _ := by
    change (((show PUnit.{u + 1} × H.G from p).1,
      f.toHom ((show PUnit.{u + 1} × H.G from p).2 * (show PUnit.{u + 1} × H.G from q).2)) :
        PUnit.{u + 1} × H'.G) = (_, f.toHom _ * f.toHom _)
    rw [map_mul]

/-! ### Strings of `* ⋊ H` are determined by their labels -/

theorem level_ext {n : ℕ} {F F' : H.cat.Level n}
    (h : ∀ k, (H.action.ofLevel F).2 k = (H.action.ofLevel F').2 k) : F = F' := by
  apply (H.action.levelHomeomorph n).injective
  exact Prod.ext (Subsingleton.elim _ _) (funext h)

theorem ofLevel_functor_levelMap (f : Hom H H') {n : ℕ} (F : H.cat.Level n) (k : Fin n) :
    (H'.action.ofLevel (f.functor.levelMap n F)).2 k = f.toHom ((H.action.ofLevel F).2 k) := rfl

end CGWHMon

/-- **The singular bar of a CGWH monoid**, `B_sing H = diag Sing N_•(* ⋊ H)`. -/
abbrev BsingMon (H : CGWHMon.{u}) : SSet.{u} := Bsing H.cat

/-- The actual bar map of a continuous homomorphism. -/
abbrev barMap {H H' : CGWHMon.{u}} (f : CGWHMon.Hom H H') : BsingMon H ⟶ BsingMon H' :=
  BsingMap f.functor

theorem barMap_comp {H H' H'' : CGWHMon.{u}} (f : CGWHMon.Hom H H') (g : CGWHMon.Hom H' H'') :
    barMap (f.comp g) = barMap f ≫ barMap g := by
  ext n x : 4
  exact bsing_ext fun t => CGWHMon.level_ext fun k => rfl

variable {ι : Type} [Finite ι]

/-- The standard topological simplices are compactly generated. -/
instance (n : SimplexCategory) : UCompactlyGeneratedSpace.{u} (SimplexCategory.toTop.{u}.obj n) :=
  have : FirstCountableTopology (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.len + 1)))) :=
    ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).comp
      Homeomorph.ulift.isEmbedding).firstCountableTopology
  inferInstanceAs (CompactlyGeneratedSpace (ULift.{u} (Convexity.StdSimplex ℝ (Fin (n.len + 1)))))

end StableAdams.ArithmeticFractureSquare.Bar
