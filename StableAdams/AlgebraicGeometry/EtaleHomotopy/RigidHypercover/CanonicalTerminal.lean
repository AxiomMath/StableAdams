module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.MapIntoStage
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.MapOver
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The canonical pointed rigid hypercovering is terminal over every base map

For a locally noetherian `X`, let `canonical X = RigidExistence.rigidHypercover Ω X`, the pointed
rigid hypercovering built from canonical rigid covers (connected components) of the matching
objects. For every map `g : Z ⟶ X` and every pointed rigid hypercovering `T` of `Z` there is a
(unique) rigid map over `g` from `T` to `canonical X` (`RigidHypercover.exists_mapOver_canonical`).

* `MapOver.ofTower`: a coherent family of maps of truncations over `g` sending marks to marks is a
  rigid map over `g`.
* `homOverCanonical`: every rigid cover maps over any `F` to the canonical rigid cover.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidInto

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω] {X Z : Scheme.{u}}

/-- **Every rigid cover maps to the canonical rigid cover** over any `F : B ⟶ B'`. -/
def homOverCanonical {B B' : Scheme.{u}} [IsLocallyNoetherian B'] (F : B ⟶ B')
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A (StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical (Ω := Ω)) where
  a x := StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift (𝟙 B') (x ≫ F) (x ≫ F) (Category.comp_id _)
    ((A.nbhd x).p ≫ F) (A.nbhd x).u (by rw [StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac_assoc])
  w x := by
    rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι_p, StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc,
      Category.comp_id]
  pt x := StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _

/-- A coherent family of maps of truncations over `g`, sending marks to marks, is a rigid map
over `g`. -/
def RigidHypercover.MapOver.ofTower {g : Z ⟶ X} {T : RigidHypercover Ω Z}
    {R : RigidHypercover Ω X}
    (χ : ∀ n, (SimplicialObject.truncation n).obj (Tg g T) ⟶ (SimplicialObject.truncation n).obj R.W)
    (hχ : ∀ n, (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (χ (n + 1)) =
      χ n)
    (hm : ∀ (j : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left), (T.decomp j).IsMark t →
      (R.decomp j).IsMark (t ≫ ((χ j).app (op ⟨⦋j⦌, le_rfl⟩)).left)) :
    RigidHypercover.MapOver g T R where
  ψ := Functor.whiskerRight (towerHom χ hχ) (Over.forget X)
  hover n := Over.w ((towerHom χ hχ).app n)
  marks j t ht := hm j t ht

variable [IsLocallyNoetherian X] {g : Z ⟶ X} {T : RigidHypercover Ω Z} (hT : T.Pointed)

namespace RigidTerminal

open RigidExistence

/-- The base component. -/
def f₀ : ((SimplicialObject.truncation 0).obj (Tg g T)).obj (op ⟨⦋0⦌, le_rfl⟩) ⟶
    Over.mk (StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X).totalMap :=
  Over.homMk ((T.e₀.hom : (T.W.obj (op ⦋0⦌)).left ⟶ T.A₀.total) ≫ (homOverCanonical g T.A₀).total) (by
    exact (Category.assoc _ _ _).trans ((congrArg (T.e₀.hom ≫ ·)
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) T.w₀))))

/-- The base co-stage into the canonical base stage. -/
def base₀ : CoStage g T (S₀ Ω X) where
  χ :=
    { app := fun x => eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj (Tg g T)).obj y)
        (RigidCofiltered.zero_obj x)) ≫ f₀
      naturality := fun x y f => by
        obtain rfl := RigidCofiltered.zero_obj x
        obtain rfl := RigidCofiltered.zero_obj y
        have : f = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
        subst this
        simp }
  marks j hj t ht := by
    obtain rfl : j = 0 := by omega
    obtain ⟨x, rfl⟩ := ht
    refine ⟨x ≫ g, ?_⟩
    change ((markA T.A₀ x ≫ T.e₀.inv) ≫ (𝟙 _ ≫ (f₀ (g := g) (T := T))).left) = _
    rw [Category.id_comp]
    change (markA T.A₀ x ≫ T.e₀.inv) ≫ T.e₀.hom ≫ (homOverCanonical g T.A₀).total = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (RigidRefine.markA_total _ (x : Spec (.of Ω) ⟶ Z)).trans
      (by
        simp [Decomp.mark, Stage.decomp, Decomp.ofCover, CovData.decomp, S₀, markA]
        exact congrArg _ (Category.comp_id _).symm)

variable (g T) in
/-- The sequence of co-stages into the canonical tower. -/
def cseq : (n : ℕ) → CoStage g T (seq Ω X n).S :=
  Nat.rec (motive := fun n => CoStage g T (seq Ω X n).S) base₀ fun n C =>
    haveI := isLocallyNoetherian_M (seq Ω X n).S
    C.next (canLC (seq Ω X n).S) (seq Ω X n).hS hT (homOverCanonical _ _)

/-- The maps of truncations into the canonical hypercovering. -/
def cχ (n : ℕ) : (SimplicialObject.truncation n).obj (Tg g T) ⟶
    (SimplicialObject.truncation n).obj (K Ω X) :=
  (cseq g T hT n).χ ≫ eqToHom (pK Ω X n)

lemma cχ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (cχ (g := g) hT (n + 1)) =
      cχ (g := g) hT n := by
  rw [cχ, cχ, Functor.map_comp, eqToHom_map]
  erw [trunc_χnext _ _ _ hT]
  erw [Category.assoc, eqToHom_trans]
  rfl

lemma cχ_marks (j : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left) (ht : (T.decomp j).IsMark t) :
    ((rigidHypercover Ω X).decomp j).IsMark (t ≫ ((cχ (g := g) hT j).app (op ⟨⦋j⦌, le_rfl⟩)).left) := by
  rw [rigidHypercover_decomp]
  change ((sK Ω X j).decomp j le_rfl).IsMark _
  unfold sK
  refine (Stage.isMark_transport (pK Ω X j) (seq Ω X j).S j le_rfl _).2 ?_
  have key : ∀ {A B : Scheme.{u}} (a : A = B) (b : B = A), eqToHom a ≫ eqToHom b = 𝟙 A :=
    fun a b => by subst a; simp
  rw [cχ, NatTrans.comp_app, eqToHom_app]
  simp only [Over.comp_left, Over.eqToHom_left]
  erw [Category.assoc, Category.assoc, key, Category.comp_id]
  exact (cseq g T hT j).marks j le_rfl t ht

end RigidTerminal

include hT in
variable (g) in
/-- **Terminality of the canonical pointed rigid hypercovering**: every pointed rigid
hypercovering of `Z` has a rigid map over `g : Z ⟶ X` to `RigidExistence.rigidHypercover Ω X`. -/
theorem RigidHypercover.exists_mapOver_canonical :
    Nonempty (RigidHypercover.MapOver g T (RigidExistence.rigidHypercover Ω X)) :=
  ⟨RigidHypercover.MapOver.ofTower (RigidTerminal.cχ (g := g) hT) (RigidTerminal.cχ_coherent hT)
    (RigidTerminal.cχ_marks hT)⟩

end StableAdams.EtaleHomotopyType
