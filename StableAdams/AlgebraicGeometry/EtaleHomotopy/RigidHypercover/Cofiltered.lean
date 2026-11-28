module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CommonRefinement
public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.TowerHom
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.PosetModel
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed rigid hypercoverings form a cofiltered category

For a locally noetherian scheme `X`, the full subcategory `HRRₚ(X)` of `HRR(X)` on the pointed
rigid hypercoverings (degeneracies send marks to marks) is cofiltered:

* it is nonempty (`RigidHypercover.exists_pointed`);
* it is thin (`RigidHypercover.instSubsingletonHom`);
* any two objects `R`, `R'` have a common refinement `R''` (`RigidCofiltered.refinement`, with the
  maps `RigidCofiltered.toFst` and `RigidCofiltered.toSnd`).

`R''` is built degree by degree: in degree `0` the common refinement `A_R ∩ A_{R'}` of the rigid
covers of `X`; in degree `n + 1` the rigid product of the pullbacks of the rigid covers of the
matching objects of `R` and `R'` (`RigidRefine.refLC`). The maps to `R` and `R'` are extended
degreewise (`RigidRefine.StageHom.next`) and assembled with `towerHom`.

In degree `0`, `R''` is the common refinement `R.A₀ ∩ R'.A₀` of rigid covers of `X`, the rigid
product of [Fri82, Def. 4.2] over the identity of `X`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidRefine

namespace StableAdams.EtaleHomotopyType

namespace RigidCofiltered

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

section base

variable (A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X)

/-- The `0`-truncated object given by a rigid cover of `X`. -/
abbrev V₀A : SimplicialObject.Truncated (Over X) 0 :=
  (SimplicialObject.truncation 0).obj ((Functor.const _).obj (Over.mk A₀.totalMap))

/-- The base stage given by a rigid cover of `X`. -/
def S₀A : Stage Ω 0 (V₀A A₀) where
  c₀ := ⟨A₀, Iso.refl _, Category.id_comp _⟩
  c k hk := absurd hk (by omega)
  etale _ := inferInstanceAs (Etale A₀.totalMap)

lemma S₀A_pointed : (S₀A A₀).Pointed := by
  intro j b hj hb e _ t ht
  obtain rfl : j = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl := SimplexCategory.eq_id_of_epi e
  rw [tMap_id', Over.id_left, Category.comp_id]
  exact ht

lemma zero_obj (x : (SimplexCategory.Truncated 0)ᵒᵖ) : x = op ⟨⦋0⦌, le_rfl⟩ := by
  obtain ⟨⟨⟨k⟩, hk⟩⟩ := x
  obtain rfl : k = 0 := by
    change k ≤ 0 at hk
    omega
  rfl

variable {R : RigidHypercover Ω X} (h : A₀ ⟶ R.A₀)

/-- The degree-`0` component of the base map. -/
def base₀ : Over.mk A₀.totalMap ⟶ R.W.obj (op ⦋0⦌) :=
  Over.homMk (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom h ≫ R.e₀.inv) (by
    change _ = A₀.totalMap
    have : R.e₀.inv ≫ (R.W.obj (op ⦋0⦌)).hom = R.A₀.totalMap := by
      rw [← R.w₀, Iso.inv_hom_id_assoc]
    rw [Category.assoc, this, StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom_totalMap])

/-- The base map of `0`-truncated objects. -/
def baseHom : V₀A A₀ ⟶ (SimplicialObject.truncation 0).obj R.W where
  app x := base₀ A₀ h ≫ eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj
    R.W).obj y) (zero_obj x).symm)
  naturality x y f := by
    obtain rfl := zero_obj x
    obtain rfl := zero_obj y
    have : f = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    subst this
    simp

/-- The base stage map. -/
def baseStageHom : RigidRefine.StageHom (S₀A A₀) R where
  φ := baseHom A₀ h
  rigid₀ := ⟨StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.ofHom h, by
    have hb : (baseHom A₀ h).app (op ⟨⦋0⦌, le_rfl⟩) = base₀ A₀ h := by
      change base₀ A₀ h ≫ eqToHom rfl = _
      exact Category.comp_id _
    refine Eq.trans ?_ (SimplicialRigidCover.total_ofHom h).symm
    erw [hb]
    change 𝟙 _ ≫ (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom h ≫ R.e₀.inv) ≫ R.e₀.hom = _
    rw [Category.id_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
  rigid k hk := absurd hk (by omega)

end base

variable (R R' : RigidHypercover Ω X)

/-- A pointed stage with stage maps to `R` and `R'`. -/
structure RStage (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over X) n
  /-- The stage. -/
  S : Stage Ω n V
  hS : S.Pointed
  /-- The stage map to `R`. -/
  H : RigidRefine.StageHom S R
  /-- The stage map to `R'`. -/
  H' : RigidRefine.StageHom S R'

variable [IsLocallyNoetherian X] {R R'} (hR : R.Pointed) (hR' : R'.Pointed)

/-- The rigid product lifting cover of a stage. -/
abbrev RStage.L {n : ℕ} (P : RStage R R' n) : LiftCover P.S := refLC P.H P.H' hR hR'

/-- The one-step extension of a refinement stage. -/
def RStage.next {n : ℕ} (P : RStage R R' n) : RStage R R' (n + 1) :=
  ⟨Zext (P.L hR hR') P.hS, Snext _ P.hS, Snext_pointed _ P.hS,
    P.H.next (P.L hR hR') (refFst P.H P.H' hR hR') P.hS hR,
    P.H'.next (P.L hR hR') (refSnd P.H P.H' hR hR') P.hS hR'⟩

variable (R R') in
/-- The base refinement stage: the common refinement of the degree-`0` covers. -/
def base : RStage R R' 0 :=
  ⟨V₀A (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter R.A₀ R'.A₀), S₀A _, S₀A_pointed _,
    baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst _ _),
    baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd _ _)⟩

/-- The sequence of refinement stages. -/
def rseq : (n : ℕ) → RStage R R' n :=
  Nat.rec (motive := fun n => RStage R R' n) (base R R') fun _ P => P.next hR hR'

/-- The tower of the refinement. -/
def tower : SimplicialObject.TruncatedTower (Over X) where
  level n := (rseq hR hR' n).V
  trunc_level_succ n := trunc_Zext _ (rseq hR hR' n).hS

/-- The assembled simplicial object of the refinement. -/
abbrev K : SimplicialObject (Over X) := (tower hR hR').assemble

lemma pK (n : ℕ) : (rseq hR hR' n).V = (SimplicialObject.truncation n).obj (K hR hR') :=
  ((tower hR hR').truncation_obj_assemble n).symm

/-- The stages of the truncations of the refinement. -/
def sK (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (K hR hR')) :=
  pK hR hR' n ▸ (rseq hR hR' n).S

lemma sK_pointed (n : ℕ) : (sK hR hR' n).Pointed := by
  unfold sK
  exact (Stage.pointed_transport (pK hR hR' n) _).2 (rseq hR hR' n).hS

lemma sK_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK hR hR' (n + 1)).decomp b (by omega) = (sK hR hR' n).decomp b hb := by
  unfold sK
  exact RigidExistence.decomp_next ((rseq hR hR' n).L hR hR') (rseq hR hR' n).hS
    (pK hR hR' (n + 1)) (pK hR hR' n) b hb

lemma sK_decomp (n b : ℕ) (hb : b ≤ n) :
    (sK hR hR' n).decomp b hb = (sK hR hR' b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [sK_succ_decomp hR hR' m b hbm, ih]

/-- The stage maps of the truncations of the refinement to `R`. -/
def hK (n : ℕ) : RigidRefine.StageHom (sK hR hR' n) R :=
  (rseq hR hR' n).H.transport (pK hR hR' n)

/-- The stage maps of the truncations of the refinement to `R'`. -/
def hK' (n : ℕ) : RigidRefine.StageHom (sK hR hR' n) R' :=
  (rseq hR hR' n).H'.transport (pK hR hR' n)

lemma hK_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (hK hR hR' (n + 1)).φ =
      (hK hR hR' n).φ := by
  rw [hK, hK, StageHom.transport_φ, StageHom.transport_φ, Functor.map_comp, eqToHom_map]
  erw [trunc_φnext _ _ _ _ hR]
  rw [StageHom.transport_φ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

lemma hK'_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (hK' hR hR' (n + 1)).φ =
      (hK' hR hR' n).φ := by
  rw [hK', hK', StageHom.transport_φ, StageHom.transport_φ, Functor.map_comp, eqToHom_map]
  erw [trunc_φnext _ _ _ _ hR']
  rw [StageHom.transport_φ]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

/-- **The common refinement.** -/
def refinement : RigidHypercover Ω X where
  W := K hR hR'
  A₀ := (sK hR hR' 0).c₀.A
  e₀ := (sK hR hR' 0).c₀.e
  w₀ := (sK hR hR' 0).c₀.w
  A n := ((sK hR hR' (n + 1)).c n le_rfl).A
  e n := ((sK hR hR' (n + 1)).c n le_rfl).e
  w n := ((sK hR hR' (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (K hR hR')))

lemma refinement_decomp (j : ℕ) :
    (refinement hR hR').decomp j = (sK hR hR' j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma refinement_pointed : (refinement hR hR').Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [refinement_decomp, ← sK_decomp hR hR' j b hbj] at ht
  rw [refinement_decomp]
  exact sK_pointed hR hR' j j b le_rfl hbj e he t ht

/-- A coherent tower of stage maps gives a morphism of rigid hypercoverings. -/
def homOfTower {T : RigidHypercover Ω X}
    (G : ∀ n, RigidRefine.StageHom (sK hR hR' n) T)
    (hG : ∀ n, (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (G (n + 1)).φ =
      (G n).φ) :
    (refinement hR hR') ⟶ T :=
  let f : K hR hR' ⟶ T.W := towerHom (fun n => (G n).φ) hG
  have hf : ∀ n, (SimplicialObject.truncation n).map f = (G n).φ :=
    truncation_map_towerHom (fun n => (G n).φ) hG
  have hbase : ∀ n, ((((SimplicialObject.cosk n).map f).app (op ⦋n + 1⦌)).left) =
      ((coskMap ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map
        (G (n + 1)).φ)).app (op ⦋n + 1⦌)).left := fun n => by
    change ((coskMap ((SimplicialObject.truncation n).map f)).app (op ⦋n + 1⦌)).left = _
    rw [hf, hG]
    rfl
  { f := f
    h₀ := (G 0).rigid₀.choose
    hw₀ := (G 0).rigid₀.choose_spec
    h n := ((G (n + 1)).rigid n le_rfl).choose.congr (hbase n).symm
    hw n := ((G (n + 1)).rigid n le_rfl).choose_spec.trans
      (RigidCover.total_eq_of_eq (hbase n).symm _ _) }

/-- The map from the common refinement to `R`. -/
def toFst : refinement hR hR' ⟶ R := homOfTower hR hR' (hK hR hR') (hK_coherent hR hR')

/-- The map from the common refinement to `R'`. -/
def toSnd : refinement hR hR' ⟶ R' := homOfTower hR hR' (hK' hR hR') (hK'_coherent hR hR')

end RigidCofiltered

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

variable (Ω X) in
/-- **`HRRₚ(X)`**: the pointed rigid hypercoverings, a full subcategory of `HRR(X)`. -/
abbrev PointedRigidHypercover : Type (u + 1) :=
  ObjectProperty.FullSubcategory (fun R : RigidHypercover Ω X => R.Pointed)

/-- `HRR(X)` is thin. -/
instance RigidHypercover.subsingleton_hom (R R' : RigidHypercover Ω X) : Subsingleton (R ⟶ R') :=
  inferInstanceAs (Subsingleton (RigidHypercover.Hom R R'))

instance (R R' : PointedRigidHypercover Ω X) : Subsingleton (R ⟶ R') :=
  ⟨fun _ _ => ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

/-- **`HRRₚ(X)` is cofiltered** for every locally noetherian scheme `X`. -/
instance PointedRigidHypercover.isCofiltered [IsLocallyNoetherian X] :
    IsCofiltered (PointedRigidHypercover Ω X) where
  cone_objs R R' :=
    ⟨⟨RigidCofiltered.refinement R.property R'.property,
      RigidCofiltered.refinement_pointed R.property R'.property⟩,
      ObjectProperty.homMk (RigidCofiltered.toFst R.property R'.property),
      ObjectProperty.homMk (RigidCofiltered.toSnd R.property R'.property), trivial⟩
  cone_maps _ _ _ _ := ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
  nonempty := ⟨⟨_, (RigidHypercover.exists_pointed Ω X).choose_spec⟩⟩

variable (Ω X) in
/-- The rigid hypercovering type on `HRRₚ(X)`: `R ↦ π₀(W_•)`. -/
noncomputable abbrev PointedRigidHypercover.hyperType : PointedRigidHypercover Ω X ⥤ SSet.{u} :=
  ObjectProperty.ι _ ⋙ RigidHypercover.hyperType Ω X

variable (Ω X) in
/-- The homotopy-limit étale type over the cofiltered category `HRRₚ(X)`:
`holim_{HRRₚ(X)} (π₀ W ⋙ C) : SSet.{u+1}`. -/
noncomputable abbrev PointedRigidHypercover.hyperEtC (C : SSet.{u} ⥤ SSet.{u}) : SSet.{u + 1} :=
  (HoLim.holim (PointedRigidHypercover Ω X)).obj (PointedRigidHypercover.hyperType Ω X ⋙ C)

end StableAdams.EtaleHomotopyType
