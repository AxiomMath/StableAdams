module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.MapIntoStage
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.MapOver
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.CanonicalTerminal
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universal property of the common refinement over a base map

For pointed rigid hypercoverings `R`, `R'` of a locally noetherian `X`, the common refinement
`R ∧ R' = RigidCofiltered.refinement hR hR'` is a meet over every base map: for `g : Z ⟶ X` and a
pointed rigid hypercovering `T` of `Z`, rigid maps over `g` from `T` to `R` and to `R'` give a
rigid map over `g` from `T` to `R ∧ R'` (`RigidHypercover.exists_mapOver_refinement`; the binary
case of Isaksen, math/0106158, Prop. 6.14).

* `homOverInter`: the cover-level statement for `f₁^*A₁ ∩ f₂^*A₂`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep StableAdams.EtaleHomotopyType.RigidInto

namespace StableAdams.EtaleHomotopyType

variable {Ω : Type u} [Field Ω]

/-- **The universal property of `f₁^*A₁ ∩ f₂^*A₂`** over a base map. -/
def homOverInter {B B₀ T₁ T₂ : Scheme.{u}} [IsLocallyNoetherian B₀] (F : B ⟶ B₀) (f₁ : B₀ ⟶ T₁)
    (f₂ : B₀ ⟶ T₂) (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (A₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₁)
    (A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T₂) (h₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (F ≫ f₁) A A₁)
    (h₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (F ≫ f₂) A A₂) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover f₁ A₁)
        (StableAdams.AlgebraicPermutativeCategories.RigidCover.pullbackCover f₂ A₂)) where
  a x := interLift f₁ f₂ A₁ A₂ ((A.nbhd x).p ≫ F) (A.nbhd x).u (x ≫ F)
    (by rw [StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac_assoc])
    (h₁.a x ≫ A₁.transport (Category.assoc x F f₁).symm)
    (by rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.transport_p, h₁.w, Category.assoc])
    (by rw [← Category.assoc, h₁.pt, StableAdams.AlgebraicPermutativeCategories.RigidCover.u_transport])
    (h₂.a x ≫ A₂.transport (Category.assoc x F f₂).symm)
    (by rw [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.transport_p, h₂.w, Category.assoc])
    (by rw [← Category.assoc, h₂.pt, StableAdams.AlgebraicPermutativeCategories.RigidCover.u_transport])
  w x := interLift_p _ _ _ _ _ _ _ _ _ _ _ _ _ _
  pt x := interLift_pt _ _ _ _ _ _ _ _ _ _ _ _ _ _

variable {X Z : Scheme.{u}} {g : Z ⟶ X} {T : RigidHypercover Ω Z}

namespace RigidHypercover.MapOver

variable {R : RigidHypercover Ω X}

/-- A rigid map over `g` as a map of simplicial objects of `Sch/X`. -/
def toOverHom (φ : MapOver g T R) : Tg g T ⟶ R.W where
  app n := Over.homMk (φ.ψ.app n) (φ.hover n)
  naturality _ _ f := Over.OverMorphism.ext (φ.ψ.naturality f)

/-- The chosen cover map in degree `n + 1`. -/
def homOverS (φ : MapOver g T R) (n : ℕ) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (φ.Mψ n) (T.A n) (R.A n) :=
  (exists_homOverS φ n).choose

lemma homOverS_total (φ : MapOver g T R) (n : ℕ) :
    (φ.homOverS n).total = (T.e n).inv ≫ φ.ψ.app (op ⦋n + 1⦌) ≫ (R.e n).hom :=
  (exists_homOverS φ n).choose_spec

end RigidHypercover.MapOver

namespace RigidMeet

open RigidCofiltered RigidRefine

variable {R R' : RigidHypercover Ω X}

/-- The induced map of matching objects of a co-stage, followed by a stage map. -/
lemma MT_Mφ {n : ℕ} {V : SimplicialObject.Truncated (Over X) n} {S : Stage Ω n V}
    (C : CoStage g T S) (H : StageHom S R) (φ : RigidHypercover.MapOver g T R)
    (hC : C.χ ≫ H.φ = (SimplicialObject.truncation n).map φ.toOverHom) :
    C.MT ≫ RigidRefine.Mφ H = φ.Mψ n := by
  let s : Over X := Over.mk ((((SimplicialObject.cosk n).obj T.W).obj (op ⦋n + 1⦌)).hom ≫ g)
  let l : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (C.MT ≫ RigidRefine.Mφ H) (by
      change (C.MT ≫ RigidRefine.Mφ H) ≫ _ = _
      rw [Category.assoc]
      erw [Over.w ((coskMap H.φ).app (op ⦋n + 1⦌))]
      exact C.MT_hom)
  let r : s ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (φ.Mψ n) (φ.Mψ_hom n)
  have key : l = r := by
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun b hb β => ?_
    apply Over.OverMorphism.ext
    change (C.MT ≫ RigidRefine.Mφ H) ≫ (π _ hb β).left = φ.Mψ n ≫ (π _ hb β).left
    have h1 : RigidRefine.Mφ H ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (π V hb β).left ≫ (H.φ.app (op ⟨b, hb⟩)).left :=
      (Over.comp_left ..).symm.trans ((congrArg CommaMorphism.left (coskMap_π H.φ hb β)).trans
        (Over.comp_left ..))
    have h2 := C.MT_π hb β
    have h3 : C.χl hb ≫ (H.φ.app (op ⟨b, hb⟩)).left = φ.ψ.app (op b) :=
      (Over.comp_left ..).symm.trans (congrArg (fun z => (z.app (op ⟨b, hb⟩)).left) hC)
    have h4 : φ.Mψ n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (π ((SimplicialObject.truncation n).obj T.W) hb β).left ≫ φ.ψ.app (op b) :=
      Mf_π _ _ _ _ _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (C.MT ≫ ·) h1).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (H.φ.app (op ⟨b, hb⟩)).left) h2).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h3).trans h4.symm)
  exact congrArg CommaMorphism.left key
end RigidMeet

/-- **The universal property of `A₁ ∩ A₂`** over a base map. -/
def homOverInter₀ {B X' : Scheme.{u}} [IsLocallyNoetherian X'] (F : B ⟶ X')
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (A₁ A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X')
    (h₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₁) (h₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₂) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter A₁ A₂) where
  a z := StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift _ _ (z ≫ F) (by rw [pullback.lift_fst_assoc, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac])
    (pullback.lift (h₁.a z) (h₂.a z) (by rw [h₁.w, h₂.w])) (A.nbhd z).u (by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, h₁.pt]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, h₂.pt])
  w z := by
    rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι_p, StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc,
      pullback.lift_fst_assoc, h₁.w]
  pt z := StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _

lemma homOverInter₀_total_fst {B X' : Scheme.{u}} [IsLocallyNoetherian X'] (F : B ⟶ X')
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (A₁ A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X')
    (h₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₁) (h₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₂) :
    (homOverInter₀ F A A₁ A₂ h₁ h₂).total ≫
      StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst A₁ A₂) = h₁.total := by
  refine Sigma.hom_ext _ _ fun z => ?_
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total_assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalHom,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total, ← Category.assoc]
  congr 1
  dsimp only [homOverInter₀, StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst]
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc, pullback.lift_fst]

lemma homOverInter₀_total_snd {B X' : Scheme.{u}} [IsLocallyNoetherian X'] (F : B ⟶ X')
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B) (A₁ A₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X')
    (h₁ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₁) (h₂ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A₂) :
    (homOverInter₀ F A A₁ A₂ h₁ h₂).total ≫
      StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd A₁ A₂) = h₂.total := by
  refine Sigma.hom_ext _ _ fun z => ?_
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total_assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalHom,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total, ← Category.assoc]
  congr 1
  dsimp only [homOverInter₀, StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd]
  rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc, pullback.lift_snd]

namespace RigidMeet

open RigidCofiltered RigidRefine

variable [IsLocallyNoetherian X] {R R' : RigidHypercover Ω X} (hR : R.Pointed) (hR' : R'.Pointed)
  (hT : T.Pointed) (φR : RigidHypercover.MapOver g T R) (φR' : RigidHypercover.MapOver g T R')

/-- The chosen cover map in degree `0`. -/
def homOver₀ {R : RigidHypercover Ω X} (φ : RigidHypercover.MapOver g T R) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver g T.A₀ R.A₀ :=
  (RigidHypercover.MapOver.exists_homOver₀ φ).choose

lemma homOver₀_total {R : RigidHypercover Ω X} (φ : RigidHypercover.MapOver g T R) :
    (homOver₀ φ).total = T.e₀.inv ≫ φ.ψ.app (op ⦋0⦌) ≫ R.e₀.hom :=
  (RigidHypercover.MapOver.exists_homOver₀ φ).choose_spec

/-- The base cover map into `R.A₀ ∩ R'.A₀`. -/
abbrev hI₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver g T.A₀ (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter R.A₀ R'.A₀) :=
  homOverInter₀ g T.A₀ R.A₀ R'.A₀ (homOver₀ φR) (homOver₀ φR')

/-- The base component. -/
def f₀ : ((SimplicialObject.truncation 0).obj (Tg g T)).obj (op ⟨⦋0⦌, le_rfl⟩) ⟶
    Over.mk (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter R.A₀ R'.A₀).totalMap :=
  Over.homMk ((T.e₀.hom : (T.W.obj (op ⦋0⦌)).left ⟶ T.A₀.total) ≫ (hI₀ φR φR').total) (by
    exact (Category.assoc _ _ _).trans ((congrArg (T.e₀.hom ≫ ·)
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver.total_totalMap _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) T.w₀))))

/-- The base co-stage. -/
def base₀ : CoStage g T (S₀A (StableAdams.AlgebraicPermutativeCategories.RigidCover.inter R.A₀ R'.A₀)) where
  χ :=
    { app := fun x => eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj (Tg g T)).obj y)
        (zero_obj x)) ≫ f₀ φR φR'
      naturality := fun x y f => by
        obtain rfl := zero_obj x
        obtain rfl := zero_obj y
        have : f = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
        subst this
        simp }
  marks j hj t ht := by
    obtain rfl : j = 0 := by omega
    obtain ⟨x, rfl⟩ := ht
    refine ⟨x ≫ g, ?_⟩
    change ((markA T.A₀ x ≫ T.e₀.inv) ≫ (𝟙 _ ≫ (f₀ φR φR')).left) = _
    rw [Category.id_comp]
    change (markA T.A₀ x ≫ T.e₀.inv) ≫ T.e₀.hom ≫ (hI₀ φR φR').total = _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact (RigidRefine.markA_total _ (x : Spec (.of Ω) ⟶ Z)).trans
      (by
        simp [Decomp.mark, Stage.decomp, Decomp.ofCover, CovData.decomp, S₀A, markA]
        exact congrArg _ (Category.comp_id _).symm)

lemma base₀_inv : (base₀ φR φR').χ ≫ (baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst R.A₀ R'.A₀)).φ =
    (SimplicialObject.truncation 0).map φR.toOverHom := by
  apply NatTrans.ext
  funext x
  obtain rfl := zero_obj x
  rw [NatTrans.comp_app]
  have e1 : (base₀ φR φR').χ.app (op ⟨⦋0⦌, le_rfl⟩) = f₀ φR φR' := by
    simp only [base₀, eqToHom_refl]
    exact Category.id_comp _
  have e2 : (baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst R.A₀ R'.A₀)).φ.app (op ⟨⦋0⦌, le_rfl⟩) =
      RigidCofiltered.base₀ _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interFst R.A₀ R'.A₀) := by
    simp only [baseStageHom, baseHom]
    exact Category.comp_id _
  rw [e1, e2]
  apply Over.OverMorphism.ext
  refine (Over.comp_left ..).trans ?_
  change (T.e₀.hom ≫ (hI₀ φR φR').total) ≫ (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom _ ≫ R.e₀.inv) =
    φR.ψ.app (op ⦋0⦌)
  rw [Category.assoc, ← Category.assoc (hI₀ φR φR').total, homOverInter₀_total_fst, homOver₀_total]
  simp

lemma base₀_inv' : (base₀ φR φR').χ ≫
    (baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd R.A₀ R'.A₀)).φ =
    (SimplicialObject.truncation 0).map φR'.toOverHom := by
  apply NatTrans.ext
  funext x
  obtain rfl := zero_obj x
  rw [NatTrans.comp_app]
  have e1 : (base₀ φR φR').χ.app (op ⟨⦋0⦌, le_rfl⟩) = f₀ φR φR' := by
    simp only [base₀, eqToHom_refl]
    exact Category.id_comp _
  have e2 : (baseStageHom _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd R.A₀ R'.A₀)).φ.app (op ⟨⦋0⦌, le_rfl⟩) =
      RigidCofiltered.base₀ _ (StableAdams.AlgebraicPermutativeCategories.RigidCover.interSnd R.A₀ R'.A₀) := by
    simp only [baseStageHom, baseHom]
    exact Category.comp_id _
  rw [e1, e2]
  apply Over.OverMorphism.ext
  refine (Over.comp_left ..).trans ?_
  change (T.e₀.hom ≫ (hI₀ φR φR').total) ≫ (StableAdams.AlgebraicPermutativeCategories.RigidCover.totalHom _ ≫ R'.e₀.inv) =
    φR'.ψ.app (op ⦋0⦌)
  rw [Category.assoc, ← Category.assoc (hI₀ φR φR').total, homOverInter₀_total_snd, homOver₀_total]
  simp
variable (R R') in
/-- A co-stage into the refinement tower compatible with the maps to `R` and `R'`. -/
structure MS (n : ℕ) where
  /-- The co-stage. -/
  C : CoStage g T (rseq hR hR' n).S
  inv : C.χ ≫ (rseq hR hR' n).H.φ = (SimplicialObject.truncation n).map φR.toOverHom
  inv' : C.χ ≫ (rseq hR hR' n).H'.φ = (SimplicialObject.truncation n).map φR'.toOverHom

variable {hR hR' φR φR'}

/-- The cover map into the rigid product. -/
def MS.h {n : ℕ} (P : MS R R' hR hR' φR φR' n) :
    StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver P.C.MT (T.A n) ((rseq hR hR' n).L hR hR').A :=
  haveI := isLocallyNoetherian_M (rseq hR hR' n).S
  homOverInter P.C.MT (RigidRefine.Mφ (rseq hR hR' n).H) (RigidRefine.Mφ (rseq hR hR' n).H')
    (T.A n) (R.A n) (R'.A n)
    ((φR.homOverS n).congr (MT_Mφ P.C (rseq hR hR' n).H φR P.inv).symm)
    ((φR'.homOverS n).congr (MT_Mφ P.C (rseq hR hR' n).H' φR' P.inv').symm)

lemma key_eqToHom {C : Type*} [Category C] {A B : C} (a : A = B) (b : B = A) :
    eqToHom a ≫ eqToHom b = 𝟙 A := by
  subst a
  simp

lemma next_inv {n : ℕ} (P : MS R R' hR hR' φR φR' n) {R₀ : RigidHypercover Ω X}
    (φ₀ : RigidHypercover.MapOver g T R₀) (H : StageHom (rseq hR hR' n).S R₀) (hR₀ : R₀.Pointed)
    (hinv : P.C.χ ≫ H.φ = (SimplicialObject.truncation n).map φ₀.toOverHom)
    (htot : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (RigidRefine.Mφ H) ((rseq hR hR' n).L hR hR').A
      (R₀.A n))
    (hcomp : (P.h).total ≫ htot.total = (φ₀.homOverS n).total) :
    (P.C.next ((rseq hR hR' n).L hR hR') (rseq hR hR' n).hS hT P.h).χ ≫
        (H.next ((rseq hR hR' n).L hR hR') htot (rseq hR hR' n).hS hR₀).φ =
      (SimplicialObject.truncation (n + 1)).map φ₀.toOverHom := by
  apply NatTrans.ext
  funext x
  obtain ⟨⟨⟨a⟩, ha⟩⟩ := x
  change a ≤ n + 1 at ha
  rw [NatTrans.comp_app]
  rcases Nat.lt_or_ge n a with h | h
  · obtain rfl : a = n + 1 := by omega
    change (χnext P.C _ _ hT P.h).app (op ⟨⦋n + 1⦌, le_rfl⟩) ≫
      (RigidRefine.φnext _ H htot _ hR₀).app (op ⟨⦋n + 1⦌, le_rfl⟩) = _
    rw [χnext_app_top, RigidRefine.φnext]
    erw [OneStep.Data.extendHom_app_top]
    erw [Category.assoc, ← Category.assoc (eqToHom _), key_eqToHom, Category.id_comp]
    apply Over.OverMorphism.ext
    refine (Over.comp_left ..).trans ?_
    change ((T.e n).hom ≫ (P.h).total) ≫ (htot.total ≫ (R₀.e n).inv) = φ₀.ψ.app (op ⦋n + 1⦌)
    rw [Category.assoc, ← Category.assoc (P.h).total, hcomp,
      RigidHypercover.MapOver.homOverS_total]
    simp
  · change (χnext P.C _ _ hT P.h).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) ≫
      (RigidRefine.φnext _ H htot _ hR₀).app (op ⟨⦋a⦌, show a ≤ n + 1 by omega⟩) = _
    rw [χnext_app_low P.C _ _ hT P.h h, RigidRefine.φnext_app_low _ H htot _ hR₀ h,
      RigidRefine.StageHom.transport_φ, NatTrans.comp_app, eqToHom_app]
    erw [Category.assoc, ← Category.assoc (eqToHom _), key_eqToHom, Category.id_comp]
    exact congrArg (fun z => z.app (op ⟨⦋a⦌, h⟩)) hinv

lemma h_comp_fst {n : ℕ} (P : MS R R' hR hR' φR φR' n) :
    (P.h).total ≫ (refFst (rseq hR hR' n).H (rseq hR hR' n).H' hR hR').total =
      (φR.homOverS n).total := by
  rw [← RigidCover.total_comp]
  exact RigidCover.total_eq_of_eq (MT_Mφ P.C (rseq hR hR' n).H φR P.inv) _ _

lemma h_comp_snd {n : ℕ} (P : MS R R' hR hR' φR φR' n) :
    (P.h).total ≫ (refSnd (rseq hR hR' n).H (rseq hR hR' n).H' hR hR').total =
      (φR'.homOverS n).total := by
  rw [← RigidCover.total_comp]
  exact RigidCover.total_eq_of_eq (MT_Mφ P.C (rseq hR hR' n).H' φR' P.inv') _ _

/-- The next co-stage. -/
def MS.next {n : ℕ} (P : MS R R' hR hR' φR φR' n) : MS R R' hR hR' φR φR' (n + 1) :=
  ⟨P.C.next ((rseq hR hR' n).L hR hR') (rseq hR hR' n).hS hT P.h,
    next_inv hT P φR (rseq hR hR' n).H hR P.inv _ (h_comp_fst P),
    next_inv hT P φR' (rseq hR hR' n).H' hR' P.inv' _ (h_comp_snd P)⟩
variable (hR hR' φR φR') in
/-- The sequence of co-stages into the refinement tower. -/
def mseq : (n : ℕ) → MS R R' hR hR' φR φR' n :=
  Nat.rec (motive := fun n => MS R R' hR hR' φR φR' n)
    ⟨base₀ φR φR', base₀_inv φR φR', base₀_inv' φR φR'⟩ fun _ P => P.next hT

/-- The maps of truncations into the refinement. -/
def mχ (n : ℕ) : (SimplicialObject.truncation n).obj (Tg g T) ⟶
    (SimplicialObject.truncation n).obj (K hR hR') :=
  (mseq hR hR' hT φR φR' n).C.χ ≫ eqToHom (pK hR hR' n)

lemma mχ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map
      (mχ (hR := hR) (hR' := hR') hT (φR := φR) (φR' := φR') (n + 1)) =
      mχ (hR := hR) (hR' := hR') hT (φR := φR) (φR' := φR') n := by
  rw [mχ, mχ, Functor.map_comp, eqToHom_map]
  erw [trunc_χnext _ _ _ hT]
  erw [Category.assoc, eqToHom_trans]
  rfl

lemma mχ_marks (j : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋j⦌)).left) (ht : (T.decomp j).IsMark t) :
    ((refinement hR hR').decomp j).IsMark
      (t ≫ ((mχ (hR := hR) (hR' := hR') hT (φR := φR) (φR' := φR') j).app
        (op ⟨⦋j⦌, le_rfl⟩)).left) := by
  rw [refinement_decomp]
  change ((sK hR hR' j).decomp j le_rfl).IsMark _
  unfold sK
  refine (Stage.isMark_transport (pK hR hR' j) (rseq hR hR' j).S j le_rfl _).2 ?_
  have key : ∀ {A B : Scheme.{u}} (a : A = B) (b : B = A), eqToHom a ≫ eqToHom b = 𝟙 A :=
    fun a b => by subst a; simp
  rw [mχ, NatTrans.comp_app, eqToHom_app]
  simp only [Over.comp_left, Over.eqToHom_left]
  erw [Category.assoc, Category.assoc, key, Category.comp_id]
  exact (mseq hR hR' hT φR φR' j).C.marks j le_rfl t ht

end RigidMeet

/-- **The common refinement is a meet over every base map** (binary case of Isaksen,
math/0106158, Prop. 6.14): rigid maps over `g` from a pointed `T` to `R` and to `R'` give a rigid
map over `g` from `T` to `RigidCofiltered.refinement hR hR'`. -/
theorem RigidHypercover.exists_mapOver_refinement [IsLocallyNoetherian X]
    (hT : T.Pointed) {R R' : RigidHypercover Ω X} (hR : R.Pointed) (hR' : R'.Pointed)
    (φR : RigidHypercover.MapOver g T R) (φR' : RigidHypercover.MapOver g T R') :
    Nonempty (RigidHypercover.MapOver g T (RigidCofiltered.refinement hR hR')) :=
  ⟨RigidHypercover.MapOver.ofTower (RigidMeet.mχ (hR := hR) (hR' := hR') hT (φR := φR) (φR' := φR'))
    (RigidMeet.mχ_coherent hT) (RigidMeet.mχ_marks hT)⟩

end StableAdams.EtaleHomotopyType
