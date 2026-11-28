module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CoskeletonLift
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Existence
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechTypeOver
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps of rigid hypercoverings over a map of schemes

For `f : Y ⟶ X`, a rigid hypercovering `T` of `Y` and a rigid hypercovering `R` of `X`, a
*rigid map over `f`* (`RigidHypercover.MapOver f T R`; Isaksen, math/0106158, §6, "rigid
hypercover map over `Y → X`") is a map of the underlying simplicial schemes over `f` sending marks
to marks. There is at most one (`MapOver.subsingleton`); maps over `f` and `g` compose to maps over
`f ≫ g`. Maps over `𝟙 X` correspond to morphisms of `HRR(X)` (`MapOver.ofHom`, `MapOver.toHom`).
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

namespace RigidHypercover

variable {Ω : Type u} [Field Ω] {X Y Z : Scheme.{u}}

/-- **A rigid map of rigid hypercoverings over `f : Y ⟶ X`.** -/
structure MapOver (f : Y ⟶ X) (T : RigidHypercover Ω Y) (R : RigidHypercover Ω X) where
  /-- The map of underlying simplicial schemes. -/
  ψ : T.W ⋙ Over.forget Y ⟶ R.W ⋙ Over.forget X
  hover : ∀ n : SimplexCategoryᵒᵖ, ψ.app n ≫ (R.W.obj n).hom = (T.W.obj n).hom ≫ f
  marks : ∀ (n : ℕ) (t : Spec (.of Ω) ⟶ (T.W.obj (op ⦋n⦌)).left), (T.decomp n).IsMark t →
    (R.decomp n).IsMark (t ≫ ψ.app (op ⦋n⦌))

/-- The mark of `R` in degree `0` at a geometric point of `X`. -/
abbrev mark0 (R : RigidHypercover Ω X) (x : Spec (.of Ω) ⟶ X) :
    Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left :=
  RigidStep.markA R.A₀ x ≫ R.e₀.inv

/-- The mark of `R` in degree `n + 1` at a geometric point of the matching object. -/
abbrev markS (R : RigidHypercover Ω X) (n : ℕ) (x : Spec (.of Ω) ⟶ matchingObj R.W n) :
    Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left :=
  RigidStep.markA (R.A n) x ≫ (R.e n).inv

lemma mark0_hom (R : RigidHypercover Ω X) (x : Spec (.of Ω) ⟶ X) :
    R.mark0 x ≫ (R.W.obj (op ⦋0⦌)).hom = x := by
  rw [mark0, Category.assoc, ← R.w₀, Iso.inv_hom_id_assoc, markA, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]

lemma markS_matching (R : RigidHypercover Ω X) (n : ℕ) (x : Spec (.of Ω) ⟶ matchingObj R.W n) :
    R.markS n x ≫ matchingHom R.W n = x := by
  rw [markS, Category.assoc, ← R.w n, Iso.inv_hom_id_assoc, markA, Category.assoc,
    StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd.fac]

lemma isMark_zero_eq (R : RigidHypercover Ω X) (t : Spec (.of Ω) ⟶ (R.W.obj (op ⦋0⦌)).left)
    (ht : (R.decomp 0).IsMark t) : t = R.mark0 (t ≫ (R.W.obj (op ⦋0⦌)).hom) := by
  obtain ⟨x, rfl⟩ := ht
  have h : (R.decomp 0).mark x = R.mark0 x := (Category.assoc _ _ _).symm
  rw [h]
  exact congrArg R.mark0 (R.mark0_hom x).symm

lemma isMark_succ_eq (R : RigidHypercover Ω X) (n : ℕ)
    (t : Spec (.of Ω) ⟶ (R.W.obj (op ⦋n + 1⦌)).left) (ht : (R.decomp (n + 1)).IsMark t) :
    t = R.markS n (t ≫ matchingHom R.W n) := by
  obtain ⟨x, rfl⟩ := ht
  have h : (R.decomp (n + 1)).mark x = R.markS n x := (Category.assoc _ _ _).symm
  rw [h]
  exact congrArg (R.markS n) (R.markS_matching n x).symm

namespace MapOver

variable {f : Y ⟶ X} {T : RigidHypercover Ω Y} {R : RigidHypercover Ω X}

/-- The face relations of a map over `f`, read through the matching map. -/
lemma matching_eq (φ φ' : MapOver f T R) (n : ℕ)
    (h : ∀ k ≤ n, φ.ψ.app (op ⦋k⦌) = φ'.ψ.app (op ⦋k⦌)) :
    φ.ψ.app (op ⦋n + 1⦌) ≫ matchingHom R.W n = φ'.ψ.app (op ⦋n + 1⦌) ≫ matchingHom R.W n := by
  let T' : Over X := Over.mk ((T.W.obj (op ⦋n + 1⦌)).hom ≫ f)
  let a : T' ⟶ R.W.obj (op ⦋n + 1⦌) := Over.homMk (φ.ψ.app (op ⦋n + 1⦌)) (φ.hover _)
  let a' : T' ⟶ R.W.obj (op ⦋n + 1⦌) := Over.homMk (φ'.ψ.app (op ⦋n + 1⦌)) (φ'.hover _)
  have key : a ≫ ((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌) =
      a' ≫ ((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌) := by
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun b hb β => ?_
    rw [Category.assoc, Category.assoc, coskAdj_unit_π]
    apply Over.OverMorphism.ext
    change φ.ψ.app (op ⦋n + 1⦌) ≫ (R.W.map β.op).left = φ'.ψ.app (op ⦋n + 1⦌) ≫ (R.W.map β.op).left
    have n1 := φ.ψ.naturality β.op
    have n2 := φ'.ψ.naturality β.op
    simp only [Functor.comp_map, Over.forget_map] at n1 n2
    rw [← n1, ← n2, h b.len hb]
  exact congrArg CommaMorphism.left key

/-- **Rigid maps over `f` are unique.** -/
theorem ext_app (φ φ' : MapOver f T R) : ∀ n : ℕ, φ.ψ.app (op ⦋n⦌) = φ'.ψ.app (op ⦋n⦌) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ =>
      rw [← cancel_mono R.e₀.hom]
      refine Decomp.hom_ext_of_marks (T.decomp 0) R.A₀ _ _ ?_ fun i => ?_
      · rw [Category.assoc, Category.assoc, R.w₀, φ.hover, φ'.hover]
      · have h1 := isMark_zero_eq R _ (φ.marks 0 _ ⟨i, rfl⟩)
        have h2 := isMark_zero_eq R _ (φ'.marks 0 _ ⟨i, rfl⟩)
        rw [Category.assoc, φ.hover] at h1
        rw [Category.assoc, φ'.hover] at h2
        rw [← Category.assoc, ← Category.assoc, h1, h2]
    | k + 1, ih =>
      have hm := matching_eq φ φ' k (fun j hj => ih j (by omega))
      rw [← cancel_mono (R.e k).hom]
      refine Decomp.hom_ext_of_marks (T.decomp (k + 1)) (R.A k) _ _ ?_ fun i => ?_
      · rw [Category.assoc, Category.assoc, R.w k, hm]
      · have h1 := isMark_succ_eq R k _ (φ.marks (k + 1) _ ⟨i, rfl⟩)
        have h2 := isMark_succ_eq R k _ (φ'.marks (k + 1) _ ⟨i, rfl⟩)
        rw [Category.assoc] at h1 h2
        rw [hm] at h1
        rw [← Category.assoc, ← Category.assoc, h1, h2]

instance subsingleton : Subsingleton (MapOver f T R) := ⟨fun φ φ' => by
  have h : φ.ψ = φ'.ψ := by
    ext ⟨⟨m⟩⟩ : 2
    exact ext_app φ φ' m
  cases φ
  cases φ'
  cases h
  rfl⟩

/-- The identity map. -/
def id (R : RigidHypercover Ω X) : MapOver (𝟙 X) R R where
  ψ := 𝟙 _
  hover n := by simp
  marks n t ht := by simpa using ht

/-- Composition. -/
def comp {g : X ⟶ Z} {S : RigidHypercover Ω Z} (φ : MapOver f T R) (φ' : MapOver g R S) :
    MapOver (f ≫ g) T S where
  ψ := φ.ψ ≫ φ'.ψ
  hover n := by
    rw [NatTrans.comp_app, Category.assoc, φ'.hover, ← Category.assoc, φ.hover, Category.assoc]
  marks n t ht := by
    have := φ'.marks n _ (φ.marks n t ht)
    simpa [Category.assoc] using this

/-- A morphism of `HRR(X)` is a rigid map over the identity. -/
def ofHom {R' : RigidHypercover Ω X} (h : R' ⟶ R) : MapOver (𝟙 X) R' R where
  ψ := Functor.whiskerRight h.f (Over.forget X)
  hover n := by
    rw [Category.comp_id]
    exact Over.w (h.f.app n)
  marks n t ht := by
    obtain ⟨i, rfl⟩ := ht
    match n, i with
    | 0, i => exact ⟨i ≫ 𝟙 X, Decomp.ofCover_mark_map _ _ _ h.h₀ h.hw₀ i⟩
    | k + 1, i => exact ⟨_, Decomp.ofCover_mark_map _ _ _ (h.h k) (h.hw k) i⟩

end MapOver

/-- A pointed map from a preconnected scheme into the total space of a rigid cover, whose base
point goes to the mark of `x`, factors through the neighbourhood of `x`. -/
lemma exists_toNbhd' {B W : Scheme.{u}} [PreconnectedSpace W] (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B)
    (x : Spec (.of Ω) ⟶ B) (g : W ⟶ A.total) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = markA A x) :
    ∃ g' : W ⟶ (A.nbhd x).U, g' ≫ Sigma.ι (fun x => (A.nbhd x).U) x = g ∧ s ≫ g' = (A.nbhd x).u := by
  obtain ⟨g', hg'⟩ := exists_fac_of_mem g (s (Classical.arbitrary _)) x (by
    rw [← Scheme.Hom.comp_apply, hs, markA, Scheme.Hom.comp_apply, sumIdx_ι])
  refine ⟨g', hg', ?_⟩
  rw [← cancel_mono (Sigma.ι (fun x => (A.nbhd x).U) x), Category.assoc, hg', hs]

/-- A rigid cover map over `F` from a pointed map of total spaces sending marks to marks. -/
lemma exists_homOver {B B' : Scheme.{u}} {F : B ⟶ B'} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B)
    (A' : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B') (G : A.total ⟶ A'.total)
    (hG : G ≫ A'.totalMap = A.totalMap ≫ F)
    (hm : ∀ x, markA A x ≫ G = markA A' (x ≫ F)) :
    ∃ h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver F A A', h.total = G := by
  have e : ∀ x, ∃ g' : (A.nbhd x).U ⟶ (A'.nbhd (x ≫ F)).U,
      g' ≫ Sigma.ι (fun y => (A'.nbhd y).U) (x ≫ F) = Sigma.ι (fun x => (A.nbhd x).U) x ≫ G ∧
        (A.nbhd x).u ≫ g' = (A'.nbhd (x ≫ F)).u := fun x =>
    exists_toNbhd' A' (x ≫ F) _ (A.nbhd x).u (by rw [← Category.assoc]; exact hm x)
  refine ⟨⟨fun x => (e x).choose, fun x => ?_, fun x => (e x).choose_spec.2⟩, ?_⟩
  · rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, ← Category.assoc, (e x).choose_spec.1,
      Category.assoc, hG, ← Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap]
  · refine Sigma.hom_ext _ _ fun x => ?_
    rw [StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_HomOver_total]
    exact (e x).choose_spec.1

namespace MapOver

variable {f : Y ⟶ X} {T : RigidHypercover Ω Y} {R : RigidHypercover Ω X}

/-- The induced map of matching objects. -/
def Mψ (φ : MapOver f T R) (n : ℕ) : matchingObj T.W n ⟶ matchingObj R.W n :=
  Mf f (V := (SimplicialObject.truncation n).obj T.W) (V' := (SimplicialObject.truncation n).obj R.W)
    (fun b _ => φ.ψ.app (op b)) (fun b _ => φ.hover (op b))
    (fun _ _ _ _ t => φ.ψ.naturality t.op) ⦋n + 1⦌

lemma Mψ_hom (φ : MapOver f T R) (n : ℕ) :
    φ.Mψ n ≫ (((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌)).hom =
      (((SimplicialObject.cosk n).obj T.W).obj (op ⦋n + 1⦌)).hom ≫ f :=
  Mf_hom f _ _ _ ⦋n + 1⦌

/-- **The matching square of a map over `f`.** -/
lemma matching_comm (φ : MapOver f T R) (n : ℕ) :
    φ.ψ.app (op ⦋n + 1⦌) ≫ matchingHom R.W n = matchingHom T.W n ≫ φ.Mψ n := by
  let T' : Over X := Over.mk ((T.W.obj (op ⦋n + 1⦌)).hom ≫ f)
  let a : T' ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (φ.ψ.app (op ⦋n + 1⦌) ≫ matchingHom R.W n) (by
      change _ = (T.W.obj (op ⦋n + 1⦌)).hom ≫ f
      rw [Category.assoc, Over.w (((SimplicialObject.coskAdj n).unit.app R.W).app (op ⦋n + 1⦌))]
      exact φ.hover _)
  let a' : T' ⟶ ((SimplicialObject.cosk n).obj R.W).obj (op ⦋n + 1⦌) :=
    Over.homMk (matchingHom T.W n ≫ φ.Mψ n) (by
      change _ = (T.W.obj (op ⦋n + 1⦌)).hom ≫ f
      rw [Category.assoc, Mψ_hom, ← Category.assoc]
      erw [Over.w (((SimplicialObject.coskAdj n).unit.app T.W).app (op ⦋n + 1⦌))]
      rfl)
  have key : a = a' := by
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun b hb β => ?_
    apply Over.OverMorphism.ext
    change (φ.ψ.app (op ⦋n + 1⦌) ≫ matchingHom R.W n) ≫ (π _ hb β).left =
      (matchingHom T.W n ≫ φ.Mψ n) ≫ (π _ hb β).left
    have h1 : matchingHom R.W n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (R.W.map β.op).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (coskAdj_unit_π R.W hb β))
    have h2 : matchingHom T.W n ≫ (π ((SimplicialObject.truncation n).obj T.W) hb β).left =
        (T.W.map β.op).left :=
      (Over.comp_left ..).symm.trans (congrArg CommaMorphism.left (coskAdj_unit_π T.W hb β))
    have h3 : φ.Mψ n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (π ((SimplicialObject.truncation n).obj T.W) hb β).left ≫ φ.ψ.app (op b) := Mf_π _ _ _ _ _ _ _
    refine (Category.assoc _ _ _).trans ((congrArg (φ.ψ.app (op ⦋n + 1⦌) ≫ ·) h1).trans ?_)
    refine ((φ.ψ.naturality β.op).symm.trans ?_).trans (Category.assoc _ _ _).symm
    refine (congrArg (· ≫ φ.ψ.app (op b)) h2.symm).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (matchingHom T.W n ≫ ·) h3.symm
  exact congrArg CommaMorphism.left key

/-- The cover map in degree `0`. -/
lemma exists_homOver₀ (φ : MapOver f T R) :
    ∃ h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver f T.A₀ R.A₀,
      h.total = T.e₀.inv ≫ φ.ψ.app (op ⦋0⦌) ≫ R.e₀.hom := by
  refine exists_homOver T.A₀ R.A₀ _ ?_ fun x => ?_
  · rw [Category.assoc, Category.assoc, R.w₀, φ.hover, ← Category.assoc, ← T.w₀,
      Iso.inv_hom_id_assoc]
  · have hm := isMark_zero_eq R _ (φ.marks 0 (T.mark0 x) ⟨x, (Category.assoc _ _ _)⟩)
    have e1 : (T.mark0 x ≫ φ.ψ.app (op ⦋0⦌)) ≫ (R.W.obj (op ⦋0⦌)).hom = x ≫ f := by
      rw [Category.assoc, φ.hover, ← Category.assoc, mark0_hom]
    rw [e1] at hm
    have e2 : markA T.A₀ x ≫ T.e₀.inv ≫ φ.ψ.app (op ⦋0⦌) ≫ R.e₀.hom =
        (T.mark0 x ≫ φ.ψ.app (op ⦋0⦌)) ≫ R.e₀.hom := by simp [mark0]
    rw [e2, hm]
    simp [mark0]

/-- The cover map in degree `n + 1`, over the induced map of matching objects. -/
lemma exists_homOverS (φ : MapOver f T R) (n : ℕ) :
    ∃ h : StableAdams.AlgebraicPermutativeCategories.RigidCover.HomOver (φ.Mψ n) (T.A n) (R.A n),
      h.total = (T.e n).inv ≫ φ.ψ.app (op ⦋n + 1⦌) ≫ (R.e n).hom := by
  refine exists_homOver (T.A n) (R.A n) _ ?_ fun x => ?_
  · rw [Category.assoc, Category.assoc, R.w n, matching_comm, ← Category.assoc, ← T.w n,
      Iso.inv_hom_id_assoc]
  · have hm := isMark_succ_eq R n _ (φ.marks (n + 1) (T.markS n x) ⟨x, (Category.assoc _ _ _)⟩)
    have e1 : (T.markS n x ≫ φ.ψ.app (op ⦋n + 1⦌)) ≫ matchingHom R.W n = x ≫ φ.Mψ n := by
      rw [Category.assoc, matching_comm, ← Category.assoc, markS_matching]
    rw [e1] at hm
    have e2 : markA (T.A n) x ≫ (T.e n).inv ≫ φ.ψ.app (op ⦋n + 1⦌) ≫ (R.e n).hom =
        (T.markS n x ≫ φ.ψ.app (op ⦋n + 1⦌)) ≫ (R.e n).hom := by simp [markS]
    rw [e2, hm]
    simp [markS]

/-- **A rigid map over the identity is a morphism of `HRR(X)`.** -/
def toHom {R' : RigidHypercover Ω X} (φ : MapOver (𝟙 X) R' R) : R' ⟶ R :=
  let F : R'.W ⟶ R.W :=
    { app := fun n => Over.homMk (φ.ψ.app n) ((φ.hover n).trans (Category.comp_id _))
      naturality := fun _ _ g => Over.OverMorphism.ext (φ.ψ.naturality g) }
  have hM : ∀ n, (((SimplicialObject.cosk n).map F).app (op ⦋n + 1⦌)).left = φ.Mψ n := fun n => by
    apply congrArg CommaMorphism.left
    refine hom_ext_cosk ((SimplicialObject.truncation n).obj R.W) _ _ fun b hb β => ?_
    apply Over.OverMorphism.ext
    have h3 : φ.Mψ n ≫ (π ((SimplicialObject.truncation n).obj R.W) hb β).left =
        (π ((SimplicialObject.truncation n).obj R'.W) hb β).left ≫ φ.ψ.app (op b) :=
      Mf_π _ _ _ _ _ _ _
    refine (Over.comp_left ..).trans (((Over.comp_left ..).symm.trans
      (congrArg CommaMorphism.left (coskMap_π ((SimplicialObject.truncation n).map F) hb β))).trans
        ((Over.comp_left ..).trans h3.symm))
  { f := F
    h₀ := ((exists_homOver₀ φ).choose).congr (by simp)
    hw₀ := ((exists_homOver₀ φ).choose_spec.symm.trans
      (RigidCover.total_eq_of_eq (by simp) _ _))
    h n := ((exists_homOverS φ n).choose).congr (hM n).symm
    hw n := ((exists_homOverS φ n).choose_spec.symm.trans
      (RigidCover.total_eq_of_eq (hM n).symm _ _)) }

end MapOver

end RigidHypercover

end StableAdams.EtaleHomotopyType
