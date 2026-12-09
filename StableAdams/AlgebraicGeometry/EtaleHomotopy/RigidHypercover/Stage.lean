module

public import StableAdams.AlgebraicTopology.SimplicialObject.Truncated.OneStepExtension
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.TruncatedMatchingObject
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.PointedDecomposition
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.MatchingObjectEtale
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid one-step extension

An `n`-truncated *rigid stage* over a locally noetherian scheme `X` is an `n`-truncated
simplicial object `V` of `Sch/X` together with, in degree `0`, a rigid cover of `X` identified
with `V₀` over `X`, and in every degree `k + 1 ≤ n` a rigid cover of the truncated matching
object `(cosk_k V)_{k+1}` identified with `V_{k+1}` over it (the truncated form of
`RigidHypercover`). It is *pointed* if every degeneracy of `V` sends marks to marks.

From a pointed stage we construct the one-step extension data (`OneStep.Data`): the new term is
the total space of the canonical rigid cover of the matching object `M = (cosk_n V)_{n+1}`
(connected components, available because `M` is étale over `X`), and the degeneracy lifts are
the summandwise lifts of the degeneracy cones. The compatibility of the lifts with the
degeneracies of `V` is proved by uniqueness of pointed maps into rigid covers, which is where
pointedness of `V` is used.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching

namespace StableAdams.EtaleHomotopyType

namespace RigidStep

variable (Ω : Type u) [Field Ω] {X : Scheme.{u}}

/-- A rigid cover of `B` with an identification of its total space with `T` over `B`. -/
structure CovData {B T : Scheme.{u}} (q : T ⟶ B) where
  /-- The rigid cover. -/
  A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B
  /-- The identification. -/
  e : T ≅ A.total
  w : e.hom ≫ A.totalMap = q

variable {Ω}

/-- The pointed decomposition of a covered scheme. -/
abbrev CovData.decomp {B T : Scheme.{u}} {q : T ⟶ B} (c : CovData Ω q) : Decomp Ω T :=
  Decomp.ofCover c.A c.e

/-- Changing the structure map along an equality. -/
def CovData.congr {B T : Scheme.{u}} {q q' : T ⟶ B} (h : q = q') (c : CovData Ω q) :
    CovData Ω q' :=
  ⟨c.A, c.e, c.w.trans h⟩

@[simp] lemma CovData.congr_decomp {B T : Scheme.{u}} {q q' : T ⟶ B} (h : q = q')
    (c : CovData Ω q) : (c.congr h).decomp = c.decomp := rfl

/-- The truncated matching map in degree `k + 1 ≤ n`. -/
abbrev tMatchHom {n : ℕ} (V : SimplicialObject.Truncated (Over X) n) (k : ℕ) (hk : k + 1 ≤ n) :
    (V.obj (op ⟨⦋k + 1⦌, hk⟩)).left ⟶
      ((coskV ((SimplicialObject.Truncated.trunc (Over X) n k (by omega)).obj V)).obj
        (op ⦋k + 1⦌)).left :=
  ((SimplicialObject.Truncated.truncCoskUnit (by omega) V).app (op ⟨⦋k + 1⦌, hk⟩)).left

variable (Ω) in
/-- An `n`-truncated rigid stage. -/
structure Stage (n : ℕ) (V : SimplicialObject.Truncated (Over X) n) where
  /-- The rigid cover in degree `0`. -/
  c₀ : CovData Ω (V.obj (op ⟨⦋0⦌, Nat.zero_le n⟩)).hom
  /-- The rigid covers of the matching objects. -/
  c : ∀ (k : ℕ) (hk : k + 1 ≤ n), CovData Ω (tMatchHom V k hk)
  etale : ∀ j, Etale (V.obj j).hom

namespace Stage

variable {n : ℕ} {V : SimplicialObject.Truncated (Over X) n}

/-- The pointed decomposition of each term of a stage. -/
def decomp (S : Stage Ω n V) (j : ℕ) (hj : j ≤ n) : Decomp Ω (V.obj (op ⟨⦋j⦌, hj⟩)).left :=
  match j, hj with
  | 0, _ => S.c₀.decomp
  | k + 1, hk => (S.c k hk).decomp

/-- A stage is pointed if its degeneracies send marks to marks. -/
def Pointed (S : Stage Ω n V) : Prop :=
  ∀ (j b : ℕ) (hj : j ≤ n) (hb : b ≤ n) (e : ⦋j⦌ ⟶ ⦋b⦌), Epi e →
    ∀ t, (S.decomp b hb).IsMark t →
      (S.decomp j hj).IsMark (t ≫ (tMap V (b := ⦋j⦌) (b' := ⦋b⦌) hj hb e).left)

end Stage

variable {n : ℕ} {V : SimplicialObject.Truncated (Over X) n}

/-- The matching object `(cosk_n V)_{n+1}`. -/
abbrev M (V : SimplicialObject.Truncated (Over X) n) : Over X := (coskV V).obj (op ⦋n + 1⦌)

lemma etale_M (S : Stage Ω n V) : Etale (M V).hom := etale_cosk_obj V S.etale _

/-- A rigid cover of the matching object together with *pointed lifts of the degeneracy cones*:
for every epimorphism `e : [n + 1] ⟶ [b]` and every summand `i` of `V_b`, a map of the summand into
the neighbourhood of the image of its mark, over the matching object and preserving base points. -/
structure LiftCover (S : Stage Ω n V) where
  /-- The rigid cover of the matching object. -/
  A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω (M V).left
  /-- The summandwise lifts. -/
  a : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b), Epi e →
    ∀ i : (S.decomp b.len hb).I, (S.decomp b.len hb).U i ⟶
      (A.nbhd ((S.decomp b.len hb).mark i ≫ (cone V hb e).left)).U
  a_p : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e)
    (i : (S.decomp b.len hb).I), a hb e he i ≫ (A.nbhd _).p =
      Sigma.ι (S.decomp b.len hb).U i ≫ (S.decomp b.len hb).iso.inv ≫ (cone V hb e).left
  a_pt : ∀ {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e)
    (i : (S.decomp b.len hb).I), (S.decomp b.len hb).u i ≫ a hb e he i = (A.nbhd _).u

variable {S : Stage Ω n V}

/-- The marks of the total space of a rigid cover. -/
noncomputable abbrev markA {B : Scheme.{u}} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω B)
    (x : Spec (.of Ω) ⟶ B) : Spec (.of Ω) ⟶ A.total :=
  (A.nbhd x).u ≫ Sigma.ι (fun x => (A.nbhd x).U) x

/-- The new term: the total space of the rigid cover of the matching object. -/
abbrev Ynew (L : LiftCover S) : Over X := Over.mk (L.A.totalMap ≫ (M V).hom)

/-- The degeneracy lift on underlying schemes. -/
def liftL (L : LiftCover S) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) : (tObj V hb).left ⟶ L.A.total :=
  (S.decomp b.len hb).iso.hom ≫ Sigma.desc fun i =>
    L.a hb e he i ≫ Sigma.ι (fun x => (L.A.nbhd x).U) _

@[reassoc]
lemma liftL_totalMap (L : LiftCover S) {b : SimplexCategory} (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) : liftL L hb e he ≫ L.A.totalMap = (cone V hb e).left := by
  rw [liftL, Category.assoc, ← cancel_epi (S.decomp b.len hb).iso.inv, Iso.inv_hom_id_assoc]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc_assoc, Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap, L.a_p]

lemma mark_liftL (L : LiftCover S) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) (i : (S.decomp b.len hb).I) :
    (S.decomp b.len hb).mark i ≫ liftL L hb e he =
      markA L.A ((S.decomp b.len hb).mark i ≫ (cone V hb e).left) := by
  rw [liftL, ← Category.assoc, Decomp.mark_iso_hom, Category.assoc, Sigma.ι_desc,
    ← Category.assoc, L.a_pt]

/-- The degeneracy lift of an epimorphism `e : [n + 1] ⟶ [b]`. -/
def liftE (L : LiftCover S) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) : tObj V hb ⟶ Ynew L :=
  Over.homMk (liftL L hb e he) (by
    change _ ≫ L.A.totalMap ≫ (M V).hom = _
    rw [liftL_totalMap_assoc, Over.w])

/-- The map from the new term to the matching object. -/
abbrev mO (L : LiftCover S) : Ynew L ⟶ M V := Over.homMk L.A.totalMap

lemma liftE_mO (L : LiftCover S) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) : liftE L hb e he ≫ mO L = cone V hb e :=
  Over.OverMorphism.ext (liftL_totalMap L hb e he)

lemma liftE_epi (L : LiftCover S) (hS : S.Pointed) {b b' : SimplexCategory} (hb : b.len ≤ n)
    (hb' : b'.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (t : b ⟶ b') (ht : Epi t) :
    liftE L hb' (e ≫ t) (epi_comp e t) = tMap V hb hb' t ≫ liftE L hb e he := by
  apply Over.OverMorphism.ext
  refine Decomp.hom_ext_of_marks (S.decomp b'.len hb') L.A _ _ ?_ fun i => ?_
  · have h : liftE L hb' (e ≫ t) (epi_comp e t) ≫ mO L =
        (tMap V hb hb' t ≫ liftE L hb e he) ≫ mO L := by
      rw [liftE_mO, Category.assoc, liftE_mO]
      exact (tMap_cone V hb hb' e t).symm
    exact congrArg CommaMorphism.left h
  · have hS' := hS
    unfold Stage.Pointed at hS'
    obtain ⟨i', hi'⟩ := hS' b.len b'.len hb hb' t ht _ ⟨i, rfl⟩
    have key : (S.decomp b'.len hb').mark i ≫ (cone V hb' (e ≫ t)).left =
        (S.decomp b.len hb).mark i' ≫ (cone V hb e).left := by
      rw [← tMap_cone V hb hb' e t, Over.comp_left, ← Category.assoc]
      exact congrArg (· ≫ (cone V hb e).left) hi'
    change _ ≫ liftL L hb' (e ≫ t) _ = _
    rw [mark_liftL, key]
    conv_rhs => rw [Over.comp_left, ← Category.assoc]
    erw [hi']
    exact (mark_liftL L hb e he i').symm

lemma liftE_m_π (L : LiftCover S) {a b : SimplexCategory} (ha : a.len ≤ n) (hb : b.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) (he : Epi e) (β : a ⟶ ⦋n + 1⦌) :
    liftE L hb e he ≫ mO L ≫ π V ha β = tMap V ha hb (β ≫ e) := by
  rw [← Category.assoc, liftE_mO, cone_π]

/-- **The rigid one-step extension data** of a pointed stage and a lifting cover. -/
def data (L : LiftCover S) (hS : S.Pointed) : OneStep.Data V where
  M := M V
  π hb β := π V hb β
  π_nat hb hb' t β := π_nat V hb hb' t β
  Y := Ynew L
  m := mO L
  lift hb e he := liftE L hb e he
  lift_epi hb hb' e he t ht := liftE_epi L hS hb hb' e he t ht
  lift_m ha hb e he β := liftE_m_π L ha hb e he β

section canonical

variable [IsLocallyNoetherian X]

lemma isLocallyNoetherian_M (S : Stage Ω n V) : IsLocallyNoetherian (M V).left :=
  have := etale_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.isLocallyNoetherian_of_etale (M V).hom

/-- **The canonical lifting cover**: the canonical rigid cover (connected components) of the
matching object, with the summandwise lifts into components. -/
def canLC (S : Stage Ω n V) : LiftCover S :=
  haveI := isLocallyNoetherian_M S
  { A := StableAdams.AlgebraicPermutativeCategories.RigidCover.canonical
    a := fun hb e _ i => StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift (𝟙 (M V).left)
      ((S.decomp _ hb).mark i ≫ (cone V hb e).left) ((S.decomp _ hb).mark i ≫ (cone V hb e).left)
      (Category.comp_id _) (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (cone V hb e).left)
      ((S.decomp _ hb).u i) (by simp only [Decomp.mark, Category.assoc])
    a_p := fun hb e _ i => by
      rw [← StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι_p, StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc,
        Category.comp_id]
    a_pt := fun hb e _ i => StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _ }

end canonical

end RigidStep

end StableAdams.EtaleHomotopyType
