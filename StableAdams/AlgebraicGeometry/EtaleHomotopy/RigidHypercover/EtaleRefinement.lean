module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Cofiltered
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.Refinement
public import StableAdams.AlgebraicTopology.SimplicialSet.DegenerateExt
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed rigid hypercoverings refine étale hypercoverings

Let `Ω` be separably closed and `X` locally noetherian. Let `K` be a simplicial object of `Sch/X`
whose structure map `K₀ ⟶ X` and matching maps `K_{n+1} ⟶ (cosk_n K)_{n+1}` are étale and
surjective, and whose matching maps are separated. Then some pointed rigid hypercovering `R`
admits a map of simplicial objects `R.W ⟶ K` over `X` (`RigidHypercover.exists_pointed_hom`).

Construction, degree by degree, extending a map `φ : V ⟶ K|_{≤ n}` from a pointed stage:

* for a geometric point `s` of `M = (cosk_n V)_{n+1}`, choose a geometric point `k(s)` of
  `K_{n+1}` over `Mφ(s)`. If `s` is the degeneracy cone image of a mark, `k(s)` is the
  corresponding degeneracy of the image of the mark in `K`; this is well defined because
  degenerate simplices of the simplicial set of geometric points of `K` are determined by their
  faces (`degenerate_eq_of_faces`). Otherwise `k(s)` is any lift (`exists_lift_of_etale`);
* the rigid neighbourhood of `s` is the marked component of `M ×_{M K} K_{n+1}` at `(s, k(s))`;
  it is separated étale over `M` because the matching map of `K` is;
* the degeneracy lifts are the summandwise lifts of the pair (degeneracy cone, degeneracy of `K`),
  and the new component of the map is the second projection. Compatibility with faces and
  degeneracies of `K` holds by construction.

The separatedness of the matching maps of `K` is an explicit extra hypothesis.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching StableAdams.EtaleHomotopyType.RigidStep

namespace StableAdams.EtaleHomotopyType

namespace RigidToHypercover

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (K : SimplicialObject (Over X))

/-- The degeneracy `K(e) : K_b ⟶ K_{n+1}`, read from the truncation. -/
abbrev Kdeg {n : ℕ} {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    ((SimplicialObject.truncation n).obj K).obj (op ⟨b, hb⟩) ⟶ K.obj (op ⦋n + 1⦌) :=
  K.map e.op

variable {K} {n : ℕ} {V : SimplicialObject.Truncated (Over X) n}
  (φ : V ⟶ (SimplicialObject.truncation n).obj K)

/-- The induced map of matching objects. -/
abbrev Mφ : (M V).left ⟶ matchingObj K n := ((coskMap φ).app (op ⦋n + 1⦌)).left

/-- Degeneracies of `K` are compatible with the degeneracy cones of `V`. -/
lemma degen_matching {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    φ.app (op ⟨b, hb⟩) ≫ Kdeg K hb e ≫
        ((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌) =
      cone V hb e ≫ (coskMap φ).app (op ⦋n + 1⦌) := by
  refine hom_ext_cosk ((SimplicialObject.truncation n).obj K) _ _ fun a ha β => ?_
  have h1 := coskAdj_unit_π K ha β
  have h2 := coskMap_π φ (m := ⦋n + 1⦌) ha β
  have h3 := cone_π V ha hb e β
  have h4 := tMap_naturality φ ha hb (β ≫ e)
  have h5 : Kdeg K hb e ≫ K.map β.op =
      tMap ((SimplicialObject.truncation n).obj K) ha hb (β ≫ e) :=
    (K.map_comp e.op β.op).symm
  rw [Category.assoc, Category.assoc]
  erw [h1]
  rw [Category.assoc, h2, ← Category.assoc (cone V hb e), h3, h4]
  congr 1

@[reassoc]
lemma degen_matching_left {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) :
    (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left ≫ matchingHom K n =
      (cone V hb e).left ≫ Mφ φ :=
  congrArg CommaMorphism.left (degen_matching φ hb e)

variable (S : Stage Ω n V)

/-- The degeneracy cone image of a mark. -/
abbrev pt {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.decomp b.len hb).I) : Spec (.of Ω) ⟶ (M V).left :=
  (S.decomp b.len hb).mark i ≫ (cone V hb e).left

/-- The corresponding degenerate geometric point of `K_{n+1}`. -/
abbrev val {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.decomp b.len hb).I) : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left :=
  (S.decomp b.len hb).mark i ≫ (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left

lemma val_matching {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.decomp b.len hb).I) : val φ S hb e i ≫ matchingHom K n = pt S hb e i ≫ Mφ φ := by
  simp only [val, pt, Category.assoc, degen_matching_left]

/-- The simplicial set of geometric points of `K`. -/
abbrev ptsK : SSet.{u} := (K ⋙ Over.forget X) ⋙ coyoneda.obj (op (Spec (.of Ω)))

/-- The faces of `val` depend only on `pt`. -/
lemma val_face {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (i : (S.decomp b.len hb).I) {a : SimplexCategory} (ha : a.len ≤ n) (β : a ⟶ ⦋n + 1⦌) :
    val φ S hb e i ≫ (K.map β.op).left = pt S hb e i ≫ (π V ha β).left ≫ (φ.app (op ⟨a, ha⟩)).left := by
  have hnat := congrArg CommaMorphism.left (tMap_naturality φ ha hb (β ≫ e))
  have hc := congrArg CommaMorphism.left (cone_π V ha hb e β)
  simp only [Over.comp_left] at hnat hc
  have hK : (Kdeg K hb e).left ≫ (K.map β.op).left =
      (tMap ((SimplicialObject.truncation n).obj K) ha hb (β ≫ e)).left := by
    rw [← Over.comp_left]
    exact congrArg CommaMorphism.left (K.map_comp e.op β.op).symm
  have hc' : (cone V hb e).left ≫ (π V ha β).left = (tMap V ha hb (β ≫ e)).left :=
    congrArg CommaMorphism.left (cone_π V ha hb e β)
  simp only [val, pt, Category.assoc]
  rw [hK]
  exact congrArg ((S.decomp b.len hb).mark i ≫ ·) (hnat.symm.trans
    ((congrArg (· ≫ (φ.app (op ⟨a, ha⟩)).left) hc'.symm).trans (Category.assoc _ _ _)))

/-- **Well-definedness of degenerate values.** -/
lemma val_eq_of_pt_eq {b b' : SimplexCategory} (hb : b.len ≤ n) (hb' : b'.len ≤ n)
    (e : ⦋n + 1⦌ ⟶ b) [Epi e] (e' : ⦋n + 1⦌ ⟶ b') [Epi e'] (i : (S.decomp b.len hb).I)
    (i' : (S.decomp b'.len hb').I) (h : pt S hb e i = pt S hb' e' i') :
    val φ S hb e i = val φ S hb' e' i' := by
  have := degenerate_eq_of_faces (K := ptsK (Ω := Ω) (K := K)) (N := n) hb hb'
    (e := (e : ⦋n + 1⦌ ⟶ ⦋b.len⦌)) (e' := (e' : ⦋n + 1⦌ ⟶ ⦋b'.len⦌))
    ((S.decomp b.len hb).mark i ≫ (φ.app (op ⟨b, hb⟩)).left)
    ((S.decomp b'.len hb').mark i' ≫ (φ.app (op ⟨b', hb'⟩)).left) (fun a ha β => by
      change (val φ S hb e i) ≫ (K.map β.op).left = (val φ S hb' e' i') ≫ (K.map β.op).left
      rw [val_face φ S hb e i (a := ⦋a⦌) ha β, val_face φ S hb' e' i' (a := ⦋a⦌) ha β, h])
  exact this

/-- A representation of a geometric point of the matching object as a degeneracy cone image. -/
structure DegRep (s : Spec (.of Ω) ⟶ (M V).left) where
  /-- The target. -/
  b : SimplexCategory
  hb : b.len ≤ n
  /-- The epimorphism. -/
  e : ⦋n + 1⦌ ⟶ b
  he : Epi e
  /-- The summand. -/
  i : (S.decomp b.len hb).I
  h : pt S hb e i = s

variable [IsSepClosed Ω] [Etale (matchingHom K n)] [Surjective (matchingHom K n)]

/-- **The chosen geometric point of `K_{n+1}`** over a geometric point of `M`. -/
def kpt (s : Spec (.of Ω) ⟶ (M V).left) : Spec (.of Ω) ⟶ (K.obj (op ⦋n + 1⦌)).left := by
  classical
  exact if h : Nonempty (DegRep S s) then
    have r := Classical.choice h
    val φ S r.hb r.e r.i
  else
    (exists_lift_of_etale (matchingHom K n) (s ≫ Mφ φ)
      ((matchingHom K n).surjective ((s ≫ Mφ φ) (Classical.arbitrary _))).choose
      ((matchingHom K n).surjective _).choose_spec).choose

lemma kpt_deg {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b) [he : Epi e]
    (i : (S.decomp b.len hb).I) : kpt φ S (pt S hb e i) = val φ S hb e i := by
  classical
  have hne : Nonempty (DegRep S (pt S hb e i)) := ⟨⟨b, hb, e, he, i, rfl⟩⟩
  simp only [kpt, hne, ↓reduceDIte]
  set r := Classical.choice hne
  have := r.he
  exact val_eq_of_pt_eq φ S r.hb hb r.e e r.i i r.h

lemma kpt_matching (s : Spec (.of Ω) ⟶ (M V).left) :
    kpt φ S s ≫ matchingHom K n = s ≫ Mφ φ := by
  classical
  by_cases h : Nonempty (DegRep S s)
  · obtain ⟨r⟩ := h
    have := r.he
    rw [← r.h, kpt_deg φ S r.hb r.e r.i, val_matching]
  · simp only [kpt, h, ↓reduceDIte]
    exact (exists_lift_of_etale (matchingHom K n) (s ≫ Mφ φ)
      ((matchingHom K n).surjective ((s ≫ Mφ φ) (Classical.arbitrary _))).choose
      ((matchingHom K n).surjective _).choose_spec).choose_spec

variable [IsSeparated (matchingHom K n)] [IsLocallyNoetherian X]

/-- The rigid neighbourhood of `s`: the marked component of `M ×_{M K} K_{n+1}` at
`(s, k(s))`. -/
def nbhdK (s : Spec (.of Ω) ⟶ (M V).left) :
    StableAdams.AlgebraicPermutativeCategories.SepEtaleNbhd Ω s :=
  haveI := isLocallyNoetherian_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhd (pullback.fst (Mφ φ) (matchingHom K n))
    (pullback.lift s (kpt φ S s) (kpt_matching φ S s).symm) s (pullback.lift_fst _ _ _)

/-- **The lifting cover into `K`.** -/
def toKLC : LiftCover S :=
  haveI := isLocallyNoetherian_M S
  { A := ⟨nbhdK φ S⟩
    a := fun hb e he i => StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift _ _ _ (pullback.lift_fst _ _ _)
      (pullback.lift (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (cone V hb e).left)
        (Sigma.ι _ i ≫ (S.decomp _ hb).iso.inv ≫ (φ.app (op ⟨_, hb⟩)).left ≫
          (Kdeg K hb e).left) (by simp only [Category.assoc, degen_matching_left]))
      ((S.decomp _ hb).u i) (by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
          simp only [Decomp.mark, Category.assoc]
        · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, kpt_deg φ S hb e i]
          simp only [val, Decomp.mark, Category.assoc])
    a_p := fun hb e he i => (StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc _ _ _
      (pullback.lift_fst _ _ _) _ _ _ _).trans (pullback.lift_fst _ _ _)
    a_pt := fun hb e he i => StableAdams.AlgebraicPermutativeCategories.RigidCover.pt_compNbhdLift _ _ _ _ _ _ _ }

/-- The inclusion of the neighbourhood of `s` into `M ×_{M K} K_{n+1}`. -/
def ιK (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdK φ S s).U ⟶ pullback (Mφ φ) (matchingHom K n) :=
  haveI := isLocallyNoetherian_M S
  StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdι (pullback.fst (Mφ φ) (matchingHom K n))
    (pullback.lift s (kpt φ S s) (kpt_matching φ S s).symm) s (pullback.lift_fst _ _ _)

lemma nbhdK_p (s : Spec (.of Ω) ⟶ (M V).left) :
    (nbhdK φ S s).p = ιK φ S s ≫ pullback.fst _ _ := rfl

/-- The map from the new term to `K_{n+1}` on underlying schemes. -/
def descK : (toKLC φ S).A.total ⟶ (K.obj (op ⦋n + 1⦌)).left :=
  Sigma.desc fun s => ιK φ S s ≫ pullback.snd (Mφ φ) (matchingHom K n)

lemma descK_matching :
    descK φ S ≫ matchingHom K n = (toKLC φ S).A.totalMap ≫ Mφ φ := by
  refine Sigma.hom_ext _ _ fun s => ?_
  rw [descK, Sigma.ι_desc_assoc]
  exact (Category.assoc _ _ _).trans ((congrArg (ιK φ S s ≫ ·) pullback.condition.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Mφ φ)
      (StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap (toKLC φ S).A s).symm).trans (Category.assoc _ _ _))))

/-- The new component of the map to `K`. -/
def psiK : Ynew (toKLC φ S) ⟶ K.obj (op ⦋n + 1⦌) :=
  Over.homMk (descK φ S) (by
    have hw := Over.w (((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌))
    have hM := Over.w ((coskMap φ).app (op ⦋n + 1⦌))
    change descK φ S ≫ (K.obj (op ⦋n + 1⦌)).hom = (toKLC φ S).A.totalMap ≫ (M V).hom
    exact (congrArg (descK φ S ≫ ·) hw.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (descK_matching φ S)).trans ((Category.assoc _ _ _).trans
        (congrArg ((toKLC φ S).A.totalMap ≫ ·) hM)))))

lemma psiK_unit : psiK φ S ≫ ((SimplicialObject.coskAdj n).unit.app K).app (op ⦋n + 1⦌) =
    mO (toKLC φ S) ≫ (coskMap φ).app (op ⦋n + 1⦌) :=
  Over.OverMorphism.ext (descK_matching φ S)

lemma psiK_face (hS : S.Pointed) {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ ⦋n + 1⦌) :
    psiK φ S ≫ OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K)
      (by omega) le_rfl β =
      (data (toKLC φ S) hS).m ≫ (data (toKLC φ S) hS).π hb β ≫ OneStep.Data.φa φ hb := by
  have h1 := coskAdj_unit_π K hb β
  have h2 := coskMap_π φ (m := ⦋n + 1⦌) hb β
  change psiK φ S ≫ K.map β.op = mO (toKLC φ S) ≫ π V hb β ≫ φ.app (op ⟨b, hb⟩)
  exact (congrArg (psiK φ S ≫ ·) h1.symm).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ π _ hb β) (psiK_unit φ S)).trans ((Category.assoc _ _ _).trans
      (congrArg (mO (toKLC φ S) ≫ ·) h2))))

lemma psiK_degen (hS : S.Pointed) {b : SimplexCategory} (hb : b.len ≤ n) (e : ⦋n + 1⦌ ⟶ b)
    (he : Epi e) :
    (data (toKLC φ S) hS).lift hb e he ≫ psiK φ S = OneStep.Data.φa φ hb ≫
      OneStep.Data.Wm (W := (SimplicialObject.truncation (n + 1)).obj K) le_rfl (by omega) e := by
  change liftE (toKLC φ S) hb e he ≫ psiK φ S = φ.app (op ⟨b, hb⟩) ≫ Kdeg K hb e
  apply Over.OverMorphism.ext
  change liftL (toKLC φ S) hb e he ≫ descK φ S = (φ.app (op ⟨b, hb⟩)).left ≫ (Kdeg K hb e).left
  rw [← cancel_epi (S.decomp b.len hb).iso.inv]
  have e1 : (S.decomp b.len hb).iso.inv ≫ liftL (toKLC φ S) hb e he =
      Sigma.desc fun i => (toKLC φ S).a hb e he i ≫
        Sigma.ι (fun x => ((toKLC φ S).A.nbhd x).U) _ := by
    rw [liftL, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, e1]
  refine Sigma.hom_ext _ _ fun i => ?_
  rw [Sigma.ι_desc_assoc, Category.assoc, descK, Sigma.ι_desc]
  have := isLocallyNoetherian_M S
  dsimp only [toKLC, ιK]
  exact (StableAdams.AlgebraicPermutativeCategories.RigidCover.compNbhdLift_fac_assoc _ _ _ (pullback.lift_fst _ _ _) _
    ((S.decomp b.len hb).u i) _ _).trans (pullback.lift_snd _ _ _)

/-- **The extended map to `K`.** -/
def φnextK (hS : S.Pointed) : Zext (toKLC φ S) hS ⟶ (SimplicialObject.truncation (n + 1)).obj K :=
  (data (toKLC φ S) hS).extendHom (W := (SimplicialObject.truncation (n + 1)).obj K) φ (psiK φ S)
    (fun hb β => psiK_face φ S hS hb β) (fun hb e he => psiK_degen φ S hS hb e he)

lemma trunc_φnextK (hS : S.Pointed) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (φnextK φ S hS) =
      eqToHom (trunc_Zext (toKLC φ S) hS) ≫ φ :=
  (data (toKLC φ S) hS).trunc_map_extendHom (W := (SimplicialObject.truncation (n + 1)).obj K)
    φ (psiK φ S) (fun hb β => psiK_face φ S hS hb β) (fun hb e he => psiK_degen φ S hS hb e he)

end RigidToHypercover

namespace RigidToHypercover

open RigidCofiltered

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}} (K : SimplicialObject (Over X))

/-- The base map of `0`-truncated objects from a rigid cover mapping to `K₀`. -/
def baseHomK (A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) (f : Over.mk A₀.totalMap ⟶ K.obj (op ⦋0⦌)) :
    V₀A A₀ ⟶ (SimplicialObject.truncation 0).obj K where
  app x := f ≫ eqToHom (congrArg (fun y => ((SimplicialObject.truncation 0).obj K).obj y)
    (zero_obj x).symm)
  naturality x y g := by
    obtain rfl := zero_obj x
    obtain rfl := zero_obj y
    have : g = 𝟙 _ := Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (Subsingleton.elim _ _))
    subst this
    simp

/-- A pointed stage with a map to `K`. -/
structure KStage (n : ℕ) where
  /-- The truncated simplicial object. -/
  V : SimplicialObject.Truncated (Over X) n
  /-- The stage. -/
  S : Stage Ω n V
  hS : S.Pointed
  /-- The map to `K`. -/
  φ : V ⟶ (SimplicialObject.truncation n).obj K

variable [IsSepClosed Ω] [IsLocallyNoetherian X] [∀ n, Etale (matchingHom K n)]
  [∀ n, Surjective (matchingHom K n)] [∀ n, IsSeparated (matchingHom K n)]

variable {K} in
/-- The one-step extension of a stage with a map to `K`. -/
def KStage.next {n : ℕ} (P : KStage (Ω := Ω) K n) : KStage (Ω := Ω) K (n + 1) :=
  ⟨Zext (toKLC P.φ P.S) P.hS, Snext _ P.hS, Snext_pointed _ P.hS, φnextK P.φ P.S P.hS⟩

variable [Etale (K.obj (op ⦋0⦌)).hom] [Surjective (K.obj (op ⦋0⦌)).hom]

omit [∀ n, Etale (matchingHom K n)] [∀ n, Surjective (matchingHom K n)]
  [∀ n, IsSeparated (matchingHom K n)] in
lemma exists_base : ∃ (A₀ : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X), Nonempty (Over.mk A₀.totalMap ⟶ K.obj (op ⦋0⦌)) := by
  obtain ⟨A, σ, a, ha⟩ := RigidCover.exists_refinement (Ω := Ω)
    (fun _ : PUnit.{u + 1} => (K.obj (op ⦋0⦌)).left) (fun _ => (K.obj (op ⦋0⦌)).hom)
    (fun z => ⟨PUnit.unit, (K.obj (op ⦋0⦌)).hom.surjective z⟩)
  exact ⟨A, ⟨Over.homMk (Sigma.desc a) (by
    refine Sigma.hom_ext _ _ fun x => ?_
    rw [Sigma.ι_desc_assoc, ha]
    exact (StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap A x).symm)⟩⟩

/-- The base stage. -/
def baseK : KStage (Ω := Ω) K 0 :=
  ⟨V₀A (exists_base (Ω := Ω) K).choose, S₀A _, S₀A_pointed _,
    baseHomK K _ (exists_base (Ω := Ω) K).choose_spec.some⟩

/-- The sequence of stages. -/
def kseq : (n : ℕ) → KStage (Ω := Ω) K n :=
  Nat.rec (motive := fun n => KStage (Ω := Ω) K n) (baseK K) fun _ P => P.next

/-- The tower. -/
def ktower : SimplicialObject.TruncatedTower (Over X) where
  level n := (kseq (Ω := Ω) K n).V
  trunc_level_succ n := trunc_Zext _ (kseq (Ω := Ω) K n).hS

/-- The assembled simplicial object. -/
abbrev KK : SimplicialObject (Over X) := (ktower (Ω := Ω) K).assemble

lemma kpK (n : ℕ) : (kseq (Ω := Ω) K n).V = (SimplicialObject.truncation n).obj (KK (Ω := Ω) K) :=
  ((ktower (Ω := Ω) K).truncation_obj_assemble n).symm

/-- The stages of the truncations. -/
def ksK (n : ℕ) : Stage Ω n ((SimplicialObject.truncation n).obj (KK (Ω := Ω) K)) :=
  kpK (Ω := Ω) K n ▸ (kseq (Ω := Ω) K n).S

lemma ksK_pointed (n : ℕ) : (ksK (Ω := Ω) K n).Pointed := by
  unfold ksK
  exact (Stage.pointed_transport (kpK (Ω := Ω) K n) _).2 (kseq (Ω := Ω) K n).hS

lemma ksK_succ_decomp (n b : ℕ) (hb : b ≤ n) :
    (ksK (Ω := Ω) K (n + 1)).decomp b (by omega) = (ksK (Ω := Ω) K n).decomp b hb := by
  unfold ksK
  exact RigidExistence.decomp_next (toKLC (kseq (Ω := Ω) K n).φ (kseq (Ω := Ω) K n).S)
    (kseq (Ω := Ω) K n).hS (kpK (Ω := Ω) K (n + 1)) (kpK (Ω := Ω) K n) b hb

lemma ksK_decomp (n b : ℕ) (hb : b ≤ n) :
    (ksK (Ω := Ω) K n).decomp b hb = (ksK (Ω := Ω) K b).decomp b le_rfl := by
  induction n, hb using Nat.le_induction with
  | base => rfl
  | succ m hbm ih => rw [ksK_succ_decomp K m b hbm, ih]

/-- The maps of truncations to `K`. -/
def kφ (n : ℕ) : (SimplicialObject.truncation n).obj (KK (Ω := Ω) K) ⟶
    (SimplicialObject.truncation n).obj K :=
  eqToHom (kpK (Ω := Ω) K n).symm ≫ (kseq (Ω := Ω) K n).φ

lemma kφ_coherent (n : ℕ) :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).map (kφ (Ω := Ω) K (n + 1)) =
      kφ (Ω := Ω) K n := by
  rw [kφ, kφ, Functor.map_comp, eqToHom_map]
  erw [trunc_φnextK]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (eqToHom_trans _ _))

/-- **The pointed rigid hypercovering refining `K`.** -/
def refiningHypercover : RigidHypercover Ω X where
  W := KK (Ω := Ω) K
  A₀ := (ksK (Ω := Ω) K 0).c₀.A
  e₀ := (ksK (Ω := Ω) K 0).c₀.e
  w₀ := (ksK (Ω := Ω) K 0).c₀.w
  A n := ((ksK (Ω := Ω) K (n + 1)).c n le_rfl).A
  e n := ((ksK (Ω := Ω) K (n + 1)).c n le_rfl).e
  w n := ((ksK (Ω := Ω) K (n + 1)).c n le_rfl).w.trans (congrArg CommaMorphism.left
    (SimplicialObject.Truncated.truncCoskUnit_app_eq_coskAdj_unit_app (show n ≤ n + 1 by omega)
      le_rfl (KK (Ω := Ω) K)))

lemma refiningHypercover_decomp (j : ℕ) :
    (refiningHypercover (Ω := Ω) K).decomp j = (ksK (Ω := Ω) K j).decomp j le_rfl := by
  match j with
  | 0 => rfl
  | k + 1 => rfl

lemma refiningHypercover_pointed : (refiningHypercover (Ω := Ω) K).Pointed := by
  intro j b e he t ht
  have hbj : b ≤ j := SimplexCategory.le_of_epi e
  rw [refiningHypercover_decomp, ← ksK_decomp K j b hbj] at ht
  rw [refiningHypercover_decomp]
  exact ksK_pointed K j j b le_rfl hbj e he t ht

/-- The refinement map. -/
def refiningMap : (refiningHypercover (Ω := Ω) K).W ⟶ K :=
  towerHom (fun n => kφ (Ω := Ω) K n) (kφ_coherent K)

end RigidToHypercover

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

/-- **Pointed rigid hypercoverings refine étale hypercoverings with separated matching maps.**
For `Ω` separably closed and `X` locally noetherian, if `K₀ ⟶ X` is étale surjective and every
matching map of `K` is étale, surjective and separated, some pointed rigid hypercovering maps to
`K` over `X`. -/
theorem RigidHypercover.exists_pointed_hom [IsSepClosed Ω] [IsLocallyNoetherian X]
    (K : SimplicialObject (Over X)) [Etale (K.obj (op ⦋0⦌)).hom]
    [Surjective (K.obj (op ⦋0⦌)).hom] [∀ n, Etale (matchingHom K n)]
    [∀ n, Surjective (matchingHom K n)] [∀ n, IsSeparated (matchingHom K n)] :
    ∃ R : RigidHypercover Ω X, R.Pointed ∧ Nonempty (R.W ⟶ K) :=
  ⟨RigidToHypercover.refiningHypercover K, RigidToHypercover.refiningHypercover_pointed K,
    ⟨RigidToHypercover.refiningMap K⟩⟩

lemma etale_surjective_of_singleton_mem {T S : Scheme.{u}} (f : T ⟶ S)
    (h : Presieve.singleton f ∈ Scheme.etalePretopology S) : Etale f ∧ Surjective f :=
  have h' := (Scheme.singleton_mem_precoverage_iff (P := @Etale) f).1 h
  ⟨h'.2, ⟨h'.1⟩⟩

end StableAdams.EtaleHomotopyType
