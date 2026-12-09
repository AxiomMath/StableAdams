module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.PointCategory
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The algebraic May construction: representing schemes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace StableAdams.AlgebraicPermutativeCategories

namespace GradedPermCat

variable {B : Scheme.{0}} (P : GradedPermCat (Over B)) (s : SimplexCategoryᵒᵖ) (n : ℕ)

/-- The all-rank object scheme as an object over `B`. -/
noncomputable abbrev TOo : Over B := Over.mk (P.pO s)

/-- The all-rank arrow scheme as an object over `B`. -/
noncomputable abbrev TMo : Over B := Over.mk (P.pM s)

/-- The strict permutative category of points of a test object over `B`. -/
noncomputable abbrev PC (T : Over B) : StrictPermCat.{0} := P.pointCatW s T.hom

variable {P s}

/-- A map into `O` over `B` as a point. -/
noncomputable def ptO {T : Over B} (f : T ⟶ P.TOo s) : (P.PC s T).Ob := ⟨f.left, Over.w f⟩

/-- A point as a map into `O` over `B`. -/
noncomputable def ofPtO {T : Over B} (x : (P.PC s T).Ob) : T ⟶ P.TOo s := Over.homMk x.1 x.2

/-- A map into `M` over `B` as a point. -/
noncomputable def ptM {T : Over B} (f : T ⟶ P.TMo s) : (P.PC s T).Mor := ⟨f.left, Over.w f⟩

/-- A point as a map into `M` over `B`. -/
noncomputable def ofPtM {T : Over B} (x : (P.PC s T).Mor) : T ⟶ P.TMo s := Over.homMk x.1 x.2

@[simp] lemma ptO_ofPtO {T : Over B} (x : (P.PC s T).Ob) : ptO (ofPtO x) = x := rfl

@[simp] lemma ptM_ofPtM {T : Over B} (x : (P.PC s T).Mor) : ptM (ofPtM x) = x := rfl

lemma ofPtO_injective {T : Over B} {x y : (P.PC s T).Ob} (h : ofPtO x = ofPtO y) : x = y := by
  rw [← ptO_ofPtO x, h, ptO_ofPtO]

lemma ofPtM_injective {T : Over B} {x y : (P.PC s T).Mor} (h : ofPtM x = ofPtM y) : x = y := by
  rw [← ptM_ofPtM x, h, ptM_ofPtM]

variable (P s) in
/-- Base change of points along a map of objects over `B`. -/
noncomputable abbrev bc {T T' : Over B} (u : T' ⟶ T) : StrictPermFunctor (P.PC s T) (P.PC s T') :=
  P.baseChangeW s T.hom u.left (Over.w u)

lemma ptO_comp {T T' : Over B} (u : T' ⟶ T) (f : T ⟶ P.TOo s) : ptO (u ≫ f) = (P.bc s u).obj (ptO f) := rfl

lemma ptM_comp {T T' : Over B} (u : T' ⟶ T) (f : T ⟶ P.TMo s) : ptM (u ≫ f) = (P.bc s u).map (ptM f) := rfl

lemma comp_ofPtO {T T' : Over B} (u : T' ⟶ T) (x : (P.PC s T).Ob) : u ≫ ofPtO x = ofPtO ((P.bc s u).obj x) := by
  apply Over.OverMorphism.ext; rfl

lemma comp_ofPtM {T T' : Over B} (u : T' ⟶ T) (x : (P.PC s T).Mor) : u ≫ ofPtM x = ofPtM ((P.bc s u).map x) := by
  apply Over.OverMorphism.ext; rfl

/-! ### Index sets -/

/-- Disjoint pairs of subsets. -/
abbrev DP (n : ℕ) : Type := {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2}

/-- Pairwise disjoint triples of subsets. -/
abbrev TPi (n : ℕ) : Type :=
  {x : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) //
    Disjoint x.1 x.2.1 ∧ Disjoint x.1 x.2.2 ∧ Disjoint x.2.1 x.2.2}

/-- The disjoint pair `(S, T)`. -/
abbrev dp {n : ℕ} (S T : Finset (Fin n)) (h : Disjoint S T) : DP n := ⟨(S, T), h⟩

/-! ### The data scheme `P₀` -/

variable (P s) in
/-- The data scheme `P₀ = ∏_S O × ∏_{S ∩ T = ∅} M` over `B`. -/
noncomputable abbrev P0 : Over B :=
  (∏ᶜ fun _ : Finset (Fin n) => P.TOo s) ⊗ (∏ᶜ fun _ : DP n => P.TMo s)

variable {n}

/-- The subset objects of a point of `P₀`. -/
noncomputable def aD {T : Over B} (y : T ⟶ P.P0 s n) (S : Finset (Fin n)) : (P.PC s T).Ob :=
  ptO (y ≫ fst _ _ ≫ Pi.π _ S)

/-- The comparison arrows of a point of `P₀`. -/
noncomputable def iD {T : Over B} (y : T ⟶ P.P0 s n) (p : DP n) : (P.PC s T).Mor :=
  ptM (y ≫ snd _ _ ≫ Pi.π _ p)

lemma aD_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.P0 s n) (S : Finset (Fin n)) :
    aD (u ≫ y) S = (P.bc s u).obj (aD y S) := by
  simp only [aD, Category.assoc]; rfl

lemma iD_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.P0 s n) (p : DP n) :
    iD (u ≫ y) p = (P.bc s u).map (iD y p) := by
  simp only [iD, Category.assoc]; rfl

lemma comp_piLift {J : Type} [Finite J] {X : J → Over B} {T T' : Over B} (u : T' ⟶ T)
    (g : ∀ j, T ⟶ X j) : u ≫ Pi.lift g = Pi.lift fun j => u ≫ g j :=
  Pi.hom_ext _ _ fun j => by simp

/-! ### Stage one: the equations not involving composition -/

/-- The equations on object data not involving composition. -/
structure Stage1 {𝒜 : StrictPermCat.{0}} (a : Finset (Fin n) → 𝒜.Ob) (i : DP n → 𝒜.Mor) : Prop where
  hs : ∀ p : DP n, 𝒜.src (i p) = a (p.1.1 ∪ p.1.2)
  ht : ∀ p : DP n, 𝒜.tgt (i p) = 𝒜.tensorOb (a p.1.1) (a p.1.2)
  he : a ∅ = 𝒜.unit
  hl : ∀ S, i (dp ∅ S (Finset.disjoint_empty_left S)) = 𝒜.ident (a S)
  hr : ∀ S, i (dp S ∅ (Finset.disjoint_empty_right S)) = 𝒜.ident (a S)

lemma Stage1.map {𝒜 𝒜' : StrictPermCat.{0}} (F : StrictPermFunctor 𝒜 𝒜') {a : Finset (Fin n) → 𝒜.Ob}
    {i : DP n → 𝒜.Mor} (h : Stage1 a i) : Stage1 (fun S => F.obj (a S)) (fun p => F.map (i p)) where
  hs p := by rw [F.map_src, h.hs]
  ht p := by rw [F.map_tgt, h.ht, F.obj_tensor]
  he := by rw [h.he, F.obj_unit]
  hl S := by rw [h.hl, F.map_ident]
  hr S := by rw [h.hr, F.map_ident]

variable (P s n) in
/-- The target of the stage-one equations. -/
noncomputable abbrev Q1 : Over B :=
  (∏ᶜ fun _ : DP n => P.TOo s) ⊗ ((∏ᶜ fun _ : DP n => P.TOo s) ⊗ (P.TOo s ⊗
    ((∏ᶜ fun _ : Finset (Fin n) => P.TMo s) ⊗ (∏ᶜ fun _ : Finset (Fin n) => P.TMo s))))

/-- The left sides of the stage-one equations. -/
noncomputable def L1 {T : Over B} (a : Finset (Fin n) → (P.PC s T).Ob) (i : DP n → (P.PC s T).Mor) :
    T ⟶ P.Q1 s n :=
  lift (Pi.lift fun p => ofPtO ((P.PC s T).src (i p)))
    (lift (Pi.lift fun p => ofPtO ((P.PC s T).tgt (i p)))
      (lift (ofPtO (a ∅))
        (lift (Pi.lift fun S => ofPtM (i (dp ∅ S (Finset.disjoint_empty_left S))))
          (Pi.lift fun S => ofPtM (i (dp S ∅ (Finset.disjoint_empty_right S)))))))

/-- The right sides of the stage-one equations. -/
noncomputable def R1 {T : Over B} (a : Finset (Fin n) → (P.PC s T).Ob) (_i : DP n → (P.PC s T).Mor) :
    T ⟶ P.Q1 s n :=
  lift (Pi.lift fun p => ofPtO (a (p.1.1 ∪ p.1.2)))
    (lift (Pi.lift fun p => ofPtO ((P.PC s T).tensorOb (a p.1.1) (a p.1.2)))
      (lift (ofPtO (P.PC s T).unit)
        (lift (Pi.lift fun S => ofPtM ((P.PC s T).ident (a S)))
          (Pi.lift fun S => ofPtM ((P.PC s T).ident (a S))))))

lemma L1_eq_R1_iff {T : Over B} (a : Finset (Fin n) → (P.PC s T).Ob) (i : DP n → (P.PC s T).Mor) :
    L1 a i = R1 a i ↔ Stage1 a i := by
  constructor
  · intro h
    have h1 := congrArg (· ≫ fst _ _) h
    have h2 := congrArg (· ≫ snd _ _ ≫ fst _ _) h
    have h3 := congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) h
    have h4 := congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) h
    have h5 := congrArg (· ≫ snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ snd _ _) h
    simp only [L1, R1, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd] at h1 h2 h3 h4 h5
    refine ⟨fun p => ?_, fun p => ?_, ofPtO_injective h3, fun S => ?_, fun S => ?_⟩
    · exact ofPtO_injective (by simpa using congrArg (· ≫ Pi.π _ p) h1)
    · exact ofPtO_injective (by simpa using congrArg (· ≫ Pi.π _ p) h2)
    · exact ofPtM_injective (by simpa using congrArg (· ≫ Pi.π _ S) h4)
    · exact ofPtM_injective (by simpa using congrArg (· ≫ Pi.π _ S) h5)
  · intro h
    simp only [L1, R1, h.hs, h.ht, h.he, h.hl, h.hr]

lemma comp_L1 {T T' : Over B} (u : T' ⟶ T) (a : Finset (Fin n) → (P.PC s T).Ob)
    (i : DP n → (P.PC s T).Mor) :
    u ≫ L1 a i = L1 (fun S => (P.bc s u).obj (a S)) (fun p => (P.bc s u).map (i p)) := by
  simp only [L1, comp_lift, comp_piLift, comp_ofPtO, comp_ofPtM, StrictPermFunctor.map_src,
    StrictPermFunctor.map_tgt]

lemma comp_R1 {T T' : Over B} (u : T' ⟶ T) (a : Finset (Fin n) → (P.PC s T).Ob)
    (i : DP n → (P.PC s T).Mor) :
    u ≫ R1 a i = R1 (fun S => (P.bc s u).obj (a S)) (fun p => (P.bc s u).map (i p)) := by
  simp only [R1, comp_lift, comp_piLift, comp_ofPtO, comp_ofPtM, StrictPermFunctor.map_ident,
    StrictPermFunctor.obj_tensor, StrictPermFunctor.obj_unit]

variable (P s n) in
/-- The left stage-one map on `P₀`. -/
noncomputable abbrev u1 : P.P0 s n ⟶ P.Q1 s n := L1 (aD (𝟙 _)) (iD (𝟙 _))

variable (P s n) in
/-- The right stage-one map on `P₀`. -/
noncomputable abbrev v1 : P.P0 s n ⟶ P.Q1 s n := R1 (aD (𝟙 _)) (iD (𝟙 _))

lemma comp_u1 {T : Over B} (z : T ⟶ P.P0 s n) : z ≫ P.u1 s n = L1 (aD z) (iD z) := by
  rw [u1, comp_L1]
  simp only [← aD_comp, ← iD_comp, Category.comp_id]

lemma comp_v1 {T : Over B} (z : T ⟶ P.P0 s n) : z ≫ P.v1 s n = R1 (aD z) (iD z) := by
  rw [v1, comp_R1]
  simp only [← aD_comp, ← iD_comp, Category.comp_id]

lemma stage1_iff {T : Over B} (z : T ⟶ P.P0 s n) :
    z ≫ P.u1 s n = z ≫ P.v1 s n ↔ Stage1 (aD z) (iD z) := by
  rw [comp_u1, comp_v1, L1_eq_R1_iff]

variable (P s n) in
/-- The stage-one equalizer `E₁ ⊆ P₀`. -/
noncomputable abbrev E1 : Over B := equalizer (P.u1 s n) (P.v1 s n)

variable (P s n) in
/-- The inclusion `E₁ ⟶ P₀`. -/
noncomputable abbrev e1 : P.E1 s n ⟶ P.P0 s n := equalizer.ι _ _

lemma stage1_e1 {T : Over B} (y : T ⟶ P.E1 s n) : Stage1 (aD (y ≫ P.e1 s n)) (iD (y ≫ P.e1 s n)) := by
  rw [← stage1_iff, Category.assoc, Category.assoc, equalizer.condition]

lemma stage1_e1' : Stage1 (aD (P.e1 s n)) (iD (P.e1 s n)) :=
  (stage1_iff _).mp (equalizer.condition (P.u1 s n) (P.v1 s n))

/-! ### Stage two: the coherence equations -/

section stage2

variable {𝒜 : StrictPermCat.{0}} {a : Finset (Fin n) → 𝒜.Ob} {i : DP n → 𝒜.Mor}

/-- The left side of the associativity coherence `i_{R∪S,T}(i_{R,S} ⊗ 1)`. -/
def cohL (h : Stage1 a i) (x : TPi n) : 𝒜.Mor :=
  𝒜.comp (i (dp (x.1.1 ∪ x.1.2.1) x.1.2.2 (Finset.disjoint_union_left.mpr ⟨x.2.2.1, x.2.2.2⟩)))
    (𝒜.tensorMor (i (dp x.1.1 x.1.2.1 x.2.1)) (𝒜.ident (a x.1.2.2)))
    (by rw [h.ht, 𝒜.src_tensor, h.hs, 𝒜.src_ident])

/-- The right side of the associativity coherence `i_{R,S∪T}(1 ⊗ i_{S,T})`. -/
def cohR (h : Stage1 a i) (x : TPi n) : 𝒜.Mor :=
  𝒜.comp (i (dp x.1.1 (x.1.2.1 ∪ x.1.2.2) (Finset.disjoint_union_right.mpr ⟨x.2.1, x.2.2.1⟩)))
    (𝒜.tensorMor (𝒜.ident (a x.1.1)) (i (dp x.1.2.1 x.1.2.2 x.2.2.2)))
    (by rw [h.ht, 𝒜.src_tensor, 𝒜.src_ident, h.hs])

/-- The left side of the symmetry coherence `i_{S,T} σ(a_S, a_T)`. -/
def symL (h : Stage1 a i) (p : DP n) : 𝒜.Mor :=
  𝒜.comp (i p) (𝒜.sym (a p.1.1) (a p.1.2)) (by rw [h.ht, 𝒜.src_sym])

variable (i) in
/-- The right side of the symmetry coherence `i_{T,S}`. -/
def symR (p : DP n) : 𝒜.Mor := i (dp p.1.2 p.1.1 p.2.symm)

/-- The coherence equations. -/
structure Stage2 (h : Stage1 a i) : Prop where
  coh : ∀ x, cohL h x = cohR h x
  sym : ∀ p, symL h p = symR i p

variable {𝒜' : StrictPermCat.{0}} (F : StrictPermFunctor 𝒜 𝒜')

lemma map_cohL (h : Stage1 a i) (x : TPi n) : F.map (cohL h x) = cohL (h.map F) x := by
  rw [cohL, cohL, F.map_comp, 𝒜'.comp_eq rfl (F.map_tensor _ _), 𝒜'.comp_eq rfl
    (congrArg (𝒜'.tensorMor _) (F.map_ident _))]

lemma map_cohR (h : Stage1 a i) (x : TPi n) : F.map (cohR h x) = cohR (h.map F) x := by
  rw [cohR, cohR, F.map_comp, 𝒜'.comp_eq rfl (F.map_tensor _ _), 𝒜'.comp_eq rfl
    (congrArg (𝒜'.tensorMor · _) (F.map_ident _))]

lemma map_symL (h : Stage1 a i) (p : DP n) : F.map (symL h p) = symL (h.map F) p := by
  rw [symL, symL, F.map_comp, 𝒜'.comp_eq rfl (F.map_sym _ _)]

lemma map_symR (p : DP n) : F.map (symR i p) = symR (fun p => F.map (i p)) p := rfl

end stage2

variable (P s n) in
/-- The target of the stage-two equations. -/
noncomputable abbrev Q2 : Over B := (∏ᶜ fun _ : TPi n => P.TMo s) ⊗ (∏ᶜ fun _ : DP n => P.TMo s)

/-- The left sides of the stage-two equations. -/
noncomputable def L2 {T : Over B} {a : Finset (Fin n) → (P.PC s T).Ob} {i : DP n → (P.PC s T).Mor}
    (h : Stage1 a i) : T ⟶ P.Q2 s n :=
  lift (Pi.lift fun x => ofPtM (cohL h x)) (Pi.lift fun p => ofPtM (symL h p))

/-- The right sides of the stage-two equations. -/
noncomputable def R2 {T : Over B} {a : Finset (Fin n) → (P.PC s T).Ob} {i : DP n → (P.PC s T).Mor}
    (h : Stage1 a i) : T ⟶ P.Q2 s n :=
  lift (Pi.lift fun x => ofPtM (cohR h x)) (Pi.lift fun p => ofPtM (symR i p))

lemma L2_eq_R2_iff {T : Over B} {a : Finset (Fin n) → (P.PC s T).Ob} {i : DP n → (P.PC s T).Mor}
    (h : Stage1 a i) : L2 h = R2 h ↔ Stage2 h := by
  constructor
  · intro e
    have h1 := congrArg (· ≫ fst _ _) e
    have h2 := congrArg (· ≫ snd _ _) e
    simp only [L2, R2, lift_fst, lift_snd] at h1 h2
    exact ⟨fun x => ofPtM_injective (by simpa using congrArg (· ≫ Pi.π _ x) h1),
      fun p => ofPtM_injective (by simpa using congrArg (· ≫ Pi.π _ p) h2)⟩
  · intro e
    simp only [L2, R2, e.coh, e.sym]

lemma L2_congr {T : Over B} {a a' : Finset (Fin n) → (P.PC s T).Ob} {i i' : DP n → (P.PC s T).Mor}
    (h : Stage1 a i) (h' : Stage1 a' i') (ea : a = a') (ei : i = i') : L2 h = L2 h' := by
  subst ea ei; rfl

lemma R2_congr {T : Over B} {a a' : Finset (Fin n) → (P.PC s T).Ob} {i i' : DP n → (P.PC s T).Mor}
    (h : Stage1 a i) (h' : Stage1 a' i') (ea : a = a') (ei : i = i') : R2 h = R2 h' := by
  subst ea ei; rfl

lemma comp_L2 {T T' : Over B} (u : T' ⟶ T) {a : Finset (Fin n) → (P.PC s T).Ob}
    {i : DP n → (P.PC s T).Mor} (h : Stage1 a i) : u ≫ L2 h = L2 (h.map (P.bc s u)) := by
  simp only [L2, comp_lift, comp_piLift, comp_ofPtM, map_cohL, map_symL]

lemma comp_R2 {T T' : Over B} (u : T' ⟶ T) {a : Finset (Fin n) → (P.PC s T).Ob}
    {i : DP n → (P.PC s T).Mor} (h : Stage1 a i) : u ≫ R2 h = R2 (h.map (P.bc s u)) := by
  simp only [R2, comp_lift, comp_piLift, comp_ofPtM, map_cohR, map_symR]

variable (P s n) in
/-- The left stage-two map on `E₁`. -/
noncomputable abbrev u2 : P.E1 s n ⟶ P.Q2 s n := L2 (stage1_e1' (P := P) (s := s) (n := n))

variable (P s n) in
/-- The right stage-two map on `E₁`. -/
noncomputable abbrev v2 : P.E1 s n ⟶ P.Q2 s n := R2 (stage1_e1' (P := P) (s := s) (n := n))

lemma comp_u2 {T : Over B} (y : T ⟶ P.E1 s n) : y ≫ P.u2 s n = L2 (stage1_e1 y) := by
  rw [u2, comp_L2]
  exact L2_congr _ _ (funext fun S => (aD_comp _ _ _).symm) (funext fun p => (iD_comp _ _ _).symm)

lemma comp_v2 {T : Over B} (y : T ⟶ P.E1 s n) : y ≫ P.v2 s n = R2 (stage1_e1 y) := by
  rw [v2, comp_R2]
  exact R2_congr _ _ (funext fun S => (aD_comp _ _ _).symm) (funext fun p => (iD_comp _ _ _).symm)

lemma stage2_iff {T : Over B} (y : T ⟶ P.E1 s n) :
    y ≫ P.u2 s n = y ≫ P.v2 s n ↔ Stage2 (stage1_e1 y) := by
  rw [comp_u2, comp_v2, L2_eq_R2_iff]

variable (P s n) in
/-- The object scheme `Ob 𝒜(n)` over `B`. -/
noncomputable abbrev MayObS : Over B := equalizer (P.u2 s n) (P.v2 s n)

variable (P s n) in
/-- The inclusion `Ob 𝒜(n) ⟶ E₁`. -/
noncomputable abbrev e2 : P.MayObS s n ⟶ P.E1 s n := equalizer.ι _ _

lemma stage2_e2 {T : Over B} (y : T ⟶ P.MayObS s n) : Stage2 (stage1_e1 (y ≫ P.e2 s n)) := by
  rw [← stage2_iff, Category.assoc, Category.assoc, equalizer.condition]

/-- The May object of a point of `Ob 𝒜(n)`. -/
noncomputable def obOf {T : Over B} (y : T ⟶ P.MayObS s n) : MayOb (P.PC s T) n where
  a := aD ((y ≫ P.e2 s n) ≫ P.e1 s n)
  i S T h := iD ((y ≫ P.e2 s n) ≫ P.e1 s n) (dp S T h)
  src_i S T h := (stage1_e1 (y ≫ P.e2 s n)).hs (dp S T h)
  tgt_i S T h := (stage1_e1 (y ≫ P.e2 s n)).ht (dp S T h)
  a_empty := (stage1_e1 (y ≫ P.e2 s n)).he
  i_empty_left := (stage1_e1 (y ≫ P.e2 s n)).hl
  i_empty_right := (stage1_e1 (y ≫ P.e2 s n)).hr
  iso_i _ _ _ := isIso_pointW _
  coh R S T hRS hRT hST := (stage2_e2 y).coh ⟨(R, S, T), hRS, hRT, hST⟩
  symm_i S T h := (stage2_e2 y).sym (dp S T h)

lemma obOf_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.MayObS s n) :
    obOf (u ≫ y) = (obOf y).map n (P.bc s u) :=
  MayOb.ext' n (funext fun S => by simp only [obOf, Category.assoc, MayOb.map_a]; rw [← aD_comp])
    (fun S T h => by simp only [obOf, Category.assoc, MayOb.map_i]; rw [← iD_comp])

/-! ### The arrow scheme -/

variable (P s n) in
/-- The arrow data scheme `Ob × Ob × ∏_S M`. -/
noncomputable abbrev P0M : Over B :=
  P.MayObS s n ⊗ (P.MayObS s n ⊗ ∏ᶜ fun _ : Finset (Fin n) => P.TMo s)

/-- The source object of a point of the arrow data scheme. -/
noncomputable def sD {T : Over B} (y : T ⟶ P.P0M s n) : MayOb (P.PC s T) n := obOf (y ≫ fst _ _)

/-- The target object of a point of the arrow data scheme. -/
noncomputable def tD {T : Over B} (y : T ⟶ P.P0M s n) : MayOb (P.PC s T) n := obOf (y ≫ snd _ _ ≫ fst _ _)

/-- The components of a point of the arrow data scheme. -/
noncomputable def αD {T : Over B} (y : T ⟶ P.P0M s n) (S : Finset (Fin n)) : (P.PC s T).Mor :=
  ptM (y ≫ snd _ _ ≫ snd _ _ ≫ Pi.π _ S)

lemma sD_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.P0M s n) : sD (u ≫ y) = (sD y).map n (P.bc s u) := by
  rw [sD, sD, Category.assoc, obOf_comp]

lemma tD_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.P0M s n) : tD (u ≫ y) = (tD y).map n (P.bc s u) := by
  rw [tD, tD, Category.assoc, obOf_comp]

lemma αD_comp {T T' : Over B} (u : T' ⟶ T) (y : T ⟶ P.P0M s n) (S : Finset (Fin n)) :
    αD (u ≫ y) S = (P.bc s u).map (αD y S) := by
  simp only [αD, Category.assoc]; rfl

/-- The arrow equations not involving composition. -/
structure Stage1M {𝒜 : StrictPermCat.{0}} (A C : MayOb 𝒜 n) (α : Finset (Fin n) → 𝒜.Mor) : Prop where
  hs : ∀ S, 𝒜.src (α S) = A.a S
  ht : ∀ S, 𝒜.tgt (α S) = C.a S
  he : α ∅ = 𝒜.ident 𝒜.unit

variable (P s n) in
/-- The target of the arrow stage-one equations. -/
noncomputable abbrev Q1M : Over B :=
  (∏ᶜ fun _ : Finset (Fin n) => P.TOo s) ⊗ ((∏ᶜ fun _ : Finset (Fin n) => P.TOo s) ⊗ P.TMo s)

/-- Left sides of the arrow stage-one equations. -/
noncomputable def L1M {T : Over B} (_A _C : MayOb (P.PC s T) n) (α : Finset (Fin n) → (P.PC s T).Mor) :
    T ⟶ P.Q1M s n :=
  lift (Pi.lift fun S => ofPtO ((P.PC s T).src (α S)))
    (lift (Pi.lift fun S => ofPtO ((P.PC s T).tgt (α S))) (ofPtM (α ∅)))

/-- Right sides of the arrow stage-one equations. -/
noncomputable def R1M {T : Over B} (A C : MayOb (P.PC s T) n) (_α : Finset (Fin n) → (P.PC s T).Mor) :
    T ⟶ P.Q1M s n :=
  lift (Pi.lift fun S => ofPtO (A.a S))
    (lift (Pi.lift fun S => ofPtO (C.a S)) (ofPtM ((P.PC s T).ident (P.PC s T).unit)))

lemma L1M_eq_R1M_iff {T : Over B} (A C : MayOb (P.PC s T) n) (α : Finset (Fin n) → (P.PC s T).Mor) :
    L1M A C α = R1M A C α ↔ Stage1M A C α := by
  constructor
  · intro h
    have h1 := congrArg (· ≫ fst _ _) h
    have h2 := congrArg (· ≫ snd _ _ ≫ fst _ _) h
    have h3 := congrArg (· ≫ snd _ _ ≫ snd _ _) h
    simp only [L1M, R1M, lift_fst, lift_snd_assoc, lift_fst_assoc, lift_snd] at h1 h2 h3
    exact ⟨fun S => ofPtO_injective (by simpa using congrArg (· ≫ Pi.π _ S) h1),
      fun S => ofPtO_injective (by simpa using congrArg (· ≫ Pi.π _ S) h2), ofPtM_injective h3⟩
  · intro h
    simp only [L1M, R1M, h.hs, h.ht, h.he]

lemma comp_L1M {T T' : Over B} (u : T' ⟶ T) (A C : MayOb (P.PC s T) n) (α : Finset (Fin n) → (P.PC s T).Mor) :
    u ≫ L1M A C α = L1M (A.map n (P.bc s u)) (C.map n (P.bc s u)) (fun S => (P.bc s u).map (α S)) := by
  simp only [L1M, comp_lift, comp_piLift, comp_ofPtO, comp_ofPtM, StrictPermFunctor.map_src,
    StrictPermFunctor.map_tgt]

lemma comp_R1M {T T' : Over B} (u : T' ⟶ T) (A C : MayOb (P.PC s T) n) (α : Finset (Fin n) → (P.PC s T).Mor) :
    u ≫ R1M A C α = R1M (A.map n (P.bc s u)) (C.map n (P.bc s u)) (fun S => (P.bc s u).map (α S)) := by
  simp only [R1M, comp_lift, comp_piLift, comp_ofPtO, comp_ofPtM, StrictPermFunctor.map_ident,
    StrictPermFunctor.obj_unit, MayOb.map_a]

variable (P s n) in
noncomputable abbrev u1M : P.P0M s n ⟶ P.Q1M s n := L1M (sD (𝟙 _)) (tD (𝟙 _)) (αD (𝟙 _))

variable (P s n) in
noncomputable abbrev v1M : P.P0M s n ⟶ P.Q1M s n := R1M (sD (𝟙 _)) (tD (𝟙 _)) (αD (𝟙 _))

lemma stage1M_iff {T : Over B} (z : T ⟶ P.P0M s n) :
    z ≫ P.u1M s n = z ≫ P.v1M s n ↔ Stage1M (sD z) (tD z) (αD z) := by
  rw [u1M, v1M, comp_L1M, comp_R1M, ← sD_comp, ← tD_comp, Category.comp_id]
  simp only [← αD_comp, Category.comp_id]
  exact L1M_eq_R1M_iff _ _ _

variable (P s n) in
noncomputable abbrev E1M : Over B := equalizer (P.u1M s n) (P.v1M s n)

variable (P s n) in
noncomputable abbrev e1M : P.E1M s n ⟶ P.P0M s n := equalizer.ι _ _

lemma stage1M_e1M' : Stage1M (sD (P.e1M s n)) (tD (P.e1M s n)) (αD (P.e1M s n)) :=
  (stage1M_iff _).mp (equalizer.condition (P.u1M s n) (P.v1M s n))

section stage2M

variable {𝒜 : StrictPermCat.{0}} {A C : MayOb 𝒜 n} {α : Finset (Fin n) → 𝒜.Mor}

/-- The left side of the naturality square `i_{S,T}(α_S ⊗ α_T)`. -/
def natL (h : Stage1M A C α) (p : DP n) : 𝒜.Mor :=
  𝒜.comp (A.i p.1.1 p.1.2 p.2) (𝒜.tensorMor (α p.1.1) (α p.1.2))
    (by rw [A.tgt_i, 𝒜.src_tensor, h.hs, h.hs])

/-- The right side of the naturality square `α_{S∪T} j_{S,T}`. -/
def natR (h : Stage1M A C α) (p : DP n) : 𝒜.Mor :=
  𝒜.comp (α (p.1.1 ∪ p.1.2)) (C.i p.1.1 p.1.2 p.2) (by rw [h.ht, C.src_i])

variable {𝒜' : StrictPermCat.{0}} (F : StrictPermFunctor 𝒜 𝒜')

end stage2M

noncomputable def L2M {T : Over B} {A C : MayOb (P.PC s T) n} {α : Finset (Fin n) → (P.PC s T).Mor}
    (h : Stage1M A C α) : T ⟶ ∏ᶜ fun _ : DP n => P.TMo s :=
  Pi.lift fun p => ofPtM (natL h p)

noncomputable def R2M {T : Over B} {A C : MayOb (P.PC s T) n} {α : Finset (Fin n) → (P.PC s T).Mor}
    (h : Stage1M A C α) : T ⟶ ∏ᶜ fun _ : DP n => P.TMo s :=
  Pi.lift fun p => ofPtM (natR h p)

variable (P s n) in
noncomputable abbrev u2M : P.E1M s n ⟶ ∏ᶜ fun _ : DP n => P.TMo s := L2M (stage1M_e1M' (P := P) (s := s) (n := n))

variable (P s n) in
noncomputable abbrev v2M : P.E1M s n ⟶ ∏ᶜ fun _ : DP n => P.TMo s := R2M (stage1M_e1M' (P := P) (s := s) (n := n))

variable (P s n) in
/-- The arrow scheme `Mor 𝒜(n)` over `B`. -/
noncomputable abbrev MayMorS : Over B := equalizer (P.u2M s n) (P.v2M s n)

variable (P s n) in
noncomputable abbrev e2M : P.MayMorS s n ⟶ P.E1M s n := equalizer.ι _ _

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
