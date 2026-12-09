module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homotopy lifting for fat families

Let `α : P ⟶ Q` be a natural transformation of functors `C ⥤ SimplicialObject SSet` (horizontal
index `p`), indexing a pro-system by `C`. Assume the **column lifting property** `ColRel P Q α p E`
in each degree `p ≤ N`, for an `N`-coskeletal Kan complex `E`: given `b` on the column `P_p S ⊗ L`,
`a` on `Q_p S ⊗ K` and a homotopy `HK : b|_K ⟶ α^* a`, after a refinement `S' ⟶ S` there are
`c` on `Q_p S' ⊗ L` with `c|_K = a` and a homotopy `H : b ⟶ α^* c` extending `HK`.

**Theorem** (`fatRel`). The same lifting holds for fat families (maps out of the fat
realizations), with all the data compatible along all injective maps.

The proof is by induction on the degree. In degree `p` the column lifting property is applied
to `L := Δ[p] ⊗ L` relative to `∂Δ[p] ∪ Δ[p] ⊗ K`, with the data on the boundary given by the
canonical gluing of the lower degrees (`Fat.glue`). Above `N` the families are completed uniquely
(`Fat.exists_complete`, `Fat.eq_of_le`).
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace Fat

/-! ### Rearrangements -/

section Rearrange

variable (Z A L : SSet.{u})

/-- `(Z ⊗ (A ⊗ L)) ⊗ Δ[1] ⟶ Z ⊗ (A ⊗ (L ⊗ Δ[1]))`. -/
def rB : (Z ⊗ (A ⊗ L)) ⊗ Δ[1] ⟶ Z ⊗ (A ⊗ (L ⊗ Δ[1])) where
  app _ := TypeCat.ofHom fun x => (x.1.1, (x.1.2.1, (x.1.2.2, x.2)))
  naturality _ _ _ := rfl

/-- `Z ⊗ (A ⊗ (L ⊗ Δ[1])) ⟶ (Z ⊗ (A ⊗ L)) ⊗ Δ[1]`. -/
def rA : Z ⊗ (A ⊗ (L ⊗ Δ[1])) ⟶ (Z ⊗ (A ⊗ L)) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => ((x.1, (x.2.1, x.2.2.1)), x.2.2.2)
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] lemma rA_rB : rA Z A L ≫ rB Z A L = 𝟙 _ := rfl
@[reassoc (attr := simp)] lemma rB_rA : rB Z A L ≫ rA Z A L = 𝟙 _ := rfl

@[reassoc] lemma ι₀_rB : ι₀ ≫ rB Z A L = Z ◁ (A ◁ ι₀) := rfl
@[reassoc] lemma ι₁_rB : ι₁ ≫ rB Z A L = Z ◁ (A ◁ ι₁) := rfl
@[reassoc] lemma whisker_ι₀_rA : (Z ◁ (A ◁ ι₀)) ≫ rA Z A L = ι₀ := rfl
@[reassoc] lemma whisker_ι₁_rA : (Z ◁ (A ◁ ι₁)) ≫ rA Z A L = ι₁ := rfl

variable {Z A L}

@[reassoc] lemma rB_nat_Z {Z' : SSet.{u}} (g : Z' ⟶ Z) :
    ((g ▷ (A ⊗ L)) ▷ Δ[1]) ≫ rB Z A L = rB Z' A L ≫ (g ▷ (A ⊗ (L ⊗ Δ[1]))) := rfl

@[reassoc] lemma rB_nat_A {A' : SSet.{u}} (g : A' ⟶ A) :
    ((Z ◁ (g ▷ L)) ▷ Δ[1]) ≫ rB Z A L = rB Z A' L ≫ (Z ◁ (g ▷ (L ⊗ Δ[1]))) := rfl

@[reassoc] lemma rA_nat_Z {Z' : SSet.{u}} (g : Z' ⟶ Z) :
    (g ▷ (A ⊗ (L ⊗ Δ[1]))) ≫ rA Z A L = rA Z' A L ≫ ((g ▷ (A ⊗ L)) ▷ Δ[1]) := rfl

@[reassoc] lemma rA_nat_A {A' : SSet.{u}} (g : A' ⟶ A) :
    (Z ◁ (g ▷ (L ⊗ Δ[1]))) ≫ rA Z A L = rA Z A' L ≫ ((Z ◁ (g ▷ L)) ▷ Δ[1]) := rfl

@[reassoc] lemma rA_nat_L {L' : SSet.{u}} (k : L' ⟶ L) :
    (Z ◁ (A ◁ (k ▷ Δ[1]))) ≫ rA Z A L = rA Z A L' ≫ ((Z ◁ (A ◁ k)) ▷ Δ[1]) := rfl

end Rearrange

/-! ### The cylinder of a subcomplex -/

section Cyl

variable {L : SSet.{u}} (K : L.Subcomplex)

/-- `K ⊗ Δ[1]` as a subcomplex of `L ⊗ Δ[1]`. -/
abbrev cylK : (L ⊗ Δ[1]).Subcomplex := K.preimage (CartesianMonoidalCategory.fst L Δ[1])

/-- `cylK K ⟶ K ⊗ Δ[1]`. -/
def kk : (cylK K : SSet.{u}) ⟶ (K : SSet.{u}) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => (⟨x.1.1, x.2⟩, x.1.2)
  naturality _ _ _ := rfl

/-- `K ⊗ Δ[1] ⟶ cylK K`. -/
def kinv : (K : SSet.{u}) ⊗ Δ[1] ⟶ (cylK K : SSet.{u}) where
  app _ := TypeCat.ofHom fun x => ⟨(x.1.1, x.2), x.1.2⟩
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] lemma kinv_kk : kinv K ≫ kk K = 𝟙 _ := rfl

@[reassoc] lemma kk_ι : kk K ≫ (K.ι ▷ Δ[1]) = (cylK K).ι := rfl

variable (p : ℕ)

/-- `(Z ⊗ (∂Δ[p] ∪ Δ[p] ⊗ K)) ⊗ Δ[1] ⟶ Z ⊗ (∂Δ[p] ∪ Δ[p] ⊗ (K ⊗ Δ[1]))`. -/
def rK (Z : SSet.{u}) : (Z ⊗ ((∂Δ[p]).unionProd K : SSet.{u})) ⊗ Δ[1] ⟶
    Z ⊗ ((∂Δ[p]).unionProd (cylK K) : SSet.{u}) where
  app _ := TypeCat.ofHom fun x => (x.1.1, ⟨(x.1.2.1.1, (x.1.2.1.2, x.2)), by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.1.2.2 with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)⟩)
  naturality _ _ _ := rfl

variable {p}

@[reassoc] lemma incK_rK (Z : SSet.{u}) :
    ((Z ◁ incK (K := K) (p := p)) ▷ Δ[1]) ≫ rK K p Z =
      rB Z Δ[p] K ≫ (Z ◁ (Δ[p] ◁ kinv K)) ≫ (Z ◁ incK (K := cylK K) (p := p)) := rfl

@[reassoc] lemma incF_rK (Z : SSet.{u}) {q : ℕ} (θ : ⦋q⦌ ⟶ ⦋p⦌) (hq : q < p) :
    ((Z ◁ incF (K := K) θ hq) ▷ Δ[1]) ≫ rK K p Z =
      rB Z Δ[q] L ≫ (Z ◁ incF (K := cylK K) θ hq) := rfl

@[reassoc] lemma rK_nat {Z Z' : SSet.{u}} (g : Z' ⟶ Z) :
    ((g ▷ ((∂Δ[p]).unionProd K : SSet.{u})) ▷ Δ[1]) ≫ rK K p Z =
      rK K p Z' ≫ (g ▷ ((∂Δ[p]).unionProd (cylK K) : SSet.{u})) := rfl

variable (p) in
/-- The inverse of `rK`. -/
def rKinv (Z : SSet.{u}) : Z ⊗ ((∂Δ[p]).unionProd (cylK K) : SSet.{u}) ⟶
    (Z ⊗ ((∂Δ[p]).unionProd K : SSet.{u})) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => ((x.1, ⟨(x.2.1.1, x.2.1.2.1), by
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 x.2.2 with h | h
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr h)⟩), x.2.1.2.2)
  naturality _ _ _ := rfl

@[reassoc (attr := simp)] lemma rKinv_rK (Z : SSet.{u}) : rKinv K p Z ≫ rK K p Z = 𝟙 _ := rfl

@[reassoc] lemma ι_rA (Z : SSet.{u}) :
    (Z ◁ ((∂Δ[p]).unionProd (cylK K)).ι) ≫ rA Z Δ[p] L =
      rKinv K p Z ≫ ((Z ◁ ((∂Δ[p]).unionProd K).ι) ▷ Δ[1]) := rfl

end Cyl

/-! ### Gluing after a pullback -/

section GluePull

variable {Y Y' : SimplicialObject SSet.{u}} {L E : SSet.{u}} (g : Y' ⟶ Y) (K : L.Subcomplex)
  {p : ℕ} {f : FatFam Y L E} (hf : Compat f p)
  {a : Y.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ (K : SSet.{u})) ⟶ E} (ha : FaceCompat K f a)
  (c : Y'.obj (op ⦋p⦌) ⊗ (Δ[p] ⊗ L) ⟶ E)

include hf ha in
lemma faces_of_glue_pull
    (hc : (Y'.obj (op ⦋p⦌) ◁ ((∂Δ[p]).unionProd K).ι) ≫ c =
      (g.app (op ⦋p⦌) ▷ _) ≫ glue (fun θ _ hq => hf θ hq) ha) :
    Faces (pull g f) p c := by
  intro q θ _ hq
  simp only [pull]
  rw [← comp_whiskerRight_assoc, g.naturality, comp_whiskerRight_assoc,
    ← incF_glue (fun θ _ hq => hf θ hq) ha θ hq, ← whisker_exchange_assoc, ← hc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

include hf ha in
lemma incK_of_glue_pull
    (hc : (Y'.obj (op ⦋p⦌) ◁ ((∂Δ[p]).unionProd K).ι) ≫ c =
      (g.app (op ⦋p⦌) ▷ _) ≫ glue (fun θ _ hq => hf θ hq) ha) :
    (Y'.obj (op ⦋p⦌) ◁ (Δ[p] ◁ K.ι)) ≫ c = (g.app (op ⦋p⦌) ▷ _) ≫ a := by
  rw [← incK_glue (fun θ _ hq => hf θ hq) ha, ← whisker_exchange_assoc, ← hc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]
  rfl

end GluePull

/-! ### The column lifting property and partial solutions -/

variable {C : Type*} [Category C] {P Q : C ⥤ SimplicialObject SSet.{u}} (α : P ⟶ Q)

/-- **The column lifting property** in degree `p`. -/
def ColRel (p : ℕ) (E : SSet.{u}) : Prop :=
  ∀ (S : C) (L : SSet.{u}) (K : L.Subcomplex) (b : (P.obj S).obj (op ⦋p⦌) ⊗ L ⟶ E)
    (a : (Q.obj S).obj (op ⦋p⦌) ⊗ (K : SSet.{u}) ⟶ E)
    (HK : ((P.obj S).obj (op ⦋p⦌) ⊗ (K : SSet.{u})) ⊗ Δ[1] ⟶ E)
    (_ : ι₀ ≫ HK = ((P.obj S).obj (op ⦋p⦌) ◁ K.ι) ≫ b)
    (_ : ι₁ ≫ HK = ((α.app S).app (op ⦋p⦌) ▷ (K : SSet.{u})) ≫ a),
    ∃ (S' : C) (h : S' ⟶ S) (c : (Q.obj S').obj (op ⦋p⦌) ⊗ L ⟶ E)
      (H : ((P.obj S').obj (op ⦋p⦌) ⊗ L) ⊗ Δ[1] ⟶ E),
      ((Q.obj S').obj (op ⦋p⦌) ◁ K.ι) ≫ c = ((Q.map h).app (op ⦋p⦌) ▷ (K : SSet.{u})) ≫ a ∧
      ι₀ ≫ H = ((P.map h).app (op ⦋p⦌) ▷ L) ≫ b ∧
      ι₁ ≫ H = ((α.app S').app (op ⦋p⦌) ▷ L) ≫ c ∧
      (((P.obj S').obj (op ⦋p⦌) ◁ K.ι) ▷ Δ[1]) ≫ H =
        (((P.map h).app (op ⦋p⦌) ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ HK

variable {L E : SSet.{u}} (K : L.Subcomplex) {S : C} (b : FatFam (P.obj S) L E)
  (a : FatFam (Q.obj S) (K : SSet.{u}) E) (HK : FatFam (P.obj S) ((K : SSet.{u}) ⊗ Δ[1]) E)

/-- **A partial solution below degree `M`** over a refinement `h : S' ⟶ S`. -/
structure Sol (M : ℕ) {S' : C} (h : S' ⟶ S) (c : FatFam (Q.obj S') L E)
    (H : FatFam (P.obj S') (L ⊗ Δ[1]) E) : Prop where
  cc : Compat c M
  cH : Compat H M
  c1 : ∀ q < M, par K.ι c q = pull (Q.map h) a q
  c2 : ∀ q < M, par ι₀ H q = pull (P.map h) b q
  c3 : ∀ q < M, par ι₁ H q = pull (α.app S') c q
  c4 : ∀ q < M, par (K.ι ▷ Δ[1]) H q = pull (P.map h) HK q

variable {α K b a HK}

lemma pull_par_apply {Y Y' : SimplicialObject SSet.{u}} {L L' : SSet.{u}} (g : Y' ⟶ Y)
    (k : L' ⟶ L) (f : FatFam Y L E) (q : ℕ) : par k (pull g f) q = pull g (par k f) q := by
  rw [pull_par]

lemma pull_comp_apply {Y Y' Y'' : SimplicialObject SSet.{u}} {L : SSet.{u}} (g' : Y'' ⟶ Y')
    (g : Y' ⟶ Y) (f : FatFam Y L E) (q : ℕ) : pull g' (pull g f) q = pull (g' ≫ g) f q := by
  rw [pull_comp]

lemma pull_congr {Y Y' : SimplicialObject SSet.{u}} {L : SSet.{u}} (g : Y' ⟶ Y)
    {f f' : FatFam Y L E} {q : ℕ} (h : f q = f' q) : pull g f q = pull g f' q := by
  simp only [pull, h]

/-- **Partial solutions pull back along refinements.** -/
lemma Sol.pull {M : ℕ} {S' S'' : C} {h : S' ⟶ S} {c : FatFam (Q.obj S') L E}
    {H : FatFam (P.obj S') (L ⊗ Δ[1]) E} (s : Sol α K b a HK M h c H) (g : S'' ⟶ S') :
    Sol α K b a HK M (g ≫ h) (Fat.pull (Q.map g) c) (Fat.pull (P.map g) H) where
  cc := Compat.pull s.cc _
  cH := Compat.pull s.cH _
  c1 q hq := by
    rw [pull_par_apply, pull_congr _ (s.c1 q hq), pull_comp_apply, Functor.map_comp]
  c2 q hq := by
    rw [pull_par_apply, pull_congr _ (s.c2 q hq), pull_comp_apply, Functor.map_comp]
  c3 q hq := by
    rw [pull_par_apply, pull_congr _ (s.c3 q hq), pull_comp_apply, pull_comp_apply,
      α.naturality]
  c4 q hq := by
    rw [pull_par_apply, pull_congr _ (s.c4 q hq), pull_comp_apply, Functor.map_comp]

/-- **The base case.** -/
lemma sol_zero (e₀ : E _⦋0⦌) :
    Sol α K b a HK 0 (𝟙 S) (fun _ => SSet.const e₀) (fun _ => SSet.const e₀) where
  cc := fun _ _ h => absurd h (Nat.not_lt_zero _)
  cH := fun _ _ h => absurd h (Nat.not_lt_zero _)
  c1 _ h := absurd h (Nat.not_lt_zero _)
  c2 _ h := absurd h (Nat.not_lt_zero _)
  c3 _ h := absurd h (Nat.not_lt_zero _)
  c4 _ h := absurd h (Nat.not_lt_zero _)

section Step

variable (hb : CompatAll b) (ha : CompatAll a) (hHK : CompatAll HK)
  (h0 : par ι₀ HK = par K.ι b) (h1 : par ι₁ HK = pull (α.app S) a)
  {M : ℕ} {S₁ : C} {h : S₁ ⟶ S} {c : FatFam (Q.obj S₁) L E} {H : FatFam (P.obj S₁) (L ⊗ Δ[1]) E}
  (s : Sol α K b a HK M h c H)

include ha s in
lemma faceCompat_a : FaceCompat K c (pull (Q.map h) a M) := by
  intro q θ _ hq
  change _ = _ ≫ par K.ι c q
  rw [s.c1 q hq]
  exact ((Compat.pull (ha (M + 1)) (Q.map h)) θ (Nat.lt_succ_self M)).symm

/-- The level-`M` homotopy on `Δ[M] ⊗ (K ⊗ Δ[1])`. -/
abbrev HKa : (P.obj S₁).obj (op ⦋M⦌) ⊗ (Δ[M] ⊗ ((cylK K : SSet.{u}))) ⟶ E :=
  ((P.obj S₁).obj (op ⦋M⦌) ◁ (Δ[M] ◁ kk K)) ≫ pull (P.map h) HK M

include hHK s in
lemma faceCompat_HK : FaceCompat (cylK K) H (HKa (K := K) (HK := HK) (M := M) (h := h)) := by
  intro q θ _ hq
  rw [← kk_ι, MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp]
  change _ = _ ≫ _ ≫ par (K.ι ▷ Δ[1]) H q
  rw [s.c4 q hq, ← whisker_exchange_assoc,
    (Compat.pull (hHK (M + 1)) (P.map h)) θ (Nat.lt_succ_self M), HKa,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whisker_exchange]

include hb h0 in
lemma h0_glue : ι₀ ≫ rK K M _ ≫ glue (fun θ _ hq => s.cH θ hq) (faceCompat_HK hHK s) =
    ((P.obj S₁).obj (op ⦋M⦌) ◁ ((∂Δ[M]).unionProd K).ι) ≫ pull (P.map h) b M := by
  refine glue_ext K ?_ fun θ _ hq => ?_
  · rw [← ι₀_comp_assoc, incK_rK_assoc, incK_glue, HKa, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, kinv_kk, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ι₀_rB_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    have e : par ι₀ (pull (P.map h) HK) M = par K.ι (pull (P.map h) b) M := by
      rw [pull_par_apply, pull_par_apply, h0]
    exact e
  · rw [← ι₀_comp_assoc, incF_rK_assoc, incF_glue, ι₀_rB_assoc, whisker_exchange_assoc]
    change _ ≫ par ι₀ H _ = _
    rw [s.c2 _ hq, (Compat.pull (hb (M + 1)) (P.map h)) θ (Nat.lt_succ_self M),
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl

include h1 in
lemma h1_glue : ι₁ ≫ rK K M _ ≫ glue (fun θ _ hq => s.cH θ hq) (faceCompat_HK hHK s) =
    ((α.app S₁).app (op ⦋M⦌) ▷ ((∂Δ[M]).unionProd K : SSet.{u})) ≫
      glue (fun θ _ hq => s.cc θ hq) (faceCompat_a ha s) := by
  refine glue_ext K ?_ fun θ _ hq => ?_
  · rw [← ι₁_comp_assoc, incK_rK_assoc, incK_glue, HKa, ← MonoidalCategory.whiskerLeft_comp_assoc,
      ← MonoidalCategory.whiskerLeft_comp, kinv_kk, MonoidalCategory.whiskerLeft_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, ι₁_rB_assoc, whisker_exchange_assoc,
      incK_glue]
    have e : par ι₁ (pull (P.map h) HK) M = pull (α.app S₁) (pull (Q.map h) a) M := by
      rw [pull_par_apply, h1, pull_comp_apply, pull_comp_apply, α.naturality]
    exact e
  · rw [← ι₁_comp_assoc, incF_rK_assoc, incF_glue, ι₁_rB_assoc, whisker_exchange_assoc,
      whisker_exchange_assoc, incF_glue]
    change _ ≫ par ι₁ H _ = _
    rw [s.c3 _ hq]
    change _ ≫ (_ ▷ _) ≫ c _ = _
    rw [← comp_whiskerRight_assoc, (α.app S₁).naturality, comp_whiskerRight_assoc]

include hb ha hHK h0 h1 s in
/-- **The inductive step.** -/
theorem sol_succ (hcol : ColRel α M E) :
    ∃ (S₂ : C) (h₂ : S₂ ⟶ S) (c' : FatFam (Q.obj S₂) L E) (H' : FatFam (P.obj S₂) (L ⊗ Δ[1]) E),
      Sol α K b a HK (M + 1) h₂ c' H' := by
  obtain ⟨S₂, g, c₂, H₂, e1, e2, e3, e4⟩ := hcol S₁ (Δ[M] ⊗ L) ((∂Δ[M]).unionProd K)
    (pull (P.map h) b M) _ _ (h0_glue hb hHK h0 s) (h1_glue ha hHK h1 s)
  have sp := s.pull g
  have hcH : ((P.obj S₂).obj (op ⦋M⦌) ◁ ((∂Δ[M]).unionProd (cylK K)).ι) ≫ rA _ Δ[M] L ≫ H₂ =
      ((P.map g).app (op ⦋M⦌) ▷ _) ≫ glue (fun θ _ hq => s.cH θ hq) (faceCompat_HK hHK s) := by
    rw [ι_rA_assoc, e4, rK_nat_assoc, rKinv_rK_assoc]
  have fc : Faces (pull (Q.map g) c) M c₂ := faces_of_glue_pull (Q.map g) K s.cc (faceCompat_a ha s) c₂ e1
  have fH : Faces (pull (P.map g) H) M (rA _ Δ[M] L ≫ H₂) :=
    faces_of_glue_pull (P.map g) (cylK K) s.cH (faceCompat_HK hHK s)
    _ hcH
  have kc := incK_of_glue_pull (Q.map g) K s.cc (faceCompat_a ha s) c₂ e1
  have kH := incK_of_glue_pull (P.map g) (cylK K) s.cH
    (faceCompat_HK hHK s) _ hcH
  refine ⟨S₂, g ≫ h, Function.update (pull (Q.map g) c) M c₂,
    Function.update (pull (P.map g) H) M (rA _ Δ[M] L ≫ H₂), ?_⟩
  refine ⟨Compat.update sp.cc c₂ fc, Compat.update sp.cH _ fH, fun q hq => ?_, fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · simp only [par, Function.update_of_ne (Nat.ne_of_lt hq)]
      exact sp.c1 q hq
    · simp only [par, Function.update_self]
      rw [kc]
      change pull (Q.map g) (pull (Q.map h) a) _ = _
      rw [pull_comp_apply, Functor.map_comp]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · simp only [par, Function.update_of_ne (Nat.ne_of_lt hq)]
      exact sp.c2 q hq
    · simp only [par, Function.update_self]
      rw [whisker_ι₀_rA_assoc, e2]
      change pull (P.map g) (pull (P.map h) b) _ = _
      rw [pull_comp_apply, Functor.map_comp]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · simp only [par, pull, Function.update_of_ne (Nat.ne_of_lt hq)]
      exact sp.c3 q hq
    · simp only [par, pull, Function.update_self]
      rw [whisker_ι₁_rA_assoc, e3]
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hq with hq | rfl
    · simp only [par, Function.update_of_ne (Nat.ne_of_lt hq)]
      exact sp.c4 q hq
    · simp only [par, Function.update_self]
      have e : (Δ[q] ◁ (K.ι ▷ Δ[1])) = (Δ[q] ◁ kinv K) ≫ (Δ[q] ◁ (cylK K).ι) := rfl
      rw [e, MonoidalCategory.whiskerLeft_comp_assoc, kH, HKa, whisker_exchange_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp, kinv_kk,
        MonoidalCategory.whiskerLeft_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      change pull (P.map g) (pull (P.map h) HK) _ = _
      rw [pull_comp_apply, Functor.map_comp]

end Step

/-! ### The fat lifting theorem -/

section Main

variable {N : ℕ} [SimplicialObject.IsCoskeletal E N]

lemma CompatAll.pull {Y Y' : SimplicialObject SSet.{u}} {L : SSet.{u}} {f : FatFam Y L E}
    (h : CompatAll f) (g : Y' ⟶ Y) : CompatAll (Fat.pull g f) := fun p => Compat.pull (h p) g

lemma CompatAll.par {Y : SimplicialObject SSet.{u}} {L L' : SSet.{u}} {f : FatFam Y L E}
    (h : CompatAll f) (k : L' ⟶ L) : CompatAll (Fat.par k f) := fun p => Compat.par (h p) k

/-- **Relative homotopy lifting for fat families.** -/
theorem fatRel (e₀ : E _⦋0⦌) (hcol : ∀ p ≤ N, ColRel α p E) (hb : CompatAll b) (ha : CompatAll a)
    (hHK : CompatAll HK) (h0 : par ι₀ HK = par K.ι b) (h1 : par ι₁ HK = pull (α.app S) a) :
    ∃ (S' : C) (h : S' ⟶ S) (c : FatFam (Q.obj S') L E) (H : FatFam (P.obj S') (L ⊗ Δ[1]) E),
      CompatAll c ∧ CompatAll H ∧ par K.ι c = pull (Q.map h) a ∧ par ι₀ H = pull (P.map h) b ∧
      par ι₁ H = pull (α.app S') c ∧ par (K.ι ▷ Δ[1]) H = pull (P.map h) HK := by
  have key : ∀ M ≤ N + 1, ∃ (S' : C) (h : S' ⟶ S) (c : FatFam (Q.obj S') L E)
      (H : FatFam (P.obj S') (L ⊗ Δ[1]) E), Sol α K b a HK M h c H := by
    intro M
    induction M with
    | zero => exact fun _ => ⟨S, 𝟙 S, _, _, sol_zero e₀⟩
    | succ M ih =>
      intro hM
      obtain ⟨S₁, h, c, H, s⟩ := ih (by omega)
      exact sol_succ hb ha hHK h0 h1 s (hcol M (by omega))
  obtain ⟨S', h, c, H, s⟩ := key (N + 1) le_rfl
  obtain ⟨c', hc', hcc⟩ := exists_complete s.cc
  obtain ⟨H', hH', hHH⟩ := exists_complete s.cH
  refine ⟨S', h, c', H', hc', hH', ?_, ?_, ?_, ?_⟩
  · refine eq_of_le (N := N) (hc'.par _) ((ha.pull _)) fun q hq => ?_
    simp only [par, hcc q hq]
    exact s.c1 q (by omega)
  · refine eq_of_le (N := N) (hH'.par _) ((hb.pull _)) fun q hq => ?_
    simp only [par, hHH q hq]
    exact s.c2 q (by omega)
  · refine eq_of_le (N := N) (hH'.par _) ((hc'.pull _)) fun q hq => ?_
    simp only [par, pull, hHH q hq, hcc q hq]
    exact s.c3 q (by omega)
  · refine eq_of_le (N := N) (hH'.par _) ((hHK.pull _)) fun q hq => ?_
    simp only [par, hHH q hq]
    exact s.c4 q (by omega)

end Main

end Fat

end StableAdams.EtaleHomotopyType
