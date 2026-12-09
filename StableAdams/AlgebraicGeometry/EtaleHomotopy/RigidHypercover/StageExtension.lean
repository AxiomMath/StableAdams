module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Stage
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.ConnectedSummand
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Extending a pointed rigid stage by one degree

From a pointed `n`-truncated rigid stage `(V, S)` we build the `(n + 1)`-truncated simplicial
object `Z = extend (data S)` (whose `n`-truncation is `V` on the nose) together with a pointed
`(n + 1)`-truncated rigid stage on `Z` extending `S`: in degree `n + 1` the rigid cover is the
canonical rigid cover of the matching object, identified with `Z_{n+1}` compatibly with the
matching map of `Z` (`top_matching_eq`), and the new degeneracies send marks to marks.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.TruncMatching

namespace StableAdams.EtaleHomotopyType

namespace RigidStep

variable {Ω : Type u} [Field Ω] {X : Scheme.{u}}

/-! ### Cover data: transport and reindexing -/

/-- Precomposing the identification with an isomorphism. -/
def CovData.ofIso {B T T' : Scheme.{u}} {q : T ⟶ B} (φ : T' ≅ T) (c : CovData Ω q) :
    CovData Ω (φ.hom ≫ q) :=
  ⟨c.A, φ ≪≫ c.e, by rw [Iso.trans_hom, Category.assoc, c.w]⟩

lemma CovData.ofIso_mark {B T T' : Scheme.{u}} {q : T ⟶ B} (φ : T' ≅ T) (c : CovData Ω q)
    (i : c.decomp.I) : (c.ofIso φ).decomp.mark i = c.decomp.mark i ≫ φ.inv := by
  simp [Decomp.mark, Decomp.ofCover, CovData.ofIso, CovData.decomp]

lemma CovData.isMark_ofIso {B T T' : Scheme.{u}} {q : T ⟶ B} (φ : T' ≅ T) (c : CovData Ω q)
    (t : Spec (.of Ω) ⟶ T) : (c.ofIso φ).decomp.IsMark (t ≫ φ.inv) ↔ c.decomp.IsMark t := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    erw [CovData.ofIso_mark] at hi
    simpa using congrArg (· ≫ φ.hom) hi
  · rintro ⟨i, rfl⟩
    exact ⟨i, (CovData.ofIso_mark φ c i).symm⟩

/-- Transporting cover data along an equality of bases. -/
def CovData.baseEq {B B' T : Scheme.{u}} {q : T ⟶ B} (hB : B = B') (c : CovData Ω q) :
    CovData Ω (q ≫ eqToHom hB) := by
  subst hB
  exact c.congr (Category.comp_id _).symm

lemma CovData.isMark_baseEq {B B' T : Scheme.{u}} {q : T ⟶ B} (hB : B = B') (c : CovData Ω q)
    (t : Spec (.of Ω) ⟶ T) : (c.baseEq hB).decomp.IsMark t ↔ c.decomp.IsMark t := by
  subst hB
  rfl

/-! ### Transport of stages -/

variable {n : ℕ}

lemma Stage.isMark_transport {V V' : SimplicialObject.Truncated (Over X) n} (p : V = V')
    (S : Stage Ω n V) (j : ℕ) (hj : j ≤ n) (t : Spec (.of Ω) ⟶ (V'.obj (op ⟨⦋j⦌, hj⟩)).left) :
    ((p ▸ S : Stage Ω n V').decomp j hj).IsMark t ↔
      (S.decomp j hj).IsMark (t ≫ CommaMorphism.left (eqToHom (congrArg
        (fun W => W.obj (op ⟨⦋j⦌, hj⟩)) p.symm) :
          V'.obj (op ⟨⦋j⦌, hj⟩) ⟶ V.obj (op ⟨⦋j⦌, hj⟩))) := by
  subst p
  simp

lemma Stage.pointed_transport {V V' : SimplicialObject.Truncated (Over X) n} (p : V = V')
    (S : Stage Ω n V) : (p ▸ S : Stage Ω n V').Pointed ↔ S.Pointed := by
  subst p
  rfl

/-! ### Extending a stage by a top cover -/

/-- The matching map of the `n`-truncation agrees with that of the `(n + 1)`-truncated object. -/
lemma tMatchHom_trunc (Z : SimplicialObject.Truncated (Over X) (n + 1)) (k : ℕ)
    (h : k + 1 ≤ n) :
    tMatchHom ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj Z) k h =
      tMatchHom Z k (by omega) := by
  refine congrArg CommaMorphism.left (hom_ext_cosk _ _ _ fun b hb β => ?_)
  have h₁ := truncCoskUnit_π (show k ≤ n by omega)
    ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj Z) (m := ⦋k + 1⦌) h hb β
  have h₂ := truncCoskUnit_π (show k ≤ n + 1 by omega) Z (m := ⦋k + 1⦌)
    (show k + 1 ≤ n + 1 by omega) hb β
  exact h₁.trans h₂.symm

/-- The top cover data, reindexed to any `k` with `n = k`. -/
def topC {Z : SimplicialObject.Truncated (Over X) (n + 1)}
    (ct : CovData Ω (tMatchHom Z n le_rfl)) (k : ℕ) (hk : k + 1 ≤ n + 1) (hkn : n = k) :
    CovData Ω (tMatchHom Z k hk) := by
  subst hkn
  exact ct

/-- The `(n + 1)`-truncated stage obtained from a stage on the `n`-truncation and a top cover. -/
def Stage.extendTop {Z : SimplicialObject.Truncated (Over X) (n + 1)}
    (S' : Stage Ω n ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj Z))
    (ct : CovData Ω (tMatchHom Z n le_rfl)) (het : Etale (Z.obj (op ⟨⦋n + 1⦌, le_rfl⟩)).hom) :
    Stage Ω (n + 1) Z where
  c₀ := S'.c₀
  c k hk := if h : k + 1 ≤ n then (S'.c k h).congr (tMatchHom_trunc Z k h)
    else topC ct k hk (by omega)
  etale j := by
    obtain ⟨⟨⟨m⟩, hm⟩⟩ := j
    by_cases h : m ≤ n
    · exact S'.etale (op ⟨⦋m⦌, h⟩)
    · obtain rfl : m = n + 1 := by
        change m ≤ n + 1 at hm
        omega
      exact het

variable {Z : SimplicialObject.Truncated (Over X) (n + 1)}
  (S' : Stage Ω n ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj Z))
  (ct : CovData Ω (tMatchHom Z n le_rfl)) (het : Etale (Z.obj (op ⟨⦋n + 1⦌, le_rfl⟩)).hom)

lemma Stage.extendTop_c_low (k : ℕ) (hk : k + 1 ≤ n + 1) (h : k + 1 ≤ n) :
    (S'.extendTop ct het).c k hk = (S'.c k h).congr (tMatchHom_trunc Z k h) := by
  simp only [Stage.extendTop, h, ↓reduceDIte]
  rfl

lemma Stage.extendTop_c_top : (S'.extendTop ct het).c n le_rfl = ct := by
  simp only [Stage.extendTop, show ¬ n + 1 ≤ n by omega, ↓reduceDIte]
  rfl

lemma Stage.extendTop_decomp_low (j : ℕ) (hj : j ≤ n) :
    (S'.extendTop ct het).decomp j (by omega) = S'.decomp j hj := by
  match j, hj with
  | 0, _ => rfl
  | k + 1, hk =>
    change ((S'.extendTop ct het).c k _).decomp = (S'.c k hk).decomp
    simp only [Stage.extendTop, hk, ↓reduceDIte]
    rfl

lemma Stage.extendTop_decomp_top :
    (S'.extendTop ct het).decomp (n + 1) le_rfl = ct.decomp := by
  change ((S'.extendTop ct het).c n _).decomp = ct.decomp
  simp only [Stage.extendTop, show ¬ n + 1 ≤ n by omega, ↓reduceDIte]
  rfl

lemma tMap_id' {V : SimplicialObject.Truncated (Over X) n} {b : SimplexCategory}
    (hb : b.len ≤ n) : tMap V hb hb (𝟙 b) = 𝟙 _ :=
  V.map_id _

omit [Field Ω] in
lemma eqToHom_π {V W : SimplicialObject.Truncated (Over X) n} (p : V = W) (m : SimplexCategory)
    {b : SimplexCategory} (hb : b.len ≤ n) (β : b ⟶ m) :
    eqToHom (congrArg (fun U => (coskV U).obj (op m)) p) ≫ π W hb β =
      π V hb β ≫ eqToHom (congrArg (fun U => tObj U hb) p) := by
  subst p
  simp

/-! ### The extension of a pointed stage -/

section extension

variable {V : SimplicialObject.Truncated (Over X) n} {S : Stage Ω n V} (L : LiftCover S)
  (hS : S.Pointed)

/-- The one-step extension of a pointed stage. -/
abbrev Zext : SimplicialObject.Truncated (Over X) (n + 1) := (data L hS).extend

lemma trunc_Zext :
    (SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj (Zext L hS) = V :=
  (data L hS).trunc_extend

/-- The stage transported to the `n`-truncation of the extension. -/
abbrev S'ext : Stage Ω n
    ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n (by omega)).obj (Zext L hS)) :=
  (trunc_Zext L hS).symm ▸ S

lemma S'ext_pointed : (S'ext L hS).Pointed :=
  (Stage.pointed_transport _ S).2 hS

lemma etale_Zext_top : Etale ((Zext L hS).obj (op ⟨⦋n + 1⦌, le_rfl⟩)).hom := by
  rw [(data L hS).extend_obj_top]
  have := etale_M S
  exact inferInstanceAs (Etale (L.A.totalMap ≫ (M V).hom))

/-- The top term of the extension is the new term. -/
def topIso : ((Zext L hS).obj (op ⟨⦋n + 1⦌, le_rfl⟩)).left ≅ (Ynew L).left :=
  (Over.forget X).mapIso (eqToIso (data L hS).extend_obj_top)

/-- The canonical cover data of the new term. -/
def c₁ : CovData Ω (mO L).left := ⟨L.A, Iso.refl _, Category.id_comp _⟩

lemma hBo : M V = (coskV ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n
    (by omega)).obj (Zext L hS))).obj (op ⦋n + 1⦌) :=
  congrArg (fun U => (coskV U).obj (op ⦋n + 1⦌)) (trunc_Zext L hS).symm

lemma hB : (M V).left = ((coskV ((SimplicialObject.Truncated.trunc (Over X) (n + 1) n
    (by omega)).obj (Zext L hS))).obj (op ⦋n + 1⦌)).left :=
  congrArg (fun U : Over X => U.left) (hBo L hS)

/-- **The matching map of the extension in its top degree** is the canonical cover map. -/
lemma top_matching_eq_over :
    eqToHom (data L hS).extend_obj_top ≫ (data L hS).m ≫ eqToHom (hBo L hS) =
      (SimplicialObject.Truncated.truncCoskUnit (show n ≤ n + 1 by omega) (Zext L hS)).app
        (op ⟨⦋n + 1⦌, le_rfl⟩) := by
  refine hom_ext_cosk _ _ _ fun b hb β => ?_
  refine Eq.trans ?_ (truncCoskUnit_π (show n ≤ n + 1 by omega) (Zext L hS) (m := ⦋n + 1⦌)
    le_rfl hb β).symm
  refine Eq.trans ?_ ((data L hS).extend_map_top_low hb β).symm
  have key := eqToHom_π (trunc_Zext L hS).symm ⦋n + 1⦌ hb β
  simp only [Category.assoc]
  erw [key]
  rfl

lemma top_matching_eq :
    ((topIso L hS).hom ≫ (mO L).left) ≫ eqToHom (hB L hS) = tMatchHom (Zext L hS) n le_rfl := by
  rw [Category.assoc, ← Over.eqToHom_left (hBo L hS)]
  exact congrArg CommaMorphism.left (top_matching_eq_over L hS)

/-- The top cover data of the extension. -/
def ctop : CovData Ω (tMatchHom (Zext L hS) n le_rfl) :=
  (((c₁ L).ofIso (topIso L hS)).baseEq (hB L hS)).congr (top_matching_eq L hS)

/-- **The extended stage.** -/
def Snext : Stage Ω (n + 1) (Zext L hS) :=
  (S'ext L hS).extendTop (ctop L hS) (etale_Zext_top L hS)

lemma isMark_ctop (y : Spec (.of Ω) ⟶ ((Zext L hS).obj (op ⟨⦋n + 1⦌, le_rfl⟩)).left) :
    (ctop L hS).decomp.IsMark y ↔ (c₁ L).decomp.IsMark (y ≫ (topIso L hS).hom) := by
  rw [ctop, CovData.congr_decomp, CovData.isMark_baseEq, ← CovData.isMark_ofIso (topIso L hS),
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **The extended stage is pointed.** -/
theorem Snext_pointed : (Snext L hS).Pointed := by
  intro j b hj hb e he t ht
  rcases Nat.lt_or_ge n b with hb' | hb'
  · obtain rfl : b = n + 1 := by omega
    rcases Nat.lt_or_ge n j with hj' | hj'
    · obtain rfl : j = n + 1 := by omega
      obtain rfl := SimplexCategory.eq_id_of_epi e
      rw [tMap_id', Over.id_left, Category.comp_id]
      exact ht
    · have := SimplexCategory.le_of_epi e
      omega
  rw [Snext, Stage.extendTop_decomp_low _ _ _ b hb'] at ht
  obtain ⟨i, hi⟩ := (Stage.isMark_transport (trunc_Zext L hS).symm S b hb' t).1 ht
  rcases Nat.lt_or_ge n j with hj' | hj'
  · obtain rfl : j = n + 1 := by omega
    rw [Snext, Stage.extendTop_decomp_top, isMark_ctop]
    have hmap := (data L hS).extend_map_low_top (b := ⦋b⦌) hb' e
    have h3 : tMap (Zext L hS) (b := ⦋n + 1⦌) (b' := ⦋b⦌) le_rfl hb e ≫
        eqToHom (data L hS).extend_obj_top =
        eqToHom (congrArg (fun W => W.obj (op ⟨⦋b⦌, hb'⟩)) (trunc_Zext L hS)) ≫
          liftE L hb' e he := by
      rw [show tMap (Zext L hS) (b := ⦋n + 1⦌) (b' := ⦋b⦌) le_rfl hb e = _ from hmap]
      erw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      rfl
    have h4 := congrArg CommaMorphism.left h3
    have : t ≫ (tMap (Zext L hS) (b := ⦋n + 1⦌) (b' := ⦋b⦌) le_rfl hb e).left ≫
        (topIso L hS).hom = (S.decomp b hb').mark i ≫ (liftE L hb' e he).left :=
      (congrArg (fun z => t ≫ z) h4).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (liftE L hb' e he).left) hi))
    rw [Category.assoc, this]
    exact ⟨(S.decomp b hb').mark i ≫ (cone V (b := ⦋b⦌) hb' e).left,
      (mark_liftL L (b := ⦋b⦌) hb' e he i).trans (by
        simp only [markA, Decomp.mark, Decomp.ofCover, CovData.decomp, c₁, Iso.refl_inv]
        exact congrArg _ (Category.comp_id _).symm)⟩
  · rw [Snext, Stage.extendTop_decomp_low _ _ _ j hj']
    exact S'ext_pointed L hS j b hj' hb' e he t
      ((Stage.isMark_transport (trunc_Zext L hS).symm S b hb' t).2 ⟨i, hi⟩)

end extension

end RigidStep

end StableAdams.EtaleHomotopyType
