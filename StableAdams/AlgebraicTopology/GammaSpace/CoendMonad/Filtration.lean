module

public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.BlockOperator
public import StableAdams.AlgebraicTopology.SimplicialSet.ExplicitCoproduct
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The effective-map filtration of `D X` and its latching pushouts

For a `Π`-diagram `X : Π ⥤ sSet_*` and `𝐧 ∈ Π`:

* `Filt X n p ⊆ (D X)(𝐧)`: the classes with a representative on at most `p` inputs; it is exactly
  the set of classes with at most `p` effective inputs (`mem_Filt_iff`, the effective number being
  the first component of the complete invariant `EffNF.inv`); `FiltLt X n p` = fewer than `p`;
  `Filt_union`: their union is `(D X)(𝐧)`; `FiltLt_zero`, `FiltLt_succ`;
* for `𝐤 ∈ Lists n p` the balanced products `C_𝐤 ×_{H_𝐤} X(𝐩)` (`BalX`) and
  `C_𝐤 ×_{H_𝐤} L_p X` (`BalL`), with `H_𝐤` acting on `X(𝐩)` by block permutations;
  `inclL`, and their coproducts `SigX`, `SigL` over all lists, `sigIncl` (a monomorphism);
* `Phi : SigX ⟶ (D X)(𝐧)`, `[c, x] ↦ [dBlk_𝐤 c, x]`, its corestriction `PhiF` to `Filt p` and the
  attaching map `attach : SigL ⟶ FiltLt p`;
* **`isPushout`**: the square `SigL → FiltLt p`, `SigL → SigX`, `FiltLt p ↪ Filt p`,
  `SigX → Filt p` is a pushout of simplicial sets, for every `p` (including `p = 0`) and every
  `𝐧` (including `𝐧 = 𝟎`).
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Filt

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.EffNF StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Blocks StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

variable (X : PiCat ⥤ PtSSet.{u}) (n : PiCat)

/-- `(D X)(𝐧)` as a simplicial set. -/
abbrev DS : SSet.{u} := PtSSet.toSSet.obj ((Dobj X).obj n)

/-! ### The filtration -/

/-- **The `p`-th filtration**: classes with a representative on at most `p` inputs. -/
def Filt (p : ℕ) : (DS X n).Subcomplex where
  obj kk := {y | ∃ (m : PiCat) (d : DHom kk.unop.len m.obj n.obj) (x : (X.obj m).obj kk),
    m.obj.n ≤ p ∧ DSet.mk d x = y}
  map θ := by
    rintro _ ⟨m, d, x, hm, rfl⟩
    exact ⟨m, d.map θ.unop, ((X.obj m).map θ).toFun x, hm, rfl⟩

/-- Classes with a representative on fewer than `p` inputs. -/
def FiltLt (p : ℕ) : (DS X n).Subcomplex where
  obj kk := {y | ∃ (m : PiCat) (d : DHom kk.unop.len m.obj n.obj) (x : (X.obj m).obj kk),
    m.obj.n < p ∧ DSet.mk d x = y}
  map θ := by
    rintro _ ⟨m, d, x, hm, rfl⟩
    exact ⟨m, d.map θ.unop, ((X.obj m).map θ).toFun x, hm, rfl⟩

variable {X n}

lemma Filt_mono {p p' : ℕ} (h : p ≤ p') : Filt X n p ≤ Filt X n p' := by
  rintro kk _ ⟨m, d, x, hm, rfl⟩
  exact ⟨m, d, x, hm.trans h, rfl⟩

lemma FiltLt_le (p : ℕ) : FiltLt X n p ≤ Filt X n p := by
  rintro kk _ ⟨m, d, x, hm, rfl⟩
  exact ⟨m, d, x, hm.le, rfl⟩

lemma FiltLt_succ (p : ℕ) : FiltLt X n (p + 1) = Filt X n p := by
  ext kk y
  constructor
  · rintro ⟨m, d, x, hm, rfl⟩; exact ⟨m, d, x, Nat.lt_succ_iff.1 hm, rfl⟩
  · rintro ⟨m, d, x, hm, rfl⟩; exact ⟨m, d, x, Nat.lt_succ_iff.2 hm, rfl⟩

lemma FiltLt_zero : FiltLt X n 0 = ⊥ := by
  ext kk y
  constructor
  · rintro ⟨m, d, x, hm, rfl⟩
    exact absurd hm (Nat.not_lt_zero _)
  · intro h; exact h.elim

/-- **The union of the filtration is `(D X)(𝐧)`.** -/
lemma Filt_union {kk : SimplexCategoryᵒᵖ} (y : (DS X n).obj kk) : ∃ p, y ∈ (Filt X n p).obj kk := by
  obtain ⟨m, d, x, rfl⟩ := DSet.mk_surjective y
  exact ⟨m.obj.n, m, d, x, le_rfl, rfl⟩

/-! ### Effective numbers -/

variable (X) in
/-- The number of effective inputs of a coend element. -/
def effNum {kk : SimplexCategoryᵒᵖ} (y : DSet X n kk) : ℕ := (inv X y).1

lemma mk_eq_of_reduces {kk : SimplexCategoryᵒᵖ} {m : PiCat} {d : DHom kk.unop.len m.obj n.obj}
    {x : (X.obj m).obj kk} {p : ℕ} {e : DHom kk.unop.len (FinPt.of p) n.obj}
    {x₀ : (X.obj (P p)).obj kk} (h : Reduces X d x p e x₀) :
    DSet.mk d x = DSet.mk (m := P p) e x₀ := by
  obtain ⟨-, w, -, rfl, hwx⟩ := h
  rw [DSet.mk_rel]
  change DSet.mk d x = DSet.mk d (xm X w x₀)
  rw [hwx]
  exact (congrArg (fun d' => DSet.mk d' x) (ePi_effS_comp d).symm).trans (DSet.mk_rel _ d x)

lemma effS_of_reduces {kk : SimplexCategoryᵒᵖ} {m : PiCat} {d : DHom kk.unop.len m.obj n.obj}
    {x : (X.obj m).obj kk} {p : ℕ} {e : DHom kk.unop.len (FinPt.of p) n.obj}
    {x₀ : (X.obj (P p)).obj kk} (h : Reduces X d x p e x₀) : effS e = Finset.univ := by
  obtain ⟨hx₀, w, hw, rfl, hwx⟩ := h
  have hsub : img w ⊆ effS d := img_subset_of_mem_Fix X w hw hx₀ _ (by rw [hwx]; exact ⟨x, rfl⟩)
  ext i
  simp only [Finset.mem_univ, iff_true]
  rw [mem_effS]
  change d.α.toFun (w.hom.toFun i.succ) ≠ 0
  have : nb w hw i ∈ effS d := hsub (by rw [img_eq_map w hw]; simp)
  rw [mem_effS, nb_succ] at this
  exact this

lemma effNum_mk_of_reduces {kk : SimplexCategoryᵒᵖ} {m : PiCat} {d : DHom kk.unop.len m.obj n.obj}
    {x : (X.obj m).obj kk} {p : ℕ} {e : DHom kk.unop.len (FinPt.of p) n.obj}
    {x₀ : (X.obj (P p)).obj kk} (h : Reduces X d x p e x₀) : effNum X (DSet.mk d x) = p := by
  unfold effNum
  rw [inv_eq_of_reduces X h]
  rfl

/-- **The filtration is by the number of effective inputs.** -/
theorem mem_Filt_iff {p : ℕ} {kk : SimplexCategoryᵒᵖ} (y : (DS X n).obj kk) :
    y ∈ (Filt X n p).obj kk ↔ effNum X y ≤ p := by
  constructor
  · rintro ⟨m, d, x, hm, rfl⟩
    exact (inv_fst_le X d x).trans hm
  · intro hy
    obtain ⟨m, d, x, rfl⟩ := DSet.mk_surjective y
    obtain ⟨p', e, x₀, hred⟩ := exists_reduces X d x
    rw [effNum_mk_of_reduces hred] at hy
    exact ⟨P p', e, x₀, hy, (mk_eq_of_reduces hred).symm⟩

theorem mem_FiltLt_iff {p : ℕ} {kk : SimplexCategoryᵒᵖ} (y : (DS X n).obj kk) :
    y ∈ (FiltLt X n p).obj kk ↔ effNum X y < p := by
  constructor
  · rintro ⟨m, d, x, hm, rfl⟩
    exact lt_of_le_of_lt (inv_fst_le X d x) hm
  · intro hy
    obtain ⟨m, d, x, rfl⟩ := DSet.mk_surjective y
    obtain ⟨p', e, x₀, hred⟩ := exists_reduces X d x
    rw [effNum_mk_of_reduces hred] at hy
    exact ⟨P p', e, x₀, hy, (mk_eq_of_reduces hred).symm⟩

/-! ### Balanced products over block stabilizers -/

variable (X) in
/-- `H_𝐤` acts on `X(𝐩)` by block permutations. -/
def Xact {p : ℕ} (k : Lists n.obj.n p) : Orbit.LAct (Hk k) (Xp X p) where
  act h x := xm X (permPi (blockPerm k h)) x
  one_act {kk} x := by
    revert x
    change ∀ x : (X.obj (P p)).obj kk, xm X (permPi (blockPerm k 1)) x = x
    intro x
    rw [blockPerm_one, permPi_one, xm_id]
  mul_act {kk} g h x := by
    revert x
    change ∀ x : (X.obj (P p)).obj kk, xm X (permPi (blockPerm k g))
      (xm X (permPi (blockPerm k h)) x) = xm X (permPi (blockPerm k (g * h))) x
    intro x
    rw [← xm_comp, permPi_comp, blockPerm_mul]
  natural θ g z := (app_naturality_toFun (X.map (permPi (blockPerm k g))) θ z).symm

variable (X) in
/-- `H_𝐤` acts on `L_p X` (invariant by `L_perm`). -/
def Lact {p : ℕ} (k : Lists n.obj.n p) : Orbit.LAct (Hk k) (L X p : SSet.{u}) where
  act h x := ⟨xm X (permPi (blockPerm k h)) x.1, L_perm X _ _ x.2⟩
  one_act x := Subtype.ext ((Xact X (n := n) k).one_act x.1)
  mul_act g h x := Subtype.ext ((Xact X (n := n) k).mul_act g h x.1)
  natural θ g z := Subtype.ext ((Xact X (n := n) k).natural θ g z.1)

variable (X n) in
/-- `C_𝐤 ×_{H_𝐤} X(𝐩)`. -/
abbrev BalX {p : ℕ} (k : Lists n.obj.n p) : SSet.{u} := Orbit.Bal (CkAct k) (Xact X k)

variable (X n) in
/-- `C_𝐤 ×_{H_𝐤} L_p X`. -/
abbrev BalL {p : ℕ} (k : Lists n.obj.n p) : SSet.{u} := Orbit.Bal (CkAct k) (Lact X k)

/-- The induced map `C_𝐤 ×_{H_𝐤} L_p X ⟶ C_𝐤 ×_{H_𝐤} X(𝐩)`. -/
def inclL {p : ℕ} (k : Lists n.obj.n p) : BalL X n k ⟶ BalX X n k :=
  Orbit.Bal.map (𝟙 _) (L X p).ι (Orbit.rEquivariant_id _) fun _ _ => rfl

/-- **The latching maps of balanced products are monomorphisms.** -/
lemma inclL_injective {p : ℕ} (k : Lists n.obj.n p) (kk : SimplexCategoryᵒᵖ) :
    Function.Injective ((inclL (X := X) k).app kk) := by
  intro a b h
  induction a using Orbit.BalSet.ind with
  | h c x =>
    induction b using Orbit.BalSet.ind with
    | h c' x' =>
      change Orbit.BalSet.mk _ _ c x.1 = Orbit.BalSet.mk _ _ c' x'.1 at h
      obtain ⟨g, h1, h2⟩ := (Orbit.BalSet.mk_eq_mk_iff _ _ _ _).1 h
      exact (Orbit.BalSet.mk_eq_mk_iff _ _ _ _).2 ⟨g, h1, Subtype.ext h2⟩

instance {p : ℕ} (k : Lists n.obj.n p) : Mono (inclL (X := X) k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro kk
  exact (CategoryTheory.mono_iff_injective _).2 (inclL_injective k kk)

variable (X n) in
/-- `∐_𝐤 C_𝐤 ×_{H_𝐤} X(𝐩)`. -/
abbrev SigX (p : ℕ) : SSet.{u} := SigmaSS fun k : Lists n.obj.n p => BalX X n k

variable (X n) in
/-- `∐_𝐤 C_𝐤 ×_{H_𝐤} L_p X`. -/
abbrev SigL (p : ℕ) : SSet.{u} := SigmaSS fun k : Lists n.obj.n p => BalL X n k

variable (X n) in
/-- The coproduct of the latching maps. -/
def sigIncl (p : ℕ) : SigL X n p ⟶ SigX X n p := sigmaMapSS fun k => inclL k

lemma sigIncl_injective (p : ℕ) (kk : SimplexCategoryᵒᵖ) :
    Function.Injective ((sigIncl X n p).app kk) := by
  rintro ⟨k, a⟩ ⟨k', b⟩ h
  have h1 := (Sigma.mk.inj_iff.1 h)
  obtain ⟨rfl, h2⟩ := h1
  exact Sigma.ext rfl (heq_of_eq (inclL_injective k kk (eq_of_heq h2)))

/-- **The coproduct of the latching maps is a monomorphism.** -/
instance (p : ℕ) : Mono (sigIncl X n p) := by
  rw [NatTrans.mono_iff_mono_app]
  intro kk
  exact (CategoryTheory.mono_iff_injective _).2 (sigIncl_injective p kk)

/-! ### The attaching maps -/

/-- `[c, x] ↦ [dBlk_𝐤 c, x]` on one balanced product. -/
def phiSet {p : ℕ} (k : Lists n.obj.n p) {kk : SimplexCategoryᵒᵖ} :
    (BalX X n k).obj kk → DSet X n kk :=
  Orbit.BalSet.lift (fun c x => DSet.mk (m := P p) (dBlk k c) x) fun c h x => by
    change DSet.mk (m := P p) (dBlk k ((CkAct k).act c h)) x =
      DSet.mk (m := P p) (dBlk k c) (xm X (permPi (blockPerm k h)) x)
    rw [dBlk_act]
    exact DSet.mk_rel (permPi (blockPerm k h)) (dBlk k c) x

lemma phiSet_mk {p : ℕ} (k : Lists n.obj.n p) {kk : SimplexCategoryᵒᵖ} (c : (Ck k).obj kk)
    (x : (Xp X p).obj kk) :
    phiSet k (Orbit.BalSet.mk _ _ c x) = DSet.mk (X := X) (n := n) (m := P p) (dBlk k c) x := rfl

variable (X n) in
/-- **The map `∐_𝐤 C_𝐤 ×_{H_𝐤} X(𝐩) ⟶ (D X)(𝐧)`.** -/
def Phi (p : ℕ) : SigX X n p ⟶ DS X n where
  app kk := TypeCat.ofHom fun e => phiSet e.1 e.2
  naturality kk kk' θ := by
    ext ⟨k, y⟩
    induction y using Orbit.BalSet.ind with
    | h c x =>
      change DSet.mk (m := P p) (dBlk k ((Ck k).map θ c)) ((Xp X p).map θ x) =
        DSet.mk (m := P p) ((dBlk k c).map θ.unop) (((X.obj (P p)).map θ).toFun x)
      rw [dBlk_map]
      rfl

lemma Phi_app_mk {p : ℕ} (k : Lists n.obj.n p) {kk : SimplexCategoryᵒᵖ} (c : (Ck k).obj kk)
    (x : (Xp X p).obj kk) :
    (Phi X n p).app kk ⟨k, Orbit.BalSet.mk _ _ c x⟩ = DSet.mk (m := P p) (dBlk k c) x := rfl

lemma range_Phi (p : ℕ) : SSet.Subcomplex.range (Phi X n p) ≤ Filt X n p := by
  rintro kk _ ⟨⟨k, y⟩, rfl⟩
  induction y using Orbit.BalSet.ind with
  | h c x => exact ⟨P p, dBlk k c, x, le_rfl, rfl⟩

variable (X n) in
/-- The corestriction `SigX ⟶ Filt p`. -/
def PhiF (p : ℕ) : SigX X n p ⟶ (Filt X n p : SSet.{u}) := SSet.Subcomplex.lift _ (range_Phi p)

lemma range_attach (p : ℕ) : SSet.Subcomplex.range (sigIncl X n p ≫ Phi X n p) ≤ FiltLt X n p := by
  rintro kk _ ⟨⟨k, y⟩, rfl⟩
  induction y using Orbit.BalSet.ind with
  | h c x =>
    obtain ⟨j, z, hz⟩ := (mem_L_iff X x.1).1 x.2
    change xm X (iPi _) z = x.1 at hz
    change DSet.mk (m := P p) (dBlk k c) x.1 ∈ _
    refine ⟨P _, (piLift _ (iPi (Finset.univ.erase j)).hom).comp (dBlk k c), z, ?_,
      (DSet.mk_rel _ _ z).trans (congrArg _ hz)⟩
    change (Finset.univ.erase j).card < p
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_lt (Fin.pos j) Nat.one_pos

variable (X n) in
/-- **The attaching map** `∐_𝐤 C_𝐤 ×_{H_𝐤} L_p X ⟶ F_{p-1}`. -/
def attach (p : ℕ) : SigL X n p ⟶ (FiltLt X n p : SSet.{u}) := SSet.Subcomplex.lift _ (range_attach p)

lemma attach_w (p : ℕ) :
    attach X n p ≫ SSet.Subcomplex.homOfLE (FiltLt_le p) = sigIncl X n p ≫ PhiF X n p := rfl

/-! ### The pushout -/

lemma isPushout_of_app {A B Z Q : SSet.{u}} {t : A ⟶ B} {l : A ⟶ Z} {r : B ⟶ Q} {b : Z ⟶ Q}
    (w : t ≫ r = l ≫ b) (h : ∀ kk, IsPushout (t.app kk) (l.app kk) (r.app kk) (b.app kk)) :
    IsPushout t l r b :=
  ⟨⟨w⟩, ⟨evaluationJointlyReflectsColimits _ fun kk =>
    (isColimitMapCoconePushoutCoconeEquiv _ w).2 (h kk).isColimit⟩⟩

lemma not_mem_L_of_not_range {p : ℕ} {kk : SimplexCategoryᵒᵖ} (k : Lists n.obj.n p)
    (c : (Ck k).obj kk) (x : (Xp X p).obj kk)
    (h : (⟨k, Orbit.BalSet.mk _ _ c x⟩ : (SigX X n p).obj kk) ∉ Set.range ((sigIncl X n p).app kk)) :
    x ∉ (L X p).obj kk := fun hx => h ⟨⟨k, Orbit.BalSet.mk _ _ c ⟨x, hx⟩⟩, rfl⟩

lemma effNum_Phi {p : ℕ} {kk : SimplexCategoryᵒᵖ} (k : Lists n.obj.n p) (c : (Ck k).obj kk)
    (x : (Xp X p).obj kk) (hx : x ∉ (L X p).obj kk) :
    inv X (DSet.mk (n := n) (m := P p) (dBlk k c) x) = NF.mk X (dBlk k c) x :=
  inv_mk_of_full X _ (effS_dBlk k c) hx

/-- **The latching pushout.** For every `p`, `F_p` is the pushout of
`F_{p-1} ← ∐_𝐤 C_𝐤 ×_{H_𝐤} L_p X ↪ ∐_𝐤 C_𝐤 ×_{H_𝐤} X(𝐩)` (`F_{-1} = FiltLt 0 = ∅`). -/
theorem isPushout (p : ℕ) :
    IsPushout (attach X n p) (sigIncl X n p) (SSet.Subcomplex.homOfLE (FiltLt_le p)) (PhiF X n p) := by
  refine isPushout_of_app (attach_w p) fun kk => ?_
  have hr : Mono ((SSet.Subcomplex.homOfLE (FiltLt_le (X := X) (n := n) p)).app kk) :=
    (CategoryTheory.mono_iff_injective _).2 fun a b h => by
      apply Subtype.ext
      have h' := congrArg Subtype.val h
      exact h'
  refine Types.isPushout_of_isPullback_of_mono' ?_ ?_ ?_
  · rw [Types.isPullback_iff]
    refine ⟨by rw [← NatTrans.comp_app, attach_w, NatTrans.comp_app], fun x₁ y₁ h => sigIncl_injective p kk h.2,
      fun x₂ x₃ h => ?_⟩
    obtain ⟨k, y⟩ := x₃
    induction y using Orbit.BalSet.ind with
    | h c x =>
      have hv : x₂.1 = DSet.mk (m := P p) (dBlk k c) x := congrArg Subtype.val h
      have hx : x ∈ (L X p).obj kk := by
        by_contra hx
        have h1 := (mem_FiltLt_iff (X := X) (n := n) x₂.1).1 x₂.2
        rw [hv] at h1
        unfold effNum at h1
        rw [effNum_Phi k c x hx] at h1
        exact lt_irrefl _ h1
      refine ⟨⟨k, Orbit.BalSet.mk _ _ c ⟨x, hx⟩⟩, Subtype.ext ?_, rfl⟩
      exact hv.symm
  · ext z
    simp only [Set.sup_eq_union, Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨m, d, x, hdx⟩ := DSet.mk_surjective z.1
    obtain ⟨p', e, x₀, hred⟩ := exists_reduces X d x
    have hz := (mem_Filt_iff (X := X) (n := n) z.1).1 z.2
    rw [← hdx, effNum_mk_of_reduces hred] at hz
    rcases hz.lt_or_eq with hlt | rfl
    · left
      refine ⟨⟨z.1, ?_⟩, rfl⟩
      rw [mem_FiltLt_iff, ← hdx, effNum_mk_of_reduces hred]
      exact hlt
    · right
      obtain ⟨k, τ, c, he⟩ := exists_block e (effS_of_reduces hred)
      refine ⟨⟨k, Orbit.BalSet.mk _ _ c (xm X (permPi τ) x₀)⟩, Subtype.ext ?_⟩
      change DSet.mk (m := P p') (dBlk k c) (xm X (permPi τ) x₀) = z.1
      rw [← hdx, mk_eq_of_reduces hred, he, DSet.mk_rel]
  · rintro ⟨k, y⟩ ⟨k', y'⟩ h₁ h₂ h
    induction y using Orbit.BalSet.ind with
    | h c x =>
      induction y' using Orbit.BalSet.ind with
      | h c' x' =>
        have hx := not_mem_L_of_not_range k c x h₁
        have hx' := not_mem_L_of_not_range k' c' x' h₂
        have hv : DSet.mk (X := X) (n := n) (m := P p) (dBlk k c) x =
            DSet.mk (m := P p) (dBlk k' c') x' := congrArg Subtype.val h
        have hinv := congrArg (inv X) hv
        rw [effNum_Phi k c x hx, effNum_Phi k' c' x' hx'] at hinv
        obtain ⟨τ, h1, h2⟩ := (NF.mk_eq_iff X _ _ _ _).1 hinv
        obtain ⟨rfl, g, hc, hτ⟩ := dBlk_eq_perm c c' τ h1
        refine Sigma.ext rfl (heq_of_eq ((Orbit.BalSet.mk_eq_mk_iff _ _ _ _).2 ⟨g, hc, ?_⟩))
        change xm X (permPi (blockPerm k g)) x = x'
        rw [← hτ]; exact h2

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Filt
