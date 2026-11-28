module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.NormalWord
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.FreeFactor
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluation
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.FreeCategory.RowEvaluationTransport
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `(𝔖K_q, 𝔖L_q)` is a free pair for a monomorphism `L ⟶ K` bijective on vertices

Generic. For a monomorphism `i : L ⟶ K` of simplicial sets:

* `rigMap_rz`: `𝔖 i` sends the realization of a word to the realization of the pushed word;
* `Mx`, `Ex`: the normal beads of `K` lying, resp. not lying, in `L`; `pl` the beads of
  a path of `Path(Mx ⊔ Ex)`; `pl_inj`, `pl_surj`: paths are exactly normal words;
* `phiF : Path(Mx ⊔ Ex) ⥤ 𝔖K_q` (generators to bead letters), bijective on every hom
  (`phiF_bijective`, from `nfEquiv`), with inverse `psiF` (`psiF_phiF`, `phiF_psiF`);
* `markLq i q`: arrows of `𝔖K_q` all of whose normal beads lie in `L`; `psiF_rel`, `phiF_rel`:
  `Ψ, Φ` are relative for `markLq` and `Path(Mx)`;
* `markLq_rigMap`, `markLq_lift`: `markLq` is exactly the image of `𝔖L_q` (`lift_word`,
  `nf_rigMap_mono`);
* **`markL i hs`**: the degreewise marking of `𝔖K` by `𝔖L` (`i` surjective on vertices);
* **`markL_row`**: the row evaluation `H(𝔖K_q, 𝔖L_q)(x, y) → 𝔖K_q[𝔖L_q⁻¹](x, y)` is weak for
  every degree `q` (free factor, through `weak_evMap_of_iso`).
-/

open CategoryTheory Simplicial Opposite
universe u
noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

variable {K L : SSet.{u}} (i : L ⟶ K)

/-- Push a bead along `i`. -/
def nbPush {q : ℕ} (b : NB L q) : NB K q := ⟨b.m, i.app _ b.τ, b.F⟩

lemma nbPush_src {q : ℕ} (b : NB L q) : (nbPush i b).src = i.app _ b.src := vtx_push i _ _
lemma nbPush_tgt {q : ℕ} (b : NB L q) : (nbPush i b).tgt = i.app _ b.tgt := vtx_push i _ _

lemma chn_push {q : ℕ} (l : List (NB L q)) : ∀ (x y : L _⦋0⦌), Chn x y l →
    Chn (i.app _ x) (i.app _ y) (l.map (nbPush i)) := by
  induction l with
  | nil => intro x y h; exact congrArg _ h
  | cons b l ih =>
    intro x y h
    exact ⟨(nbPush_src i b).trans (congrArg _ h.1), (nbPush_tgt i b) ▸ ih b.tgt y h.2⟩

lemma rz_src {q : ℕ} (l : List (NB K q)) {x x' y : K _⦋0⦌} (e : x = x') (h : Chn x y l)
    (h' : Chn x' y l) : rz l x y h = eqToHom (congrArg (mkO K q) e) ≫ rz l x' y h' := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- **`𝔖 i` on realizations**: push the beads. -/
theorem rigMap_rz {q : ℕ} (l : List (NB L q)) : ∀ (x y : L _⦋0⦌) (h : Chn x y l),
    ((rigMap i).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz l x y h) =
      rz (l.map (nbPush i)) (i.app _ x) (i.app _ y) (chn_push i l x y h) := by
  induction l with
  | nil =>
    intro x y h
    subst h
    change ((rigData i).lev q).map (𝟙 _) = 𝟙 _
    exact ((rigData i).lev q).map_id _
  | cons b l ih =>
    intro x y h
    change ((rigData i).lev q).map (gen _ ≫ rz l b.tgt y h.2) = gen _ ≫ _
    rw [Functor.map_comp]
    have := ih b.tgt y h.2
    change ((rigData i).lev q).map (rz l b.tgt y h.2) = _ at this
    rw [this, rz_src (l.map (nbPush i)) (nbPush_tgt i b) _ (chn_push i l b.tgt y h.2)]
    erw [LetterData.lev_gen]
    exact (congrArg (· ≫ rz (l.map (nbPush i)) (i.app _ b.tgt) (i.app _ y) _)
      (gen_eqToHom (nbPush i b).lt ⟨(nbPush_src i b).trans (congrArg _ h.1), rfl⟩
        (nbPush_tgt i b)).symm).trans (Category.assoc _ _ _)

lemma nbPush_normal_iff [Mono i] {q : ℕ} (b : NB L q) : (nbPush i b).Normal ↔ b.Normal := by
  unfold NB.Normal nbPush
  simp only
  rw [SSet.nonDegenerate_iff_of_mono i]

/-- A bead of `K` **lies in `L`**. -/
def InL {q : ℕ} (b : NB K q) : Prop := ∃ τ' : L _⦋b.m + 1⦌, i.app _ τ' = b.τ

lemma inL_push {q : ℕ} (b : NB L q) : InL i (nbPush i b) := ⟨b.τ, rfl⟩

/-! ### The free pair `(𝔖K_q, 𝔖L_q)` -/

variable (q : ℕ)

/-- Normal beads of `K` in `L`. -/
def Mx (x y : K _⦋0⦌) : Type u := {b : NB K q // b.Normal ∧ InL i b ∧ b.src = x ∧ b.tgt = y}
/-- Normal beads of `K` not in `L`. -/
def Ex (x y : K _⦋0⦌) : Type u := {b : NB K q // b.Normal ∧ ¬ InL i b ∧ b.src = x ∧ b.tgt = y}

variable {i q}

/-- The bead of a letter. -/
def lb {x y : K _⦋0⦌} (e : Mx i q x y ⊕ Ex i q x y) : NB K q :=
  match e with
  | Sum.inl m => m.1
  | Sum.inr e => e.1

lemma lb_normal {x y : K _⦋0⦌} (e : Mx i q x y ⊕ Ex i q x y) : (lb e).Normal := by
  rcases e with e | e <;> exact e.2.1

lemma lb_src {x y : K _⦋0⦌} (e : Mx i q x y ⊕ Ex i q x y) : (lb e).src = x := by
  rcases e with e | e <;> exact e.2.2.2.1

lemma lb_tgt {x y : K _⦋0⦌} (e : Mx i q x y ⊕ Ex i q x y) : (lb e).tgt = y := by
  rcases e with e | e <;> exact e.2.2.2.2

/-- The beads of a path. -/
def pl {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) : List (NB K q) :=
  match p with
  | Quiver.Path.nil => []
  | Quiver.Path.cons p e => pl p ++ [lb e]

lemma pl_chn {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) : Chn (K := K) x y (pl p) := by
  induction p with
  | nil => rfl
  | cons p e ih => exact chn_append _ _ ih ⟨lb_src e, lb_tgt e⟩

lemma pl_normal {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) : ∀ b ∈ pl p, b.Normal := by
  induction p with
  | nil => intro b hb; exact absurd hb List.not_mem_nil
  | cons p e ih =>
    intro b hb
    rcases List.mem_append.1 hb with h | h
    · exact ih b h
    · rw [List.mem_singleton.1 h]; exact lb_normal e

lemma pl_comp {x y z : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) (p' : Quiver.Path y z) :
    pl (p.comp p') = pl p ++ pl p' := by
  induction p' with
  | nil => exact (List.append_nil _).symm
  | cons p' e ih =>
    change pl (p.comp p') ++ [lb e] = pl p ++ (pl p' ++ [lb e])
    rw [ih, List.append_assoc]

lemma pl_toPath {x y : MEQ (Mx i q) (Ex i q)} (e : x ⟶ y) : pl e.toPath = [lb e] := rfl

open Classical in
/-- The letter of a normal bead. -/
def lOf (b : NB K q) (hb : b.Normal) :
    @Quiver.Hom (MEQ (Mx i q) (Ex i q)) _ b.src b.tgt :=
  if h : InL i b then (Sum.inl ⟨b, hb, h, rfl, rfl⟩ : Mx i q _ _ ⊕ Ex i q _ _)
  else (Sum.inr ⟨b, hb, h, rfl, rfl⟩ : Mx i q _ _ ⊕ Ex i q _ _)

lemma lb_lOf (b : NB K q) (hb : b.Normal) : lb (lOf (i := i) b hb) = b := by
  unfold lOf; split_ifs <;> rfl

lemma pl_surj (l : List (NB K q)) : ∀ (x y : K _⦋0⦌), (∀ b ∈ l, b.Normal) → Chn x y l →
    ∃ p : @Quiver.Path (MEQ (Mx i q) (Ex i q)) _ x y, pl p = l := by
  induction l with
  | nil => intro x y _ h; subst h; exact ⟨Quiver.Path.nil, rfl⟩
  | cons b l ih =>
    intro x y hn h
    obtain ⟨p', hp'⟩ := ih b.tgt y (fun b' hb' => hn b' (List.mem_cons_of_mem _ hb')) h.2
    obtain rfl := h.1
    refine ⟨(lOf (i := i) b (hn b List.mem_cons_self)).toPath.comp p', ?_⟩
    refine (pl_comp (x := (b.src : MEQ (Mx i q) (Ex i q))) _ p').trans ?_
    change [lb (lOf (i := i) b (hn b List.mem_cons_self))] ++ pl p' = _
    rw [lb_lOf, hp']
    rfl

lemma lb_inj {x y : K _⦋0⦌} (e e' : Mx i q x y ⊕ Ex i q x y) (h : lb e = lb e') : e = e' := by
  rcases e with e | e <;> rcases e' with e' | e'
  · exact congrArg Sum.inl (Subtype.ext h)
  · have h' : e.1 = e'.1 := h
    exact absurd (h' ▸ e.2.2.1) e'.2.2.1
  · have h' : e.1 = e'.1 := h
    exact absurd (h'.symm ▸ e'.2.2.1) e.2.2.1
  · exact congrArg Sum.inr (Subtype.ext h)

lemma pl_inj {x : MEQ (Mx i q) (Ex i q)} {y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    ∀ (p' : Quiver.Path x y), pl p = pl p' → p = p' := by
  induction p with
  | nil =>
    intro p' h
    cases p' with
    | nil => rfl
    | cons p' e' => exact absurd h.symm (by simp [pl])
  | cons p e ih =>
    intro p' h
    cases p' with
    | nil => exact absurd h (by simp [pl])
    | cons p' e' =>
      have h2 : pl p = pl p' ∧ [lb e] = [lb e'] := List.append_inj' h rfl
      have hl : lb e = lb e' := List.singleton_inj.1 h2.2
      have hb := (lb_src e).symm.trans ((congrArg NB.src hl).trans (lb_src e'))
      subst hb
      obtain rfl := ih p' h2.1
      obtain rfl := lb_inj e e' hl
      rfl

/-! ### The functor `Φ : Path(Mx ⊔ Ex) ⥤ 𝔖K_q` -/

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- On letters. -/
def phiQ : MEQ (Mx i q) (Ex i q) ⥤q Deg (RigS K) q where
  obj v := toDeg q (ForgetEnrichment.of SSet.{u} (Rig.mk (show K _⦋0⦌ from v)))
  map {x y} e := (gen (⟨(lb e).lt, lb_src e, lb_tgt e⟩ : @Quiver.Hom (Q K q) _ x y) :
    mkO K q x ⟶ mkO K q y)

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- **`Φ : Path(Mx ⊔ Ex) ⥤ 𝔖K_q`.** -/
def phiF : Cf (Mx i q) (Ex i q) ⥤ Deg (RigS K) q := Paths.lift phiQ

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_map {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    ((phiF (i := i) (q := q)).map p : mkO K q x ⟶ mkO K q y) = rz (pl p) x y (pl_chn p) := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change ((phiF (i := i) (q := q)).map p : mkO K q _ ⟶ mkO K q _) ≫ gen _ = _
    refine (congrArg (· ≫ _) ih).trans (Eq.trans ?_
      (rz_append (pl p) [lb e] (pl_chn p) ⟨lb_src e, lb_tgt e⟩).symm)
    exact congrArg (_ ≫ ·) (gen_eqToHom (lb e).lt ⟨lb_src e, rfl⟩ (lb_tgt e)).symm

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_map_eq {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    ((phiF (i := i) (q := q)).map p : mkO K q x ⟶ mkO K q y) =
      nfEquiv q x y ⟨pl p, pl_normal p, pl_chn p⟩ := phiF_map p

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_bijective (x y : Cf (Mx i q) (Ex i q)) :
    Function.Bijective (fun p : x ⟶ y => (phiF (i := i) (q := q)).map p) := by
  constructor
  · intro p p' h
    have h' := (phiF_map_eq (i := i) p).symm.trans (h.trans (phiF_map_eq p'))
    exact pl_inj p p' (congrArg Subtype.val ((nfEquiv q _ _).injective h'))
  · intro f
    obtain ⟨⟨l, hn, hc⟩, hl⟩ := (nfEquiv q x y).surjective f
    obtain ⟨p, hp⟩ := pl_surj (i := i) l x y hn hc
    refine ⟨p, (phiF_map_eq p).trans (Eq.trans ?_ hl)⟩
    congr 1
    exact Subtype.ext hp

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- The vertex of an object of `𝔖K_q`. -/
def dv (x : Deg (RigS K) q) : K _⦋0⦌ := (ForgetEnrichment.to SSet.{u} (C := Rig K) x).as

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_obj_dv (x : Deg (RigS K) q) : (phiF (i := i) (q := q)).obj (vx (dv x)) = x := rfl

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- The inverse bijection on arrows. -/
def psiE (x y : Deg (RigS K) q) :
    (x ⟶ y) ≃ (vx (M := Mx i q) (E := Ex i q) (dv x) ⟶ vx (dv y)) :=
  (Equiv.ofBijective _ (phiF_bijective (i := i) (q := q) _ _)).symm

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_psiE {x y : Deg (RigS K) q} (f : x ⟶ y) : (phiF (i := i) (q := q)).map (psiE x y f) = f :=
  (Equiv.ofBijective _ (phiF_bijective (i := i) (q := q) _ _)).apply_symm_apply f

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- **`Ψ : 𝔖K_q ⥤ Path(Mx ⊔ Ex)`**, the inverse isomorphism. -/
def psiF : Deg (RigS K) q ⥤ Cf (Mx i q) (Ex i q) where
  obj x := vx (dv x)
  map {x y} f := psiE x y f
  map_id x := (phiF_bijective (i := i) (q := q) _ _).1 ((phiF_psiE (𝟙 x)).trans
    ((phiF (i := i) (q := q)).map_id (vx (dv x))).symm)
  map_comp {x y z} f g := (phiF_bijective (i := i) (q := q) _ _).1 ((phiF_psiE (f ≫ g)).trans
    ((congrArg₂ (· ≫ ·) (phiF_psiE f) (phiF_psiE g)).symm.trans
      ((phiF (i := i) (q := q)).map_comp (psiE x y f) (psiE y z g)).symm))

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
theorem psiF_phiF : psiF (i := i) (q := q) ⋙ phiF = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun x => phiF_obj_dv (i := i) x) fun _ _ f => heq_of_eq (phiF_psiE f)

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
theorem phiF_psiF : phiF ⋙ psiF (i := i) (q := q) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ p =>
    heq_of_eq ((Equiv.ofBijective _ (phiF_bijective (i := i) (q := q) _ _)).symm_apply_apply p)

/-! ### The marking `𝔖L ⊆ 𝔖K` -/

/-- The normal form of an arrow of `𝔖K_q`, as a list of beads. -/
def nfl {x y : K _⦋0⦌} (f : mkO K q x ⟶ mkO K q y) : List (NB K q) := (nfF q).map f

lemma isM_iff_pl {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    IsM p ↔ ∀ b ∈ pl p, InL i b := by
  induction p with
  | nil => exact ⟨fun _ b hb => absurd hb List.not_mem_nil, fun _ => rfl⟩
  | cons p e ih =>
    rcases e with m | e
    · refine (isM_cons_m p m).trans (ih.trans ⟨fun h b hb => ?_, fun h b hb => h b
        (List.mem_append_left _ hb)⟩)
      rcases List.mem_append.1 hb with hb | hb
      · exact h b hb
      · rw [List.mem_singleton.1 hb]; exact m.2.2.1
    · refine ⟨fun h => absurd h (not_isM_cons_e p e), fun h => absurd (h e.1
        (List.mem_append_right _ (List.mem_singleton.2 rfl))) e.2.2.1⟩

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma nfF_phiF {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    nfl ((phiF (i := i) (q := q)).map p : mkO K q x ⟶ mkO K q y) = pl p := by
  rw [phiF_map]
  exact nfF_rz _ _ _ _ (pl_normal p)

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma pl_psiF {x y : Deg (RigS K) q} (f : x ⟶ y) :
    pl ((psiF (i := i) (q := q)).map f) = nfl (f : mkO K q (dv x) ⟶ mkO K q (dv y)) := by
  have := nfF_phiF (i := i) ((psiF (i := i) (q := q)).map f)
  rw [show (phiF (i := i) (q := q)).map ((psiF (i := i) (q := q)).map f) = f from phiF_psiE f]
    at this
  exact this.symm

variable (i) in
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
/-- The degree-`q` marking: all normal beads lie in `L`. -/
def markLq (q : ℕ) : MorphismProperty (Deg (RigS K) q) := fun x y f =>
  ∀ b ∈ nfl (f : mkO K q (dv x) ⟶ mkO K q (dv y)), InL i b

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma psiF_rel : markLq i q ≤ (WM (Mx i q) (Ex i q)).inverseImage (psiF (i := i) (q := q)) :=
  fun x y f hf => (isM_iff_pl _).2 (by rw [pl_psiF]; exact hf)

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification in
lemma phiF_rel : WM (Mx i q) (Ex i q) ≤ (markLq i q).inverseImage (phiF (i := i) (q := q)) :=
  fun x y p hp => by
    have h := nfF_phiF (i := i) (q := q) p
    have h2 := (isM_iff_pl p).1 hp
    rw [← h] at h2
    exact h2

lemma markLq_rigMap [Mono i] (x' y' : L _⦋0⦌)
    (w : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x' : Rig L) (Rig.mk y')).obj (op ⦋q⦌)) :
    ∀ b ∈ nfl (((rigMap i).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w :
      mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y')), InL i b := by
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q x' y').surjective w
  intro b hb
  have e : nfl (((rigMap i).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) (rz l x' y' hc) :
      mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y')) = l.map (RigidifiedRightCone.NB.push i) :=
    HomwiseAnodyneRigidification.nf_rigMap_mono i l x' y' hc hn
  change b ∈ nfl (((rigMap i).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) (rz l x' y' hc) :
      mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y')) at hb
  rw [e] at hb
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
  exact ⟨b'.τ, rfl⟩

lemma markLq_lift [Mono i] {x' y' : L _⦋0⦌} (f : mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y'))
    (hf : ∀ b ∈ nfl f, InL i b) :
    ∃ w : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x' : Rig L) (Rig.mk y')).obj (op ⦋q⦌),
      ((rigMap i).map (Rig.mk x') (Rig.mk y')).app (op ⦋q⦌) w = f := by
  obtain ⟨⟨l, hn, hc⟩, rfl⟩ := (nfEquiv q (i.app _ x') (i.app _ y')).surjective f
  change ∀ b ∈ nfl (rz l _ _ hc), InL i b at hf
  have hl : nfl (rz l _ _ hc) = l := nfF_rz _ _ _ _ hn
  rw [hl] at hf
  exact HomwiseAnodyneRigidification.lift_word i l x' y' hc (fun b hb => (hf b hb))

lemma nfl_id (x : K _⦋0⦌) : nfl (𝟙 (mkO K q x)) = [] := (nfF q).map_id _

lemma nfl_comp {x y z : K _⦋0⦌} (f : mkO K q x ⟶ mkO K q y) (g : mkO K q y ⟶ mkO K q z) :
    nfl (f ≫ g) = nfl f ++ nfl g := (nfF q).map_comp f g

lemma nfl_heq {x y x' y' : K _⦋0⦌} (hx : x = x') (hy : y = y') (f : mkO K q x ⟶ mkO K q y)
    (f' : mkO K q x' ⟶ mkO K q y') (h : HEq f f') : nfl f = nfl f' := by
  subst hx hy
  rw [eq_of_heq h]

/-- **A single letter of a simplex in the image of `i` has all its normal beads in `L`.** -/
lemma markLq_gen [Mono i] {n : ℕ} (σ' : L _⦋n⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋q⦌)) {x y : K _⦋0⦌}
    (h : vtx K (i.app _ σ') a = x ∧ vtx K (i.app _ σ') b = y) :
    ∀ bd ∈ nfl (gen (⟨⟨n, i.app _ σ', a, b, p⟩, h⟩ : @Quiver.Hom (Q K q) _ x y)), InL i bd := by
  have hm := markLq_rigMap (i := i) (q := q) (vtx L σ' a) (vtx L σ' b)
    (gen (⟨⟨n, σ', a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q L q) _ (vtx L σ' a) (vtx L σ' b)))
  have e : ((rigMap i).map (Rig.mk (vtx L σ' a)) (Rig.mk (vtx L σ' b))).app (op ⦋q⦌)
      (gen (⟨⟨n, σ', a, b, p⟩, rfl, rfl⟩ : @Quiver.Hom (Q L q) _ (vtx L σ' a) (vtx L σ' b))) =
      gen (pushE i (⟨⟨n, σ', a, b, p⟩, rfl, rfl⟩ :
        @Quiver.Hom (Q L q) _ (vtx L σ' a) (vtx L σ' b))) :=
    (rigData i).lev_gen q _
  rw [e] at hm
  rw [nfl_heq (h.1.symm.trans (vtx_push i σ' a)) (h.2.symm.trans (vtx_push i σ' b)) _ _
    (gen_heq (h.1.symm.trans (vtx_push i σ' a)) (h.2.symm.trans (vtx_push i σ' b)) _ _ _)]
  exact hm

variable (i) in
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord in
/-- **The degreewise marking `𝔖L ⊆ 𝔖K`** of a monomorphism `i : L ⟶ K` bijective on vertices:
the arrows of `𝔖K_q` all of whose normal beads lie in `L`. -/
def markL [Mono i] (hs : Function.Surjective (i.app (op ⦋0⦌))) : DegMarking (RigS K) where
  U q := markLq i q
  mult q :=
    { id_mem := fun x b hb => by
        change b ∈ nfl (𝟙 (mkO K q (dv x))) at hb
        rw [nfl_id] at hb
        exact absurd hb List.not_mem_nil
      comp_mem := fun {x y z} f g hf hg b hb => by
        have e := nfl_comp (q := q) (f : mkO K q (dv x) ⟶ mkO K q (dv y))
          (g : mkO K q (dv y) ⟶ mkO K q (dv z))
        have hb' : b ∈ nfl (CategoryStruct.comp (obj := C K q) (f : mkO K q (dv x) ⟶ mkO K q (dv y))
          (g : mkO K q (dv y) ⟶ mkO K q (dv z))) := hb
        rw [e] at hb'
        rcases List.mem_append.1 hb' with h | h
        · exact hf b h
        · exact hg b h }
  compat {p q} θ := fun x y f hf => by
    obtain ⟨x0⟩ := x
    obtain ⟨y0⟩ := y
    obtain ⟨x', rfl⟩ := hs x0
    obtain ⟨y', rfl⟩ := hs y0
    obtain ⟨w, hw⟩ := markLq_lift (i := i) (q := q) (f : mkO K q (i.app _ x') ⟶ mkO K q (i.app _ y')) hf
    have hnat := ConcreteCategory.congr_hom (((rigMap i).map (Rig.mk x') (Rig.mk y')).naturality θ.op) w
    change markLq i p ((EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk (i.app _ x') : Rig K)
      (Rig.mk (i.app _ y'))).map θ.op f)
    rw [← hw]
    erw [← hnat]
    exact markLq_rigMap (i := i) (q := p) x' y' _

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord in
/-- **Row evaluation is weak in every degree of `(𝔖K, 𝔖L)`** (free pair, Dugger–Spivak normal
forms). -/
theorem markL_row [Mono i] (hs : Function.Surjective (i.app (op ⦋0⦌))) (q : ℕ)
    (x y : Deg (RigS K) q) :
    SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.RE.evMap ((markL i hs).U q) x y) :=
  weak_evMap_of_iso ((markL i hs).U q) (psiF (i := i) (q := q)) phiF psiF_phiF phiF_psiF psiF_rel phiF_rel
    x y

end StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
