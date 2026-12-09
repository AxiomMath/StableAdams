module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.SmallerWordNaturality
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.AmbientInverse
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.MarkedInverse
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.SuffixExtension
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hybrid marked spans

The ambient
and ordinary inverse functors have the same factorization of the central `w`. The
constant-cotensor-prefix comparison and the retained constant-tensor-suffix comparison give the
literal hybrid span `R_q|_marked ⟵ R_hybrid ⟶ R_0`.

On the marked-only big hammocks, `H = R_hybrid` reads the positive columns as ordinary weak maps
and uses the ordinary (`K = Δ[0]`) canonical cotensor prefix and the level-`q` retained tensor
completions of the suffix. Then

* `hToRm : H ⟶ R_m ⋙ ι`: identity on the prefix, and on the suffix the comparison `κ` of the
  tensor completions at `Δ[q]` with the ordinary completions at `Δ[0]` (built from the pushout
  maps induced by the collapse `Δ[q] → Δ[0]`, `ConstantPositiveRunCompletion.RunOrd.completeKC`);
* `hToR : H ⟶ ι ⋙ R`: on the prefix the comparison of the canonical prefixes at `Δ[0]` and `Δ[q]`
  (`ConstantCotensorPrefixCompletion.CotPre.cmp`), identity on the suffix, followed by the identification of the readings
  (`BackwardIdentityInsertion.RNat.Rnat`).

All components are ordinary marked maps with identity external endpoints. This is not an
equality of the two algorithms (the tensor-completed families are not constant).
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Hybrid

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.ReadIns
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Zig StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Amb StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Marked
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.MarkedZ StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.RNat
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_comp oT_tens_comp dg_comp dg_id gC complete
  completeMap)
open StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd (KC completeKC gC_KC completeMap_KC res res_dg res_id dg_injective)
open StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre (canon canonMap OCRun cmp cmp_natural Cmp)
open StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv (markedOnly WqMarked)
open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd (Wc)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M}

lemma id_inj {r : ℕ} {U V : M} (s t : QA r U V) (h : (Push.id (M := M) r).map s =
    (Push.id (M := M) r).map t) : s = t := h

variable (q i j X Y) in
/-- The hybrid readings: ordinary prefix (level `0`), level-`q` suffix. -/
abbrev ρHy : RD (ιB q i j X Y) 0 q :=
  ρX (ιB q i j X Y) (fun c => c.property) (Push.res q) (Push.id q) res_inj id_inj

variable (q i j X Y) in
/-- The level-`q` readings of the marked-only hammocks by their ordinary weak maps. -/
abbrev ρAm : RD (ιB q i j X Y) q q :=
  ρX (ιB q i j X Y) (fun c => c.property) (Push.id q) (Push.id q) id_inj id_inj

variable (q i j X Y) in
/-- **The hybrid functor** `R_hybrid`. -/
def Hy : BBm q i j X Y ⥤ SS q i j X Y := Rf D (ρHy q i j X Y) (canonFP D _)

/-! ### The suffix comparison `κ` -/

section Kappa

variable (c : BBm q i j X Y)

/-- The hybrid input. -/
abbrev Ih (c : BBm q i j X Y) : In M 0 q i j (ob X) (ob Y) := (readG (ρHy q i j X Y)).obj c

/-- The ordinary input. -/
abbrev Im (c : BBm q i j X Y) : In M 0 0 i j (ob X) (ob Y) := (readG (ρB q i j X Y)).obj c

/-- **The comparison of the tensor completions at `Δ[q]` with the ordinary ones**, with the leg
and parameter equations. -/
def kap (l : ℕ) (hl : l ≤ j) : {κ : V D (Ih c) l hl ⟶ V D (Im c) l hl //
    v D (Ih c) l hl ≫ κ = v D (Im c) l hl ∧
      (st D (Ih c) l hl).G ≫ dg q κ = res q (st D (Im c) l hl).G} :=
  match l, hl with
  | 0, _ => ⟨𝟙 _, Category.comp_id _, by
      change 𝟙 _ ≫ dg q (𝟙 _) = res q (𝟙 _)
      rw [dg_id, res_id, Category.id_comp]⟩
  | l + 1, h =>
    let k := kap l (Nat.le_of_succ_le h)
    let kc : KC (preS (st D (Ih c) l (Nat.le_of_succ_le h)) ((Ih c).g l h))
        (preS (st D (Im c) l (Nat.le_of_succ_le h)) ((Im c).g l h)) :=
      ⟨𝟙 _, k.1, k.2.1.trans (Category.id_comp _).symm, by
        change dg q _ = dg q (𝟙 _) ≫ res q (dg 0 _)
        rw [dg_id, Category.id_comp, res_dg], k.2.2⟩
    ⟨(completeKC D kc).κ, (completeKC D kc).hι.trans (Category.id_comp _), (completeKC D kc).hG⟩

/-- The one-step comparison data. -/
def kc (l : ℕ) (h : l < j) : KC (preS (st D (Ih c) l h.le) ((Ih c).g l h))
    (preS (st D (Im c) l h.le) ((Im c).g l h)) :=
  ⟨𝟙 _, (kap D c l h.le).1, (kap D c l h.le).2.1.trans (Category.id_comp _).symm, by
    change dg q _ = dg q (𝟙 _) ≫ res q (dg 0 _)
    rw [dg_id, Category.id_comp, res_dg], (kap D c l h.le).2.2⟩

lemma kap_succ (l : ℕ) (h : l < j) : (kap D c (l + 1) h).1 = (completeKC D (kc D c l h)).κ :=
  rfl

lemma kap_nat {c c' : BBm q i j X Y} (φ : c ⟶ c') (l : ℕ) (h : l ≤ j) :
    (stM D ((readG (ρHy q i j X Y)).map φ) l h).1 ≫ (kap D c' l h).1 =
      (kap D c l h).1 ≫ (stM D ((readG (ρB q i j X Y)).map φ) l h).1 := by
  induction l with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ l ih =>
    rw [kap_succ D c l h, kap_succ D c' l h, stM_succ, stM_succ]
    exact completeMap_KC _ _ _ _ (ih (Nat.le_of_succ_le h))

end Kappa

/-- **`R_hybrid ⟶ R_m ⋙ ι`**: identity on the ordinary prefix, `κ` on the suffix. -/
def toRmH : CD1.Hom (Rcd D (readG (ρHy q i j X Y)) (Push.res q) (Push.id q) (canonFP D _))
    (Rcd D (readG (ρB q i j X Y)) (Push.res q) (Push.res q) (canonFP D _)) where
  η c :=
    { vP := fun l h => 𝟙 _
      vS := fun l h => ld q (kap D c l h).1
      hP := fun l h => (FixedWordRoofCompression.RC.Wq' (M := M) q).id_mem _
      hS := fun l h => Wq_ld ((weakEquivalences M).of_precomp _ _
        (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (v_tc D _ l h)) (by
          rw [(kap D c l h).2.1]; exact ReducedFreeAlgebraMonad.MixedConv.we_of_tc (v_tc D _ l h)))
      nP := fun l h => (Category.comp_id _).trans (Category.id_comp _).symm
      nS := fun l h => gC_KC (kc D c l h)
      nj := CD1.conj_of_heq _ _ ((FreeFactorHammockSplitting.Ins.hid' (pk_congr (q := q)
        (hU' := V_cf D (Ih c) 0 (Nat.zero_le _))
        (canon (run D ((readG (ρHy q i j X Y)).obj c))).top)).trans
          (heq_of_eq (ld_id (q := q))).symm)
      na := (Category.id_comp _).symm
      nb := by
        refine (ld_comp _ _).symm.trans (congrArg (ld q) ?_)
        rw [Category.assoc, (kap D c j le_rfl).2.1]
        rfl }
  nP φ l h := (Category.comp_id _).trans (Category.id_comp _).symm
  nS φ l h := ld_sq (kap_nat D φ l h)

/-- **The hybrid span, first leg**: `R_hybrid ⟶ R_m ⋙ ι`. -/
def hToRm : Hy D q i j X Y ⟶ Rm D q i j X Y ⋙ ιS q i j X Y := CD1.nat (toRmH D)

/-! ### The prefix comparison -/

section Pre

variable (c : BBm q i j X Y)

/-- The level-`q` input of a marked-only hammock read by its ordinary weak maps. -/
abbrev Ia (c : BBm q i j X Y) : In M q q i j (ob X) (ob Y) := (readG (ρAm q i j X Y)).obj c

/-- The ordinary positive prefix of a marked-only hammock. -/
def Oc : OCRun M i where
  A := (Ih c).A
  hA := (Ih c).hA
  f l h := oc (ιB q i j X Y) (fun c => c.property) c (l + 1) (by change _ < i + j + 3; omega)
    (mpm2_s_P _ (by omega) (by omega) _)
  hf l h := oc_W _ _ c _ _ _
  T := T D (Ih c)
  hT := T_cf D (Ih c)
  t := p D (Ih c)
  ht := p_tf D (Ih c)

lemma ld_eqToHom_heq {U U' : M} {hU : cfProperty M U} {hU' : cfProperty M U'} (h : U = U') :
    HEq (ld q (hU := hU) (hV := hU') (eqToHom h)) (𝟙 (pk q U' hU')) := by
  subst h; rw [eqToHom_refl, ld_id]

/-- The comparison of the canonical prefixes at `Δ[0]` and `Δ[q]`. -/
abbrev Cc : Cmp (D := D) (q := q) (canon ((Oc D c).run D 0)) (canon ((Oc D c).run D q)) :=
  cmp (D := D) (q := q) (Oc D c)

lemma Cc_na : ((canonFP D (readG (ρHy q i j X Y))).P c).u 0 (Nat.zero_le _) ≫ (Ih c).a =
    (Cc D c).c 0 (Nat.zero_le _) ≫
      ((canonFP D (readG (ρAm q i j X Y))).P c).u 0 (Nat.zero_le _) ≫ (Ia c).a :=
  (congrArg (fun t => t ≫ (Ih c).a) ((Cc D c).hu 0 (Nat.zero_le _))).symm.trans
    (Category.assoc _ _ _)

/-- The map of ordinary prefixes induced by a map of marked-only hammocks. -/
def Oφ {c c' : BBm q i j X Y} (φ : c ⟶ c') : ConstantCotensorPrefixCompletion.CotPre.OCRun.Hom (Oc D c) (Oc D c') where
  α := ((readG (ρHy q i j X Y)).map φ : In.Hom _ _).αA
  wα := ((readG (ρHy q i j X Y)).map φ : In.Hom _ _).wA
  αT := zMap D ((readG (ρHy q i j X Y)).map φ)
  wT := zMap_weak D _
  hf l h := dg_injective (q := q) ((dg_comp _ _).trans
    ((((readG (ρAm q i j X Y)).map φ : In.Hom _ _).sf l h).trans (dg_comp _ _).symm))
  ht := (zMap_p D _).symm

end Pre

lemma stM_hy {c c' : BBm q i j X Y} (φ : c ⟶ c') (l : ℕ) (h : l ≤ j) :
    (stM D ((readG (ρHy q i j X Y)).map φ) l h).1 =
      (stM D ((readG (ρAm q i j X Y)).map φ) l h).1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [stM_succ, stM_succ]
    exact completeMap_eq D _ _ (ih (Nat.le_of_succ_le h))

/-- **`R_hybrid ⟶ R_q`** (level-`q` reading): the prefix comparison `cmp`, identity on the
suffix. -/
def toAm : CD1.Hom (Rcd D (readG (ρHy q i j X Y)) (Push.res q) (Push.id q) (canonFP D _))
    (Rcd D (readG (ρAm q i j X Y)) (Push.id q) (Push.id q) (canonFP D _)) where
  η c :=
    { vP := fun l h => ld q ((Cc D c).c l h)
      vS := fun l h => 𝟙 ((Rcd D (readG (ρHy q i j X Y)) (Push.res q) (Push.id q)
        (canonFP D _)).S c l h)
      hP := fun l h => Wq_ld ((Cc D c).weak l h)
      hS := fun l h => (FixedWordRoofCompression.RC.Wq' (M := M) q).id_mem _
      nP := fun l h => ((Cc D c).seam l h).symm
      nS := fun l h => (Category.comp_id _).trans (Category.id_comp _).symm
      nj := CD1.conj_of_heq _ _ ((heq_of_eq (congrArg (fun t => ld q (hU := StrongCotensorPrefixRefinement.Prefix.Prefix.hU _ i le_rfl)
          (hV := StrongCotensorPrefixRefinement.Prefix.Prefix.hU _ i le_rfl) t) ((Cc D c).htop))).trans
        ((ld_eqToHom_heq _).trans (FreeFactorHammockSplitting.Ins.hid' (pk_congr (q := q)
          (hU' := V_cf D (Ih c) 0 (Nat.zero_le _)) (canon ((Oc D c).run D q)).top))))
      na := (congrArg (dg q) (Cc_na D c)).trans (dg_comp _ _)
      nb := Category.comp_id _ }
  nP φ l h := ld_sq (cmp_natural (D := D) (q := q) (Oφ D φ) l h).symm
  nS φ l h := (Category.comp_id _).trans ((congrArg (ld q) (stM_hy D φ l h)).trans
    (Category.id_comp _).symm)

/-- The identification of the two level-`q` readings of marked-only hammocks. -/
def τA : readG (ρAm q i j X Y) ⟶ readG (ρA (ιB q i j X Y)) where
  app c :=
    { αA := fun l h => 𝟙 _
      αB := fun l h => 𝟙 _
      wA := fun l h => (weakEquivalences M).id_mem _
      wB := fun l h => (weakEquivalences M).id_mem _
      sa := (Category.id_comp _).symm
      sw := (Category.comp_id _).trans (Category.id_comp _).symm
      sb := Category.comp_id _
      sf := fun l h => by
        erw [dg_id, dg_id, Category.comp_id, Category.id_comp]
        exact dg_oc _ _ c _ _ _
      sg := fun l h => by
        erw [dg_id, dg_id, Category.comp_id, Category.id_comp]
        exact dg_oc _ _ c _ _ _ }
  naturality c c' φ := In.hom_ext (fun l h => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun l h => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- **The hybrid span, second leg**: `R_hybrid ⟶ ι ⋙ R`. -/
def hToR : Hy D q i j X Y ⟶ ιB q i j X Y ⋙ Ramb D q i j X Y :=
  CD1.nat (toAm D) ≫ CD1.nat (Rnat D (Push.id q) (Push.id q) (τA (q := q) (i := i) (j := j)
    (X := X) (Y := Y)))

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Hybrid
