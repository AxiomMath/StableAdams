module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankedWordNormalForm
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Maps
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.BeadReduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Couniversality of flankification and terminal reduced objects

Flanked objects of `ℱ_q(K; x, y)` are the flagged necklaces `fnOver A v` of normal words `v` of a
necklace `A` (in particular every flankification `flank P` is one).

* **`flank_couniv`**: every map `fnOver A v ⟶ P` factors uniquely through `flankι P : flank P ⟶ P`;
* **`red_terminal`**: if `w` is the normal word of the value of `fnOver A v`, there is exactly one
  map `fnOver A v ⟶ flank (fnOf w)`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

variable {K : SSet.{u}} {q : ℕ} {x y : K _⦋0⦌}

/-- The flag condition of a morphism of flagged necklaces, read on normal forms. -/
lemma flags_of_hom {Q P : FN K q x y} (f : Q ⟶ P) (l : List (NB (neck.{u} Q.A.S) q))
    (hl : Chn (nα Q.A.S) (nω Q.A.S) l) (hz : Q.z = rz l _ _ hl) (l' : List (NB (neck.{u} P.A.S) q))
    (hl' : Chn (nα P.A.S) (nω P.A.S) l') (hz' : P.z = rz l' _ _ hl') (hn : ∀ b ∈ l', b.Normal) :
    (l.map (NB.push f.1.1)).flatMap nB = l' := by
  rw [← nfF_rH f.1.1 f.1.2.1 f.1.2.2.1 l hl, ← nfF_rz l' _ _ hl' hn]
  congr 1
  rw [← hz', ← hz]
  exact f.2

/-- A necklace map whose pushed bead word has the right normal form is a morphism. -/
lemma z_of_flags {Q P : FN K q x y} (f : Q.A ⟶ P.A) (l : List (NB (neck.{u} Q.A.S) q))
    (hl : Chn (nα Q.A.S) (nω Q.A.S) l) (hz : Q.z = rz l _ _ hl) (l' : List (NB (neck.{u} P.A.S) q))
    (hl' : Chn (nα P.A.S) (nω P.A.S) l') (hz' : P.z = rz l' _ _ hl') (hn : ∀ b ∈ l', b.Normal)
    (hf : (l.map (NB.push f.1)).flatMap nB = l') : (necRH f).app _ Q.z = P.z := by
  rw [hz, hz']
  refine nfF_inj ?_
  rw [nfF_rz l' _ _ hl' hn, ← hf]
  exact nfF_rH f.1 f.2.1 f.2.2.1 l hl

/-- **Couniversality of flankification.** -/
theorem flank_couniv (A : NecO K x y) (v : List (NB (neck.{u} A.S) q)) (hvn : ∀ b ∈ v, b.Normal)
    (hv : Chn (nα A.S) (nω A.S) v) (P : FN K q x y) (h : fnOver A v hv ⟶ P) :
    ∃! h' : fnOver A v hv ⟶ flank P, h' ≫ flankι P = h := by
  have hvf : Flanked v := flanked_of_normal hvn
  have hun := (fnNF P).2.1
  have huc := (fnNF P).2.2
  have hu : ((nw.{u} v).map (NB.push h.1.1)).flatMap nB = (fnNF P).1 :=
    flags_of_hom h (nw.{u} v) (chn_nw v) rfl (fnNF P).1 huc (rz_fnNF P).symm hun
  have hc : ChS (h.1.1.app _ (nα _)) (h.1.1.app _ (nω _)) (wS (fnNF P).1) :=
    chS_congr h.1.2.1.symm h.1.2.2.1.symm (chS_of_chn _ huc)
  obtain ⟨red, r1, r2, r3, r4⟩ := reduce v hvf h.1.1 (fnNF P).1 hu hc
  have r3' : red ≫ glue (wS (fnNF P).1) _ _ (chS_of_chn _ huc) = h.1.1 := by
    rw [glue_congr (wS (fnNF P).1) h.1.2.1.symm h.1.2.2.1.symm (chS_of_chn _ huc) hc]
    exact r3
  let n : (fnOver A v hv).A ⟶ (flank P).A := ⟨red, r1, r2, by
    change red ≫ glue (wS (fnNF P).1) _ _ (chS_of_chn _ huc) ≫ P.A.t = _
    rw [← Category.assoc, r3']
    exact h.1.2.2.2⟩
  have hnz : (necRH n).app _ (fnOver A v hv).z = (flank P).z :=
    z_of_flags n (nw.{u} v) (chn_nw v) rfl (nw.{u} (fnNF P).1) (chn_nw _) rfl
      (nw_normal _ (flanked_of_normal hun)) r4
  refine ⟨⟨n, hnz⟩, Subtype.ext (necHom_ext r3'), fun h'' hh'' => ?_⟩
  have g'' : h''.1.1 ≫ glue (wS (fnNF P).1) _ _ (chS_of_chn _ huc) = h.1.1 :=
    congrArg (fun f : fnOver A v hv ⟶ P => f.1.1) hh''
  have f'' := flags_of_hom h'' (nw.{u} v) (chn_nw v) rfl (nw.{u} (fnNF P).1) (chn_nw _) rfl
    (nw_normal _ (flanked_of_normal hun))
  refine Subtype.ext (necHom_ext ?_)
  exact red_unique v hvf (fnNF P).1 hun _ _ (chS_of_chn _ huc) h.1.1 h''.1.1 red h''.1.2.1 r1 g''
    r3' f'' r4

/-- **Terminal reduced objects.** -/
theorem red_terminal (A : NecO K x y) (v : List (NB (neck.{u} A.S) q)) (hvn : ∀ b ∈ v, b.Normal)
    (hv : Chn (nα A.S) (nω A.S) v) (w : List (NB K q)) (hwn : ∀ b ∈ w, b.Normal) (hw : Chn x y w)
    (hval : fnVal (fnOver A v hv) = rz w x y hw) :
    Nonempty (Unique (fnOver A v hv ⟶ flank (fnOf w hw))) := by
  have hvf : Flanked v := flanked_of_normal hvn
  set Q := fnOver A v hv with hQ
  have hu : ((nw.{u} v).map (NB.push Q.A.t)).flatMap nB = w := by
    rw [← nfF_rH Q.A.t Q.A.hx Q.A.hy (nw.{u} v) (chn_nw v), ← nfF_rz w x y hw hwn]
    exact congrArg (fun f => (nfF q).map (X := mkO K q x) (Y := mkO K q y) f) hval
  have hc : ChS (Q.A.t.app _ (nα _)) (Q.A.t.app _ (nω _)) (wS w) :=
    chS_congr Q.A.hx.symm Q.A.hy.symm (chS_of_chn _ hw)
  obtain ⟨red, r1, r2, r3, r4⟩ := reduce v hvf Q.A.t w hu hc
  have r3' : red ≫ glue (wS w) x y (chS_of_chn _ hw) = Q.A.t := by
    rw [glue_congr (wS w) Q.A.hx.symm Q.A.hy.symm (chS_of_chn _ hw) hc]
    exact r3
  let n : Q.A ⟶ (fnOf w hw).A := ⟨red, r1, r2, r3'⟩
  have hnz : (necRH n).app _ Q.z = (fnOf w hw).z :=
    z_of_flags n (nw.{u} v) (chn_nw v) rfl (nw.{u} w) (chn_nw _) rfl
      (nw_normal _ (flanked_of_normal hwn)) r4
  let ρ : Q ⟶ fnOf w hw := ⟨n, hnz⟩
  have hρ : ∀ g : Q ⟶ fnOf w hw, g = ρ := by
    intro g
    refine Subtype.ext (necHom_ext ?_)
    exact red_unique v hvf w hwn x y (chS_of_chn _ hw) Q.A.t g.1.1 red g.1.2.1 r1 g.1.2.2.2 r3'
      (flags_of_hom g (nw.{u} v) (chn_nw v) rfl (nw.{u} w) (chn_nw _) rfl
        (nw_normal _ (flanked_of_normal hwn))) r4
  obtain ⟨h', hh', hu'⟩ := flank_couniv A v hvn hv (fnOf w hw) ρ
  exact ⟨⟨⟨h'⟩, fun r => hu' r (hρ _)⟩⟩

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
