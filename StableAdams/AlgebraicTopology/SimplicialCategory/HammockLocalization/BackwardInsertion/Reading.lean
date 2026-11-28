module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.HammockConstruction
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.ForwardCrossing
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reading input diagrams from hammocks, and recovering the hammocks

For a functor `G : 𝒞 ⥤ 𝒲_q(- +^i - +^j -; X, Y)`
the ordinary marked data of every hammock (`RestrictedEndRoofComparison.DT.degF_injective`: the backward columns and
vertical maps are constant simplices of unique ordinary weak maps, `FixedWordRoofCompression.RC.exM`) form a functor
`readG G ρ : 𝒞 ⥤ In` into input diagrams, given level-`r` readings `ρ` of the positive columns
(`RD`: the columns themselves at level `q`, or ordinary maps at level `0` for marked hammocks).

* `mkF_eq_of_heq`: position data with the objects and (heterogeneously) the columns and vertical
  maps of a functor `G` give back `G`;
* `od_eq`: **the original word of the reading is the hammock functor**:
  `mkF (Od (readG G ρ)) = G`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u v' u'

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.HD
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input.In StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Pref StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Chain
  StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Cons StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_comp oT_tens_comp dg_comp dg_id)
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.RC (exM exM_P exM_eq Wq' oo oo_cf)

/-! ### Functors recovered from position data -/

section Gen

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]
  {𝒞 : Type u'} [Category.{v'} 𝒞] {s : SWord} {x y : C}

/-- **Position data with the objects, columns and vertical maps of `G` give back `G`.** -/
theorem mkF_eq_of_heq (Dd : Dat W 𝒞 s x y) (G : 𝒞 ⥤ Ham W s x y)
    (hob : ∀ c k, Dd.ob c k = (G.obj c).G.obj k)
    (hf : ∀ c p h, HEq (Dd.cf c p h) ((G.obj c).G.map (fwdGen s p h)))
    (hb : ∀ c p h, HEq (Dd.cb c p h) ((G.obj c).G.map (bwdGen s p h)))
    (hv : ∀ {c c' : 𝒞} (φ : c ⟶ c') k, HEq (Dd.v φ k) ((G.map φ : HamHom _ _).v k)) :
    mkF Dd = G := by
  let α := datHom Dd (dataOf G) hob (fun c p h => CD1.conj_of_heq _ _ (hf c p h))
    (fun c p h => CD1.conj_of_heq _ _ (hb c p h)) (fun φ k => CD1.conj_of_heq _ _ (hv φ k))
  have := DegreewiseStandardLocalization.BwdIns.functor_eq_of_eqToHom_nat α hob (fun _ _ => rfl)
  rw [this, mkF_dataOf]

lemma heq_v {A B : Ham W s x y} (f : HamHom A B) {k k' : Vtx s} (h : k = k') :
    HEq (f.v k) (f.v k') := by subst h; rfl

end Gen

/-! ### Vertices -/

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M) {q i j : ℕ} {X Y : McfS M}

/-- The big hammocks `𝒲_q(- +^i - +^j -; X, Y)`. -/
abbrev BB (q i j : ℕ) (X Y : McfS M) := DegreewiseStandardLocalization.BwdIns.Z q (mpm2 i j) X Y

/-- The vertex `min n (i + j + 3)`. -/
def vx (i j n : ℕ) : Vtx (mpm2 i j) := ⟨min n (i + j + 3), by change _ < i + j + 3 + 1; omega⟩

lemma vx_eq {n : ℕ} (k : Vtx (mpm2 i j)) (h : n = (k : Fin _).val) : vx i j n = k :=
  Fin.ext (by
    have : (k : Fin ((mpm2 i j).n + 1)).val < i + j + 3 + 1 := (k : Fin _).isLt
    change min n (i + j + 3) = _
    omega)

/-- The bifibrant object at a vertex. -/
abbrev vo (A : BB q i j X Y) (n : ℕ) : M := oo (A.G.obj (vx i j n))

lemma vo_cf (A : BB q i j X Y) (n : ℕ) : cfProperty M (vo A n) := oo_cf _

lemma ve (A : BB q i j X Y) {n : ℕ} (k : Vtx (mpm2 i j)) (h : n = (k : Fin _).val) :
    A.G.obj (vx i j n) = A.G.obj k := congrArg A.G.obj (vx_eq k h)

lemma mpm2_s_P (p : ℕ) (h1 : 0 < p) (h2 : p ≤ i) (hp : p < (mpm2 i j).n) :
    (mpm2 i j).s ⟨p, hp⟩ = true := by
  simp [mpm2]; omega

lemma mpm2_s_S (p : ℕ) (h1 : i + 1 < p) (h2 : p < i + j + 2) (hp : p < (mpm2 i j).n) :
    (mpm2 i j).s ⟨p, hp⟩ = true := by
  simp [mpm2]; omega

lemma mpm2_s_0 : (mpm2 i j).s ⟨0, by change 0 < i + j + 3; omega⟩ = false := by simp [mpm2]

lemma mpm2_s_m : (mpm2 i j).s ⟨i + 1, by change _ < i + j + 3; omega⟩ = false := by simp [mpm2]

lemma mpm2_s_l : (mpm2 i j).s ⟨i + j + 2, by change _ < i + j + 3; omega⟩ = false := by
  simp [mpm2]

/-! ### Transported columns -/

/-- The forward column at position `p`, as a level-`q` arrow between the vertex objects. -/
def fc (A : BB q i j X Y) (p : ℕ) (hp : p < (mpm2 i j).n) (hs : (mpm2 i j).s ⟨p, hp⟩ = true) :
    QA q (vo A p) (vo A (p + 1)) :=
  (eqToHom (congrArg A.G.obj (vx_eq (⟨p, by omega⟩ : Fin _) rfl)) ≫
    A.G.map (fwdGen (mpm2 i j) ⟨p, hp⟩ hs) ≫
    eqToHom (congrArg A.G.obj (vx_eq (⟨p + 1, by omega⟩ : Fin _) rfl)).symm :
    A.G.obj (vx i j p) ⟶ A.G.obj (vx i j (p + 1)))

lemma fc_heq (A : BB q i j X Y) (p : ℕ) (hp : p < (mpm2 i j).n) hs :
    HEq (lq q (hU := vo_cf A p) (hV := vo_cf A (p + 1)) (fc A p hp hs))
      (A.G.map (fwdGen (mpm2 i j) ⟨p, hp⟩ hs)) :=
  heq_conj _ _ _

lemma fc_W (A : BB q i j X Y) (p : ℕ) (hp : p < (mpm2 i j).n) hs
    (h : Wq' q (A.G.map (fwdGen (mpm2 i j) ⟨p, hp⟩ hs))) :
    Wq' q (lq q (hU := vo_cf A p) (hV := vo_cf A (p + 1)) (fc A p hp hs)) :=
  W_conj _ h _ _

/-- The ordinary map of a backward column, transported. -/
def bo (A : BB q i j X Y) (p : Fin (mpm2 i j).n) (hs : (mpm2 i j).s p = false)
    {Z Z' : Deg (McfS M) q} (e₁ : Z = A.G.obj p.succ) (e₂ : A.G.obj p.castSucc = Z') :
    unDeg Z ⟶ unDeg Z' :=
  exM (W_conj _ (A.bwd (bwdGen (mpm2 i j) p hs) hs) e₁ e₂)

lemma bo_W (A : BB q i j X Y) (p : Fin (mpm2 i j).n) hs {Z Z' : Deg (McfS M) q}
    (e₁ : Z = A.G.obj p.succ) (e₂ : A.G.obj p.castSucc = Z') : weakEquivalences M (bo A p hs e₁ e₂).hom :=
  exM_P (W_conj _ (A.bwd (bwdGen (mpm2 i j) p hs) hs) e₁ e₂)

lemma bo_heq (A : BB q i j X Y) (p : Fin (mpm2 i j).n) hs {Z Z' : Deg (McfS M) q}
    (e₁ : Z = A.G.obj p.succ) (e₂ : A.G.obj p.castSucc = Z') :
    HEq ((degF (C := McfS M) q).map (bo A p hs e₁ e₂)) (A.G.map (bwdGen (mpm2 i j) p hs)) := by
  have := exM_eq (W_conj _ (A.bwd (bwdGen (mpm2 i j) p hs) hs) e₁ e₂)
  rw [bo, this]; exact heq_conj _ _ _

/-- The ordinary vertical map at a vertex. -/
def vo_map {A A' : BB q i j X Y} (f : A ⟶ A') (n : ℕ) : unDeg (A.G.obj (vx i j n)) ⟶
    unDeg (A'.G.obj (vx i j n)) :=
  exM ((f : HamHom A A').mem (vx i j n))

lemma vo_map_W {A A' : BB q i j X Y} (f : A ⟶ A') (n : ℕ) :
    weakEquivalences M (vo_map f n).hom := exM_P ((f : HamHom A A').mem (vx i j n))

lemma vo_map_eq {A A' : BB q i j X Y} (f : A ⟶ A') (n : ℕ) :
    (degF (C := McfS M) q).map (vo_map f n) = (f : HamHom A A').v (vx i j n) :=
  exM_eq ((f : HamHom A A').mem (vx i j n))

lemma vo_map_id (A : BB q i j X Y) (n : ℕ) : (vo_map (𝟙 A) n) = 𝟙 _ :=
  RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q ((vo_map_eq (𝟙 A) n).trans
    ((degF (C := McfS M) q).map_id _).symm)

lemma vo_map_comp {A A' A'' : BB q i j X Y} (f : A ⟶ A') (g : A' ⟶ A'') (n : ℕ) :
    vo_map (f ≫ g) n = vo_map f n ≫ vo_map g n :=
  RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q (by
    rw [(degF (C := McfS M) q).map_comp, vo_map_eq, vo_map_eq, vo_map_eq]; rfl)

/-! ### Readings -/

variable {𝒞 : Type u'} [Category.{v'} 𝒞] (G : 𝒞 ⥤ BB q i j X Y)

/-- **Readings of the positive columns** at levels `r₁`, `r₂`, recovering the columns after the
pushes `π₁`, `π₂` (injective). -/
structure RD (r₁ r₂ : ℕ) where
  π₁ : Push (M := M) r₁ q
  π₂ : Push (M := M) r₂ q
  inj₁ : ∀ {U V : M} (s t : QA r₁ U V), π₁.map s = π₁.map t → s = t
  inj₂ : ∀ {U V : M} (s t : QA r₂ U V), π₂.map s = π₂.map t → s = t
  fP : ∀ c l (h : l < i), QA r₁ (vo (G.obj c) (l + 1)) (vo (G.obj c) (l + 1 + 1))
  fS : ∀ c l (h : l < j), QA r₂ (vo (G.obj c) (i + 2 + l)) (vo (G.obj c) (i + 2 + (l + 1)))
  hP : ∀ c l (h : l < i), π₁.map (fP c l h) =
    fc (G.obj c) (l + 1) (by change _ < i + j + 3; omega) (mpm2_s_P _ (by omega) (by omega) _)
  hS : ∀ c l (h : l < j), π₂.map (fS c l h) =
    fc (G.obj c) (i + 2 + l) (by change _ < i + j + 3; omega)
      (mpm2_s_S _ (by omega) (by omega) _)

variable {G} {r₁ r₂ : ℕ} (ρ : RD G r₁ r₂)

lemma e_a (A : BB q i j X Y) :
    A.G.obj (⟨0, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n).castSucc = toDeg q X :=
  (congrArg A.G.obj (Fin.ext rfl)).trans A.src

lemma e_b (A : BB q i j X Y) :
    toDeg q Y = A.G.obj (⟨i + j + 2, by change _ < i + j + 3; omega⟩ : Fin (mpm2 i j).n).succ :=
  A.tgt.symm.trans (congrArg A.G.obj (Fin.ext rfl))

/-- The reading of one hammock. -/
def readObj (c : 𝒞) : In M r₁ r₂ i j (ob X) (ob Y) where
  A l := vo (G.obj c) (l + 1)
  B l := vo (G.obj c) (i + 2 + l)
  hA l _ := vo_cf _ _
  hB l _ := vo_cf _ _
  a := (bo (G.obj c) _ mpm2_s_0 (Z := (G.obj c).G.obj (vx i j (0 + 1))) (ve _ _ rfl)
    (e_a _)).hom
  w := (bo (G.obj c) _ mpm2_s_m (Z := (G.obj c).G.obj (vx i j (i + 2 + 0)))
    (Z' := (G.obj c).G.obj (vx i j (i + 1))) (ve _ _ (by simp)) (ve _ _ rfl).symm).hom
  b := (bo (G.obj c) _ mpm2_s_l (Z' := (G.obj c).G.obj (vx i j (i + 2 + j))) (e_b _)
    (ve _ _ (by simp; omega)).symm).hom
  ha := bo_W _ _ _ _ _
  hw := bo_W _ _ _ _ _
  hb := bo_W _ _ _ _ _
  f := ρ.fP c
  g := ρ.fS c

/-- Squares in `𝓜_cf` from their constant simplices. -/
lemma sq_of_degF {a b c d : McfS M} {f : a ⟶ b} {g : b ⟶ d} {f' : a ⟶ c} {g' : c ⟶ d}
    (h : (degF (C := McfS M) q).map f ≫ (degF (C := McfS M) q).map g =
      (degF (C := McfS M) q).map f' ≫ (degF (C := McfS M) q).map g') :
    f.hom ≫ g.hom = f'.hom ≫ g'.hom := by
  have : f ≫ g = f' ≫ g' := RestrictedEndRoofComparison.DT.degF_injective (C := McfS M) q (by
    rw [(degF (C := McfS M) q).map_comp, (degF (C := McfS M) q).map_comp]; exact h)
  exact congrArg InducedCategory.Hom.hom this

lemma push_eq_of {r : ℕ} (π : Push (M := M) r q)
    (inj : ∀ {U V : M} (s t : QA r U V), π.map s = π.map t → s = t)
    {U U' V V' : M} {s : QA r U U'} {s' : QA r V V'} {a : U ⟶ V} {b : U' ⟶ V'}
    {t : QA q U U'} {t' : QA q V V'} (h₁ : π.map s = t) (h₂ : π.map s' = t')
    (h : t ≫ dg q b = dg q a ≫ t') : s ≫ dg r b = dg r a ≫ s' :=
  inj _ _ (by rw [π.map_comp, π.map_comp, π.map_dg, π.map_dg, h₁, h₂]; exact h)

lemma src_heq {A A' : BB q i j X Y} (f : A ⟶ A') (k : Vtx (mpm2 i j)) (hk : k = toV 0) :
    HEq ((f : HamHom A A').v k) ((degF (C := McfS M) q).map (𝟙 X)) := by
  subst hk
  rw [(f : HamHom A A').src]
  exact (heq_eqToHom_id _ A.src).trans (heq_of_eq ((degF (C := McfS M) q).map_id X).symm)

lemma tgt_heq {A A' : BB q i j X Y} (f : A ⟶ A') (k : Vtx (mpm2 i j))
    (hk : k = toV (Fin.last _)) :
    HEq ((f : HamHom A A').v k) ((degF (C := McfS M) q).map (𝟙 Y)) := by
  subst hk
  rw [(f : HamHom A A').tgt]
  exact (heq_eqToHom_id _ A.tgt).trans (heq_of_eq ((degF (C := McfS M) q).map_id Y).symm)

lemma vmap_heq {A A' : BB q i j X Y} (f : A ⟶ A') (n : ℕ) (k : Vtx (mpm2 i j))
    (h : n = (k : Fin _).val) :
    HEq ((f : HamHom A A').v k) ((degF (C := McfS M) q).map (vo_map f n)) := by
  rw [vo_map_eq]; exact heq_v _ (vx_eq k h).symm

lemma readMap_sa {c c' : 𝒞} (φ : c ⟶ c') :
    (readObj ρ c).a = (vo_map (G.map φ) (0 + 1)).hom ≫ (readObj ρ c').a := by
  have e := sq_of_degF (q := q) (f := bo (G.obj c) _ mpm2_s_0
      (Z := (G.obj c).G.obj (vx i j (0 + 1))) (ve _ _ rfl) (e_a _))
    (g := 𝟙 X) (f' := vo_map (G.map φ) (0 + 1))
    (g' := bo (G.obj c') _ mpm2_s_0 (Z := (G.obj c').G.obj (vx i j (0 + 1))) (ve _ _ rfl)
      (e_a _))
    (sq_heq ((G.map φ : HamHom _ _).nat (bwdGen (mpm2 i j) _ mpm2_s_0))
      (ve _ _ rfl).symm (e_a _) (ve _ _ rfl).symm (e_a _) (bo_heq _ _ _ _ _).symm
      (src_heq _ _ (Fin.ext (by simp [toV])))
      (vmap_heq _ _ _ rfl) (bo_heq _ _ _ _ _).symm)
  exact (Category.comp_id _).symm.trans e

lemma readMap_sw {c c' : 𝒞} (φ : c ⟶ c') :
    (readObj ρ c).w ≫ (vo_map (G.map φ) (i + 1)).hom =
      (vo_map (G.map φ) (i + 2 + 0)).hom ≫ (readObj ρ c').w :=
  sq_of_degF (q := q)
    (sq_heq ((G.map φ : HamHom _ _).nat (bwdGen (mpm2 i j) _ mpm2_s_m))
      (ve _ _ (by simp)).symm (ve _ _ rfl).symm (ve _ _ (by simp)).symm (ve _ _ rfl).symm
      (bo_heq _ _ _ _ _).symm (vmap_heq _ _ _ rfl) (vmap_heq _ _ _ (by simp))
      (bo_heq _ _ _ _ _).symm)

lemma readMap_sb {c c' : 𝒞} (φ : c ⟶ c') :
    (readObj ρ c).b ≫ (vo_map (G.map φ) (i + 2 + j)).hom = (readObj ρ c').b := by
  have e := sq_of_degF (q := q)
    (f := bo (G.obj c) _ mpm2_s_l (Z' := (G.obj c).G.obj (vx i j (i + 2 + j))) (e_b _)
      (ve _ _ (by simp; omega)).symm)
    (g := vo_map (G.map φ) (i + 2 + j)) (f' := 𝟙 Y)
    (g' := bo (G.obj c') _ mpm2_s_l (Z' := (G.obj c').G.obj (vx i j (i + 2 + j))) (e_b _)
      (ve _ _ (by simp; omega)).symm)
    (sq_heq ((G.map φ : HamHom _ _).nat (bwdGen (mpm2 i j) _ mpm2_s_l))
      (e_b _).symm (ve _ _ (by simp; omega)).symm (e_b _).symm (ve _ _ (by simp; omega)).symm
      (bo_heq _ _ _ _ _).symm (vmap_heq _ _ _ (by simp; omega))
      (tgt_heq _ _ (Fin.ext (by simp [toV]))) (bo_heq _ _ _ _ _).symm)
  exact e.trans (Category.id_comp _)

lemma readMap_sf {c c' : 𝒞} (φ : c ⟶ c') (l : ℕ) (h : l < i) :
    ρ.fP c l h ≫ dg r₁ (vo_map (G.map φ) (l + 1 + 1)).hom =
      dg r₁ (vo_map (G.map φ) (l + 1)).hom ≫ ρ.fP c' l h :=
  push_eq_of ρ.π₁ ρ.inj₁ (ρ.hP c l h) (ρ.hP c' l h) (by
    have e := sq_heq (C := Deg (McfS M) q) ((G.map φ : HamHom _ _).nat (fwdGen (mpm2 i j) _
        (mpm2_s_P (l + 1) (by omega) (by omega) (by change _ < i + j + 3; omega))))
      (ve (G.obj c) _ rfl).symm (ve (G.obj c) _ rfl).symm (ve (G.obj c') _ rfl).symm
      (ve (G.obj c') _ rfl).symm
      (fc_heq _ _ _ _).symm (vmap_heq _ (l + 1 + 1) _ rfl) (vmap_heq _ (l + 1) _ rfl)
      (fc_heq _ _ _ _).symm
    exact e)

lemma readMap_sg {c c' : 𝒞} (φ : c ⟶ c') (l : ℕ) (h : l < j) :
    ρ.fS c l h ≫ dg r₂ (vo_map (G.map φ) (i + 2 + (l + 1))).hom =
      dg r₂ (vo_map (G.map φ) (i + 2 + l)).hom ≫ ρ.fS c' l h :=
  push_eq_of ρ.π₂ ρ.inj₂ (ρ.hS c l h) (ρ.hS c' l h) (by
    have e := sq_heq (C := Deg (McfS M) q) ((G.map φ : HamHom _ _).nat (fwdGen (mpm2 i j) _
        (mpm2_s_S (i + 2 + l) (by omega) (by omega) (by change _ < i + j + 3; omega))))
      (ve (G.obj c) _ rfl).symm (ve (G.obj c) _ rfl).symm (ve (G.obj c') _ rfl).symm
      (ve (G.obj c') _ rfl).symm
      (fc_heq _ _ _ _).symm (vmap_heq _ (i + 2 + (l + 1)) _ rfl) (vmap_heq _ (i + 2 + l) _ rfl)
      (fc_heq _ _ _ _).symm
    exact e)

/-- The reading of one map of hammocks. -/
def readMap {c c' : 𝒞} (φ : c ⟶ c') : readObj ρ c ⟶ readObj ρ c' where
  αA l _ := (vo_map (G.map φ) (l + 1)).hom
  αB l _ := (vo_map (G.map φ) (i + 2 + l)).hom
  wA l _ := vo_map_W _ _
  wB l _ := vo_map_W _ _
  sa := readMap_sa ρ φ
  sw := readMap_sw ρ φ
  sb := readMap_sb ρ φ
  sf l h := readMap_sf ρ φ l h
  sg l h := readMap_sg ρ φ l h

/-- **The reading functor.** -/
def readG : 𝒞 ⥤ In M r₁ r₂ i j (ob X) (ob Y) where
  obj := readObj ρ
  map := readMap ρ
  map_id c := In.hom_ext (fun l h => by
      change (vo_map (G.map (𝟙 c)) (l + 1)).hom = 𝟙 _
      rw [G.map_id, vo_map_id]; rfl)
    (fun l h => by
      change (vo_map (G.map (𝟙 c)) (i + 2 + l)).hom = 𝟙 _
      rw [G.map_id, vo_map_id]; rfl)
  map_comp φ ψ := In.hom_ext (fun l h => by
      change (vo_map (G.map (φ ≫ ψ)) (l + 1)).hom = _
      rw [G.map_comp, vo_map_comp]; rfl)
    (fun l h => by
      change (vo_map (G.map (φ ≫ ψ)) (i + 2 + l)).hom = _
      rw [G.map_comp, vo_map_comp]; rfl)

/-! ### The original word of the reading -/

lemma od_ob (c : 𝒞) (k : Fin ((mpm2 i j).n + 1)) :
    (Od (readG ρ) ρ.π₁ ρ.π₂).toDat.ob c k = (G.obj c).G.obj k := by
  show ob2 i j (toDeg q X) (toDeg q Y) _ _ k.val = _
  have hk : k.val < i + j + 4 := k.isLt
  by_cases h0 : k.val = 0
  · rw [h0, ob2_x]
    exact (G.obj c).src.symm.trans (congrArg (G.obj c).G.obj (Fin.ext (by simp [toV, h0])))
  by_cases h1 : k.val ≤ i + 1
  · rw [ob2_P _ _ _ _ h0 h1]; exact ve _ _ (by omega)
  by_cases h2 : k.val ≤ i + j + 2
  · rw [ob2_S _ _ _ _ (by omega) h2]; exact ve _ _ (by omega)
  · rw [ob2_y _ _ _ _ (by omega)]
    exact (G.obj c).tgt.symm.trans (congrArg (G.obj c).G.obj (Fin.ext (by simp [toV]; omega)))

lemma lq_heq {U V : M} {hU : cfProperty M U} {hV : cfProperty M V} {s t : QA q U V}
    (e : s = t) {Z Z' : Deg (McfS M) q} {f : Z ⟶ Z'}
    (h : HEq (lq q (hU := hU) (hV := hV) t) f) : HEq (lq q (hU := hU) (hV := hV) s) f := by
  subst e; exact h

/-- **The original word of the reading is the hammock functor.** -/
theorem od_eq : mkF (Od (readG ρ) ρ.π₁ ρ.π₂).toDat = G := by
  refine mkF_eq_of_heq _ G (od_ob ρ) (fun c p h => ?_) (fun c p h => ?_) (fun {c c'} φ k => ?_)
  · obtain ⟨h0, h1, h2⟩ := mpm2_fwd i j h
    have hp := mpm2_lt i j p
    change HEq ((Od (readG ρ) ρ.π₁ ρ.π₂).fw c p.val (mpm2_fwd i j h) p.isLt) _
    by_cases hP : p.val ≤ i
    · refine ((Od (readG ρ) ρ.π₁ ρ.π₂).fw_P c p.val _ _ hP).trans ?_
      refine lq_heq (ρ.hP c (p.val - 1) (by omega)) ?_
      refine (fc_heq _ _ _ _).trans ?_
      exact FreeFactorHammockSplitting.Ins.hfwd _ (Fin.ext (by simp; omega)) _ _
    · refine ((Od (readG ρ) ρ.π₁ ρ.π₂).fw_S c p.val _ _ hP).trans ?_
      refine lq_heq (ρ.hS c (p.val - (i + 2)) (by omega)) ?_
      refine (fc_heq _ _ _ _).trans ?_
      exact FreeFactorHammockSplitting.Ins.hfwd _ (Fin.ext (by simp; omega)) _ _
  · have hp := mpm2_lt i j p
    change HEq ((Od (readG ρ) ρ.π₁ ρ.π₂).bw c p.val (mpm2_bwd i j h)) _
    rcases mpm2_bwd i j h with h0 | h1 | h2
    · refine ((Od (readG ρ) ρ.π₁ ρ.π₂).bw_a c p.val _ h0).trans ?_
      exact (bo_heq _ _ _ _ _).trans (FreeFactorHammockSplitting.Ins.hbwd _ (Fin.ext (by simp; omega)) _ _)
    · refine ((Od (readG ρ) ρ.π₁ ρ.π₂).bw_w c p.val _ h1).trans ?_
      exact (bo_heq _ _ _ _ _).trans (FreeFactorHammockSplitting.Ins.hbwd _ (Fin.ext (by simp; omega)) _ _)
    · refine ((Od (readG ρ) ρ.π₁ ρ.π₂).bw_b c p.val _ h2).trans ?_
      exact (bo_heq _ _ _ _ _).trans (FreeFactorHammockSplitting.Ins.hbwd _ (Fin.ext (by simp; omega)) _ _)
  · change HEq (((Od (readG ρ) ρ.π₁ ρ.π₂).vfOf φ).vv k.val) _
    have hk : k.val < i + j + 4 := k.isLt
    by_cases h0 : k.val = 0
    · refine (CD2.VF.vv_x _ _ h0).trans ?_
      have hk0 : k = toV 0 := Fin.ext (by simp [toV, h0])
      subst hk0
      rw [(G.map φ : HamHom _ _).src]
      exact (heq_eqToHom_id _ (G.obj c).src).symm
    by_cases h1 : k.val ≤ i + 1
    · refine (CD2.VF.vv_P _ _ h0 h1).trans ?_
      exact (vmap_heq _ _ k (by omega)).symm
    by_cases h2 : k.val ≤ i + j + 2
    · refine (CD2.VF.vv_S _ _ (by omega) h2).trans ?_
      exact (vmap_heq _ _ k (by omega)).symm
    · refine (CD2.VF.vv_y _ _ (by omega)).trans ?_
      have hk0 : k = toV (Fin.last _) := Fin.ext (by simp [toV]; omega)
      subst hk0
      rw [(G.map φ : HamHom _ _).tgt]
      exact (heq_eqToHom_id _ (G.obj c).tgt).symm

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Read
