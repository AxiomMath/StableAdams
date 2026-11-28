module

public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Right
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.IntervalMaps
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.WalkingIsoZigzag
public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplexKan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.ForwardMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The inverse map `Hom(Sⁿ₊, H⁺(u, v)) → Map^R_{Q_d}(u, v)_n`: the interval system

A map `h : Sⁿ₊ → H⁺(u, v)` has a `V`-coordinate `fh : Sⁿ₊ → C(A, P)` and a path coordinate, a cone
family `gh` over `I × Sⁿ₊`, with `gh(0, -) = u` and `gh(1, -) = v ∘ fh`. Its interval system `Ψm` on
`Δ[n + 1] ⋆ K` has the canonical objects and:
* identities inside the initial block (and at `n + 1`);
* on `[i, n + 1]`, `fh` at the normal form of the padded initial coordinates (`padv`);
* on `[i, t]`, `gh` at the coordinate `t_P`, the padded initial coordinates and the suffix coordinates;
* on `[n + 1, t]`, the families of `v`;
* on suffix intervals, those of `d`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone Pinched CoherentMapRes OrdJoin

variable {O : Type u} [EnrichedCategory SSet.{v} O]
variable {m : ℕ} {K : (Δ[m] : SSet.{max u v}).Subcomplex} {d : (K : SSet.{max u v}) ⟶ hcNerve.{v, u} O} {A P : O}
  {uA : (G K d A) _⦋0⦌} {vP : (G K d P) _⦋0⦌} {n : ℕ}

/-! ### The coordinates of a map into `H⁺` -/

section Data

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

/-- The `V`-coordinate. -/
noncomputable def fh : SpU.{v} n ⟶ EnrichedCategory.Hom (V := SSet.{v}) A P := hh ≫ πV

/-- The path coordinate as `I × Sⁿ₊ → G_d(A)`. -/
noncomputable def Gh : (Δ[1] : SSet.{v}) ⊗ SpU.{v} n ⟶ G K d A := PW.uncurryM (hh ≫ πL)

/-- The path coordinate as a cone family. -/
noncomputable abbrev gh : Fam K d A ((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) := toFam (Gh hh)

lemma curry_Gh : PW.curryM (Gh hh) = hh ≫ πL := PW.curry_uncurry _

lemma Gh_one : lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)) (𝟙 _) ≫ Gh hh = fh hh ≫ bMap K d A P vP := by
  rw [← MapPathT.curry_eval, curry_Gh, Category.assoc, πL_e₁, fh, Category.assoc]

lemma Gh_zero : lift (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)) (𝟙 _) ≫ Gh hh =
    ProductCone.toPt _ ≫ ptW uA := by
  rw [← MapPathT.curry_eval, curry_Gh, Category.assoc, πL_e₀, ← Category.assoc]
  congr 1
  exact ProductCone.toPt_ext _ _

lemma gh_one (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B) {U : SimplexCategoryᵒᵖ}
    (s : (SpU.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gh hh t B hB).app U (((CubeNerve.cst 1 U, s), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eComp SSet.{v} A P (ob K d t hB.vert)).app U ((fh hh).app U s,
        (vP.1 t B hB).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U)) := by
  have := congrArg (fun φ => (toFam φ t B hB).app U ((s, c) : (SpU.{v} n ⊗ Cb.{v} B : SSet.{v}).obj U)) (Gh_one hh)
  simp only at this
  rw [toFam_comp_app, toFam_bMap] at this
  rw [← this]
  change _ = (gh hh t B hB).app U ((((SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 1)).app U s, s), c) :
    (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U)
  rw [const_vtx]

lemma gh_zero (t : Fin (m + 1)) (B : Finset (Fin (m + 1))) (hB : Adm K t B) {U : SimplexCategoryᵒᵖ}
    (s : (SpU.{v} n).obj U) (c : (Cb.{v} B).obj U) :
    (gh hh t B hB).app U (((CubeNerve.cst 0 U, s), c) : (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (uA.1 t B hB).app U ((pt0 U, c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} B : SSet.{v}).obj U) := by
  have := congrArg (fun φ => (toFam φ t B hB).app U ((s, c) : (SpU.{v} n ⊗ Cb.{v} B : SSet.{v}).obj U)) (Gh_zero hh)
  simp only at this
  rw [toFam_comp_app, toFam_ptW] at this
  rw [← this]
  change _ = (gh hh t B hB).app U ((((SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm 0)).app U s, s), c) :
    (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} B : SSet.{v}).obj U)
  rw [const_vtx]

end Data

/-! ### Coordinate maps -/

section CoordMaps

variable {U : SimplexCategoryᵒᵖ}

/-- The global extension by `0` of a cube point. -/
def ext0 {N : ℕ} {M : Finset (Fin (N + 1))} (c : (Cb.{v} M).obj U) (k : Fin (N + 1)) : (Δ[1] : SSet.{v}).obj U :=
  if hk : k ∈ M then cv c (crd k hk) else CubeNerve.cst 0 U

lemma ext0_mem {N : ℕ} {M : Finset (Fin (N + 1))} (c : (Cb.{v} M).obj U) {k : Fin (N + 1)} (hk : k ∈ M) :
    ext0 c k = cv c (crd k hk) := dite_eq_left hk

lemma ext0_notMem {N : ℕ} {M : Finset (Fin (N + 1))} (c : (Cb.{v} M).obj U) {k : Fin (N + 1)} (hk : k ∉ M) :
    ext0 c k = CubeNerve.cst 0 U := dite_eq_right hk

lemma ext0_map {N : ℕ} {M : Finset (Fin (N + 1))} {V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (c : (Cb.{v} M).obj U)
    (k : Fin (N + 1)) : (Δ[1] : SSet.{v}).map θ (ext0 c k) = ext0 ((Cb.{v} M).map θ c) k := by
  unfold ext0; split_ifs <;> rfl

/-- **Padded initial coordinates**: coordinate `j` (vertex `j + 1`) is the given value above `i`, `1` at
`i` and `0` below. -/
def padv {n m : ℕ} (i : Fin (n + 1 + 1)) (γ : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U) :
    (cube.{v} n).obj U := fun j =>
  if i < j.succ.castSucc then γ (pv m j.succ.castSucc) else if j.succ.castSucc = i then CubeNerve.cst 1 U
    else CubeNerve.cst 0 U

lemma padv_map {n m : ℕ} {V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (i : Fin (n + 1 + 1))
    (γ : Fin (n + 1 + 1 + m + 1) → (Δ[1] : SSet.{v}).obj U) :
    (cube.{v} n).map θ (padv i γ) = padv i (fun k => (Δ[1] : SSet.{v}).map θ (γ k)) := by
  funext j
  change (Δ[1] : SSet.{v}).map θ (padv i γ j) = _
  unfold padv; split_ifs <;> rfl

variable {n m : ℕ}

/-- The padded initial coordinates as a simplicial map. -/
def padvM (i : Fin (n + 1 + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) : Cb.{v} M ⟶ cube.{v} n where
  app U := ↾fun c => padv i (ext0 c)
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun c => by
    change padv i (ext0 ((Cb.{v} M).map θ c)) = (cube.{v} n).map θ (padv i (ext0 c))
    rw [padv_map]
    congr 1
    funext k
    exact (ext0_map θ c k).symm

/-- The coordinate `t_P` as a simplicial map. -/
def cPM (M : Finset (Fin (n + 1 + 1 + m + 1))) : Cb.{v} M ⟶ Δ[1] where
  app U := ↾fun c => ext0 c (pv m (Fin.last (n + 1)))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun c => (ext0_map θ c _).symm

lemma padvM_app (i : Fin (n + 1 + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (c : (Cb.{v} M).obj U) :
    (padvM i M).app U c = padv i (ext0 c) := rfl

lemma cPM_app (M : Finset (Fin (n + 1 + 1 + m + 1))) (c : (Cb.{v} M).obj U) :
    (cPM M).app U c = ext0 c (pv m (Fin.last (n + 1))) := rfl

end CoordMaps

/-! ### Vertex classification -/

section Classify

universe w

variable {K' : (Δ[m] : SSet.{w}).Subcomplex}

/-- The suffix index of a vertex of `Δ[n + 1] ⋆ K`. -/
def sidx (a : Fin (n + 1 + 1 + m + 1)) (h : ¬ a.val < n + 2) : Fin (m + 1) := ⟨a.val - (n + 2), sv_bound h⟩

lemma sv_sidx (a : Fin (n + 1 + 1 + m + 1)) (h : ¬ a.val < n + 2) : sv (n + 1) (sidx a h) = a :=
  Fin.ext (by simp [sv, OrdJoin.suf, sidx]; omega)

lemma sidx_sv (j : Fin (m + 1)) (h : ¬ (sv (n + 1) j : Fin (n + 1 + 1 + m + 1)).val < n + 2) : sidx (sv (n + 1) j) h = j :=
  Fin.ext (by simp [sv, OrdJoin.suf, sidx])

lemma pv_pidx (a : Fin (n + 1 + 1 + m + 1)) (h : a.val < n + 2) : pv m (⟨a.val, h⟩ : Fin (n + 1 + 1)) = a := Fin.ext rfl

lemma vert_sidx {a : Fin (n + 1 + 1 + m + 1)} (h : ¬ a.val < n + 2)
    (ha : stdSimplex.face {a} ≤ join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K') : stdSimplex.face {sidx a h} ≤ K' :=
  vert_of_sv (by rwa [sv_sidx])

lemma adm_of_join {a b : Fin (n + 1 + 1 + m + 1)} {M : Finset (Fin (n + 1 + 1 + m + 1))} (ha : a.val < n + 2)
    (hb : ¬ b.val < n + 2) (h : IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K') a b M) :
    Adm K' (sidx b hb) (sfP M) := by
  rw [← pv_pidx a ha, ← sv_sidx b hb] at h
  exact Adm.ofJoin h

lemma iadm_of_join {a b : Fin (n + 1 + 1 + m + 1)} {M : Finset (Fin (n + 1 + 1 + m + 1))} (ha : ¬ a.val < n + 2)
    (hb : ¬ b.val < n + 2) (h : IAdm (join (⊤ : (Δ[n + 1] : SSet.{w}).Subcomplex) K') a b M) :
    IAdm K' (sidx a ha) (sidx b hb) (sfP M) := by
  rw [← sv_sidx a ha, ← sv_sidx b hb] at h
  exact IAdm.ofSufJ h

end Classify

lemma Xc_lt {a : Fin (n + 1 + 1 + m + 1)} (h : a.val < n + 1) : Xc K d A P n a = A := ite_eq_left h

lemma Xc_eqP {a : Fin (n + 1 + 1 + m + 1)} (h : a.val = n + 1) : Xc K d A P n a = P := by
  unfold Xc; rw [ite_eq_right (by omega), dite_eq_left (by omega)]

lemma Xc_suf {a : Fin (n + 1 + 1 + m + 1)} (h : ¬ a.val < n + 2) (hj : stdSimplex.face {sidx a h} ≤ K) :
    Xc K d A P n a = ob K d (sidx a h) hj := by
  unfold Xc; rw [ite_eq_right (by omega), dite_eq_right h]; exact dite_eq_left hj

lemma Xc_same {a b : Fin (n + 1 + 1 + m + 1)} (hab : a ≤ b) (hb : b.val < n + 2) (h : ¬ (b.val = n + 1 ∧ a.val < n + 1)) :
    Xc K d A P n a = Xc K d A P n b := by
  have hab' : a.val ≤ b.val := hab
  by_cases hb' : b.val = n + 1
  · rw [Xc_eqP hb', Xc_eqP (by omega)]
  · rw [Xc_lt (by omega), Xc_lt (by omega)]

/-! ### The interval maps -/

section Psi

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

/-- **The interval maps of `h : Sⁿ₊ → H⁺(u, v)`** on `Δ[n + 1] ⋆ K`. -/
noncomputable def Ψm (a b : Fin (n + 1 + 1 + m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) a b M) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (Xc K d A P n a) (Xc K d A P n b) :=
  if hb : b.val < n + 2 then
    if hab : b.val = n + 1 ∧ a.val < n + 1 then
      padvM ⟨a.val, by omega⟩ M ≫ nfU n ≫ fh hh ≫ eqToHom (homEq (Xc_lt hab.2).symm (Xc_eqP hab.1).symm)
    else toUnit _ ≫ eId SSet.{v} (Xc K d A P n a) ≫ eqToHom (homEq rfl (Xc_same h.le hb hab))
  else if ha : a.val < n + 2 then
    if ha' : a.val = n + 1 then
      lift (ProductCone.toPt _) rdS ≫ vP.1 (sidx b hb) (sfP M) (adm_of_join ha hb h) ≫
        eqToHom (homEq (Xc_eqP ha').symm (Xc_suf hb (vert_sidx hb h.vb)).symm)
    else
      lift (lift (cPM M) (padvM ⟨a.val, ha⟩ M ≫ nfU n)) rdS ≫ gh hh (sidx b hb) (sfP M) (adm_of_join ha hb h) ≫
        eqToHom (homEq (Xc_lt (by omega)).symm (Xc_suf hb (vert_sidx hb h.vb)).symm)
  else rdS ≫ Iv K d (sidx a ha) (sidx b hb) (sfP M) (iadm_of_join ha hb h) ≫
    eqToHom (homEq (Xc_suf ha (vert_sidx ha h.va)).symm (Xc_suf hb (vert_sidx hb h.vb)).symm)

end Psi

/-! ### The interval maps on canonical vertices -/

section PsiChar

variable (hh : SpU.{v} n ⟶ Hplus K d A P uA vP)

lemma pv_val_lt (i : Fin (n + 1 + 1)) : (pv m i : Fin (n + 1 + 1 + m + 1)).val < n + 2 := i.2

lemma pv_val_lt' {i : Fin (n + 1 + 1)} (hi : i ≠ Fin.last _) : (pv m i : Fin (n + 1 + 1 + m + 1)).val < n + 1 := by
  have := i.2; have : i.val ≠ n + 1 := fun e => hi (Fin.ext e); change i.val < n + 1; omega

lemma pv_last_val : (pv m (Fin.last (n + 1)) : Fin (n + 1 + 1 + m + 1)).val = n + 1 := rfl

lemma sv_val (j : Fin (m + 1)) : ¬ (sv (n + 1) j : Fin (n + 1 + 1 + m + 1)).val < n + 2 := by
  simp [sv, OrdJoin.suf]

lemma fam_tr {Y : SSet.{v}} {X : O} (g : Fam K d X Y) {t t' : Fin (m + 1)} (ht : t = t') {B : Finset (Fin (m + 1))}
    (h : Adm K t B) (h' : Adm K t' B) {U : SimplexCategoryᵒᵖ} (y : Y.obj U) (c : (Cb.{v} B).obj U) :
    (g t B h).app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U) =
      (eqToHom (homEq rfl (ob_congr ht.symm h'.vert h.vert))).app U ((g t' B h').app U ((y, c) : (Y ⊗ Cb.{v} B : SSet.{v}).obj U)) := by
  subst ht; rfl

lemma lift_app' {X Y Z : SSet.{v}} (f : X ⟶ Y) (g : X ⟶ Z) {U : SimplexCategoryᵒᵖ} (x : X.obj U) :
    (lift f g).app U x = ((f.app U x, g.app U x) : (Y ⊗ Z : SSet.{v}).obj U) := rfl

/-- Suffix intervals. -/
lemma Ψm_ss (s t : Fin (m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) (sv (n + 1) s) (sv (n + 1) t) M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq (Xc_sv s (IAdm.ofSufJ h).va).symm (Xc_sv t (IAdm.ofSufJ h).vb).symm)).app U
      ((Iv K d s t (sfP M) (IAdm.ofSufJ h)).app U (rdS.app U c)) := by
  unfold Ψm
  rw [dite_eq_right (sv_val t), dite_eq_right (sv_val s)]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [Iv_ends d (sidx_sv s (sv_val s)) (sidx_sv t (sv_val t)) _ _ (IAdm.ofSufJ h), eqToHom_app_trans]

/-- Intervals from `n + 1` to a suffix vertex. -/
lemma Ψm_Ps (t : Fin (m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) (pv m (Fin.last (n + 1))) (sv (n + 1) t) M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq Xc_P.symm (Xc_sv t (Adm.ofJoin h).vert).symm)).app U
      ((vP.1 t (sfP M) (Adm.ofJoin h)).app U ((pt0 U, rdS.app U c) : ((Δ[0] : SSet.{v}) ⊗ Cb.{v} (sfP M) : SSet.{v}).obj U)) := by
  unfold Ψm
  rw [dite_eq_right (sv_val t), dite_eq_left (pv_val_lt _), dite_eq_left pv_last_val]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [lift_app']
  rw [fam_tr vP.1 (sidx_sv t (sv_val t)) _ (Adm.ofJoin h), eqToHom_app_trans,
    ProductCone.stdSimplex_zero_ext ((ProductCone.toPt _).app U c) (pt0 U)]

/-- Intervals from the initial block to a suffix vertex. -/
lemma Ψm_is (i : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _) (t : Fin (m + 1)) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (pv m i) (sv (n + 1) t) M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq (Xc_pv hi).symm (Xc_sv t (Adm.ofJoin h).vert).symm)).app U
      ((gh hh t (sfP M) (Adm.ofJoin h)).app U (((ext0 c (pv m (Fin.last (n + 1))), nf lab (padv i (ext0 c))), rdS.app U c) :
        (((Δ[1] : SSet.{v}) ⊗ SpU.{v} n) ⊗ Cb.{v} (sfP M) : SSet.{v}).obj U)) := by
  unfold Ψm
  rw [dite_eq_right (sv_val t), dite_eq_left (pv_val_lt _),
    dite_eq_right (show ¬ (pv m i : Fin (n + 1 + 1 + m + 1)).val = n + 1 from fun e => hi (Fin.ext (e : i.val = n + 1)))]
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [lift_app', lift_app']
  exact eqToHom_app_bridge _ _ _ rfl _ _ _ (fam_tr (gh hh) (sidx_sv t (sv_val t)) _ (Adm.ofJoin h) _ _)
    (eqToHom_app_id _ _).symm

/-- Intervals from the initial block to `n + 1`. -/
lemma Ψm_iP (i : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (pv m i) (pv m (Fin.last (n + 1))) M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq (Xc_pv hi).symm Xc_P.symm)).app U
      ((fh hh).app U (nf lab (padv i (ext0 c)))) := by
  unfold Ψm
  rw [dite_eq_left (pv_val_lt _), dite_eq_left ⟨pv_last_val, pv_val_lt' hi⟩]
  rfl

/-- Intervals inside the initial block. -/
lemma Ψm_init (i i' : Fin (n + 1 + 1)) (hi : i ≠ Fin.last _) (hi' : i' ≠ Fin.last _) (M : Finset (Fin (n + 1 + 1 + m + 1)))
    (h : IAdm (LJ K n) (pv m i) (pv m i') M) {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq (Xc_pv hi).symm (Xc_pv hi').symm)).app U
      ((eId SSet.{v} A).app U PUnit.unit) := by
  unfold Ψm
  rw [dite_eq_left (pv_val_lt _), dite_eq_right (fun e => hi' (Fin.ext e.1))]
  exact eqToHom_app_bridge _ _ (homEq (Xc_pv hi).symm (Xc_pv hi).symm) rfl ((eId SSet.{v} A).app U PUnit.unit) _ _
    (eId_eqToHom_app (Xc_pv hi).symm (Xc_pv hi).symm U).symm (eqToHom_app_id _ _).symm

/-- The collapsed interval at `n + 1`. -/
lemma Ψm_PP (M : Finset (Fin (n + 1 + 1 + m + 1))) (h : IAdm (LJ K n) (pv m (Fin.last (n + 1))) (pv m (Fin.last (n + 1))) M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    (Ψm hh _ _ M h).app U c = (eqToHom (homEq Xc_P.symm Xc_P.symm)).app U ((eId SSet.{v} P).app U PUnit.unit) := by
  unfold Ψm
  rw [dite_eq_left (pv_val_lt _), dite_eq_right (fun e => absurd e.2 (by rw [pv_last_val]; omega))]
  have e := (Xc_P (K := K) (d := d) (A := A) (P := P) (n := n) (m := m)).symm
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  exact eqToHom_app_bridge _ _ (homEq e e) rfl ((eId SSet.{v} P).app U PUnit.unit) _ _
    (eId_eqToHom_app e e U).symm (eqToHom_app_id _ _).symm

end PsiChar

end SufComma

end StableAdams.SectionedFibrationClassification
