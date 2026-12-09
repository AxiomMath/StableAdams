module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ConstantPositiveRun
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefix
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant cotensor prefixes: ordinary versus parameterized completion

The opposite-direction (cotensor) dual of
`ConstantPositiveRunCompletion.RunOrd`. Fix the stipulated simplicial model data `D` and `q`.

* `canon R`: the **canonical strong cotensor prefix** of a run `R` (`StrongCotensorPrefixRefinement.Prefix.Run`): the
  downward iteration of the canonical cotensor completion of `SignedWordHammockDiagram.ParamSq`/`ReducedFreeAlgebraMonad.MixedConv`
  (`U_i = T`, `U_l = Q(P_l)`, `P_l = A_l ×_{A_{l+1}^K} U_{l+1}^K`, `u_l = (Q P_l → P_l → A_l)`,
  `g_l` adjoint to `Q P_l → P_l → U_{l+1}^K`); it is strong (`canon_strong`) and functorial in
  maps of runs (`canonMap`);
* `OCRun`: an ordinary positive prefix: ordinary weak maps `f_l : A_l → A_{l+1}` of bifibrant
  objects with a trivial fibration `t : T → A_i`; `O.run D q` is its run of constant
  `q`-simplices (`K = Δ[q]`), at `q = 0` the ordinary run (`K = Δ[0]`);
* `cmp O`: the comparison `c_l : U_l^0 → U_l^q` of canonical prefixes, built by downward
  induction from the identity on `T` (`c_l = Q(P_l^0 → P_l^q)`); it is identity on `T`
  (`Cmp.htop`), preserves the maps to `A_l` (`Cmp.hu`), carries the constant ordinary completed
  arrows `U_l ⊗ Δ[q] → U_l ⊗ Δ[0] → U_{l+1}^0` to the actual parameter arrows by strict commuting
  squares (`Cmp.hg`), is ordinary marked (`Cmp.weak`) and natural in ordinary marked inputs
  (`cmp_natural`);
* `Cmp.seam`: one seam of a comparison, as `q`-arrows: `res(g⁰_l) ≫ c_{l+1} = c_l ≫ g^q_l`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix Pf toPf toPf_fst toPf_snd toPf_fst_assoc Pf_fst_trivFib
  zeroPrefix consU)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

/-! ### The evaluation of `P(u)` and its extensionality -/

section Ev

variable {A₀ A₁ U : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁)

/-- The evaluation `P(u) ⊗ K → U`, adjoint to the projection `P(u) → U^K`. -/
def ev : tens D (Pf f u) K ⟶ U :=
  ((tensorCotensorAdj D K).homEquiv _ _).symm (pullback.snd _ _)

lemma adj_ev : adj D K (ev f u) = pullback.snd _ _ := Equiv.apply_symm_apply _ _

lemma ev_spec : ev f u ≫ u = tensMap D (pullback.fst (adj D K f) (cotMap D K u)) K ≫ f := by
  apply adj_injective
  rw [adj_comp, adj_ev, adj_tens, pullback.condition]

lemma adj_tens_ev {V : M} (x : V ⟶ Pf f u) :
    adj D K (tensMap D x K ≫ ev f u) = x ≫ pullback.snd _ _ := by
  rw [adj_tens, adj_ev]

@[reassoc (attr := simp)]
lemma tens_toPf_ev {V : M} (v : V ⟶ A₀) (h : tens D V K ⟶ U)
    (hh : h ≫ u = tensMap D v K ≫ f) : tensMap D (toPf f u v h hh) K ≫ ev f u = h := by
  apply adj_injective
  rw [adj_tens_ev, toPf_snd]

lemma Pf_ext {V : M} {x y : V ⟶ Pf f u}
    (h1 : x ≫ pullback.fst _ _ = y ≫ pullback.fst _ _)
    (h2 : tensMap D x K ≫ ev f u = tensMap D y K ≫ ev f u) : x = y := by
  apply pullback.hom_ext h1
  rw [← adj_tens_ev, ← adj_tens_ev, h2]

end Ev

/-! ### One canonical stage -/

section Stage

variable {A₀ A₁ U : M} (f : tens D A₀ K ⟶ A₁) (u : U ⟶ A₁)

/-- `U₀ = Q P(u)`. -/
abbrev cU : M := (SimplicialModelFunctionComplex.Q D.factCof).obj (Pf f u)

/-- `u₀ : Q P(u) → P(u) → A₀`. -/
def cu : cU f u ⟶ A₀ := SimplicialModelFunctionComplex.q D.factCof _ ≫ pullback.fst _ _

/-- `g₀ : Q P(u) ⊗ K → U`, adjoint to `Q P(u) → P(u) → U^K`. -/
def cg : tens D (cU f u) K ⟶ U := tensMap D (SimplicialModelFunctionComplex.q D.factCof _) K ≫ ev f u

lemma cg_spec : cg f u ≫ u = tensMap D (cu f u) K ≫ f := by
  rw [cg, Category.assoc, ev_spec, cu, StrongCotensorPrefixRefinement.Prefix.tensMap_comp', Category.assoc]

lemma cu_trivFib (hu : trivialFibrations M u) : trivialFibrations M (cu f u) :=
  (trivialFibrations M).comp_mem _ _ (SimplicialModelFunctionComplex.q_trivialFibration _ _) (Pf_fst_trivFib f u hu)

lemma cU_cf (hA₀ : cfProperty M A₀) (hu : trivialFibrations M u) : cfProperty M (cU f u) := by
  refine ⟨SimplicialModelFunctionComplex.isCofibrant_Q _ _, ?_⟩
  have : IsFibrant A₀ := hA₀.2
  have : Fibration (cu f u) := (mem_trivialFibrations_iff _).1 (cu_trivFib f u hu) |>.1
  exact isFibrant_of_fibration (cu f u)

lemma toPf_c : toPf f u (cu f u) (cg f u) (cg_spec f u) = SimplicialModelFunctionComplex.q D.factCof _ := by
  apply Pf_ext
  · rw [toPf_fst]; rfl
  · rw [tens_toPf_ev]; rfl

end Stage

/-! ### The canonical strong cotensor prefix -/

variable {i : ℕ}

/-- Extend a prefix of the tail by the canonical stage at level `0`. -/
def consC (R : Run D K (i + 1)) (P : Prefix R.tail) : Prefix R where
  U := consU (cU (R.f 0 (Nat.succ_pos i)) (P.u 0 (Nat.zero_le _))) P.U
  hU l h := match l, h with
    | 0, _ => cU_cf _ _ (R.hA 0 (Nat.zero_le _)) (P.hu 0 (Nat.zero_le _))
    | l + 1, h => P.hU l (Nat.le_of_succ_le_succ h)
  top := P.top
  u l h := match l, h with
    | 0, _ => cu _ _
    | l + 1, h => P.u l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => cu_trivFib _ _ (P.hu 0 (Nat.zero_le _))
    | l + 1, h => P.hu l (Nat.le_of_succ_le_succ h)
  htop := P.htop
  g l h := match l, h with
    | 0, _ => cg _ _
    | l + 1, h => P.g l (Nat.lt_of_succ_lt_succ h)
  hg l h := match l, h with
    | 0, _ => cg_spec _ _
    | l + 1, h => P.hg l (Nat.lt_of_succ_lt_succ h)

/-- **The canonical strong cotensor prefix** of a run (downward induction from `U_i = T`). -/
def canon {i : ℕ} (R : Run D K i) : Prefix R :=
  match i, R with
  | 0, R => zeroPrefix R
  | _ + 1, R => consC R (canon R.tail)

lemma consC_strong (R : Run D K (i + 1)) (P : Prefix R.tail) (hP : P.IsStrong) :
    (consC R P).IsStrong := fun l h =>
  match l, h with
  | 0, _ => by
    change trivialFibrations M (toPf _ _ (cu _ _) (cg _ _) (cg_spec _ _))
    rw [toPf_c]; exact SimplicialModelFunctionComplex.q_trivialFibration _ _
  | l + 1, h => hP l (Nat.lt_of_succ_lt_succ h)

/-- The canonical prefix is strong. -/
theorem canon_strong {i : ℕ} (R : Run D K i) : (canon R).IsStrong :=
  match i, R with
  | 0, _ => fun l h => absurd h (Nat.not_lt_zero l)
  | _ + 1, R => consC_strong R _ (canon_strong R.tail)

/-! ### Functoriality of the canonical prefix -/

section StageMap

variable {A₀ A₁ U A₀' A₁' U' : M} {f : tens D A₀ K ⟶ A₁} {u : U ⟶ A₁}
  {f' : tens D A₀' K ⟶ A₁'} {u' : U' ⟶ A₁'} (α₀ : A₀ ⟶ A₀') (α₁ : A₁ ⟶ A₁') (γ : U ⟶ U')
  (hf : f ≫ α₁ = tensMap D α₀ K ≫ f') (hγ : γ ≫ u' = u ≫ α₁)

include hf hγ in
lemma pfMap_w : (ev f u ≫ γ) ≫ u' = tensMap D (pullback.fst _ _ ≫ α₀) K ≫ f' := by
  rw [Category.assoc, hγ, ← Category.assoc, ev_spec, Category.assoc, hf,
    StrongCotensorPrefixRefinement.Prefix.tensMap_comp', Category.assoc]

/-- The induced map `P(u) → P(u')`. -/
def pfMap : Pf f u ⟶ Pf f' u' :=
  toPf f' u' (pullback.fst _ _ ≫ α₀) (ev f u ≫ γ) (pfMap_w α₀ α₁ γ hf hγ)

/-- The induced map `Q P(u) → Q P(u')`. -/
def cMap : cU f u ⟶ cU f' u' := (SimplicialModelFunctionComplex.Q D.factCof).map (pfMap α₀ α₁ γ hf hγ)

lemma cMap_cu : cMap α₀ α₁ γ hf hγ ≫ cu f' u' = cu f u ≫ α₀ := by
  rw [cMap, cu, reassoc_of% (SimplicialModelFunctionComplex.q_naturality D.factCof (pfMap α₀ α₁ γ hf hγ)), pfMap,
    toPf_fst, cu, Category.assoc]

lemma cg_cMap : cg f u ≫ γ = tensMap D (cMap α₀ α₁ γ hf hγ) K ≫ cg f' u' := by
  rw [cg, cg, ← Category.assoc (tensMap D _ K), ← StrongCotensorPrefixRefinement.Prefix.tensMap_comp', cMap,
    SimplicialModelFunctionComplex.q_naturality, StrongCotensorPrefixRefinement.Prefix.tensMap_comp', pfMap]
  simp only [Category.assoc, tens_toPf_ev]

end StageMap

variable {R R' : Run D K i}

/-- The comparison of the zero prefixes along a map of runs of length zero. -/
def zeroMap {R R' : Run D K 0} (φ : Run.Hom R R') :
    Prefix.Hom φ (zeroPrefix R) (zeroPrefix R') where
  c _ _ := φ.αT
  hu l h := by
    obtain rfl := Nat.le_zero.1 h
    simp only [zeroPrefix, eqToHom_refl, Category.comp_id]
    exact φ.ht.symm
  hg l h := absurd h (Nat.not_lt_zero l)
  htop := by
    change φ.αT = 𝟙 _ ≫ φ.αT ≫ 𝟙 _
    simp

/-- Extend a map of prefixes of the tails by the canonical stage map. -/
def consMap {S S' : Run D K (i + 1)} (φ : Run.Hom S S') {P : Prefix S.tail}
    {P' : Prefix S'.tail} (ψ : Prefix.Hom φ.tail P P') : Prefix.Hom φ (consC S P) (consC S' P') where
  c l h := match l, h with
    | 0, _ => cMap (φ.α 0 (Nat.zero_le _)) (φ.α 1 (Nat.succ_le_succ (Nat.zero_le _)))
        (ψ.c 0 (Nat.zero_le _)) (φ.hf 0 (Nat.succ_pos i)) (ψ.hu 0 (Nat.zero_le _))
    | l + 1, h => ψ.c l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => cMap_cu _ _ _ _ _
    | l + 1, h => ψ.hu l (Nat.le_of_succ_le_succ h)
  hg l h := match l, h with
    | 0, _ => cg_cMap _ _ _ _ _
    | l + 1, h => ψ.hg l (Nat.lt_of_succ_lt_succ h)
  htop := ψ.htop

/-- **Functoriality of the canonical prefix** in maps of runs. -/
def canonMap {i : ℕ} {R R' : Run D K i} (φ : Run.Hom R R') : Prefix.Hom φ (canon R) (canon R') :=
  match i, R, R', φ with
  | 0, _, _, φ => zeroMap φ
  | _ + 1, _, _, φ => consMap φ (canonMap φ.tail)

/-! ### Ordinary positive prefixes -/

variable (M) in
/-- An ordinary positive prefix: ordinary weak maps `f_l : A_l → A_{l+1}` (`l < i`) of
bifibrant objects and a trivial fibration `t : T → A_i`, `T` bifibrant. -/
structure OCRun (i : ℕ) where
  A : ℕ → M
  hA : ∀ l, l ≤ i → cfProperty M (A l)
  f : ∀ l, l < i → (A l ⟶ A (l + 1))
  hf : ∀ l (h : l < i), weakEquivalences M (f l h)
  T : M
  hT : cfProperty M T
  t : T ⟶ A i
  ht : trivialFibrations M t

open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_injective oT_comp oT_tens_comp dg_comp)
open StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd (col col_nat res tT_res res_dg ord0 dg_ord0 dg_injective)

variable (D) in
/-- The run of constant `q`-simplices `f_l` at `K = Δ[q]`; at `q = 0` the ordinary run. -/
def OCRun.run (q : ℕ) (O : OCRun M i) : Run D Δ[q] i where
  A := O.A
  hA := O.hA
  f l h := tT D q (dg q (O.f l h))
  T := O.T
  hT := O.hT
  t := O.t
  ht := O.ht

/-- The tail of an ordinary prefix. -/
def OCRun.tail (O : OCRun M (i + 1)) : OCRun M i where
  A l := O.A (l + 1)
  hA l h := O.hA (l + 1) (Nat.succ_le_succ h)
  f l h := O.f (l + 1) (Nat.succ_lt_succ h)
  hf l h := O.hf (l + 1) (Nat.succ_lt_succ h)
  T := O.T
  hT := O.hT
  t := O.t
  ht := O.ht

lemma col_tT_dg (q : ℕ) {X Y : M} (g : X ⟶ Y) :
    col D q X ≫ tT D 0 (dg 0 g) = tT D q (dg q g) := by
  rw [← tT_res, res_dg]

/-! ### The comparison of canonical prefixes -/

variable {q : ℕ}

/-- A comparison of an ordinary prefix with a `q`-prefix of the same ordinary input: maps
`c_l : U_l^0 → U_l^q` over `A_l`, identity on `T`, carrying the constant ordinary completed
arrows to the actual parameter arrows by strict commuting squares. -/
structure Cmp {O : OCRun M i} (P0 : Prefix (O.run D 0)) (Pq : Prefix (O.run D q)) where
  c : ∀ l, l ≤ i → (P0.U l ⟶ Pq.U l)
  hu : ∀ l (h : l ≤ i), c l h ≫ Pq.u l h = P0.u l h
  hg : ∀ l (h : l < i),
    (col D q (P0.U l) ≫ P0.g l h) ≫ c (l + 1) h = tensMap D (c l h.le) Δ[q] ≫ Pq.g l h
  htop : c i le_rfl = eqToHom (P0.top.trans Pq.top.symm)

/-- **The comparison maps are ordinary marked**, by two-out-of-three over `A_l`. -/
theorem Cmp.weak {O : OCRun M i} {P0 : Prefix (O.run D 0)} {Pq : Prefix (O.run D q)}
    (C : Cmp P0 Pq) (l : ℕ) (h : l ≤ i) : weakEquivalences M (C.c l h) := by
  have h2 : weakEquivalences M (C.c l h ≫ Pq.u l h) := by rw [C.hu]; exact (P0.hu l h).2
  exact (weakEquivalences M).of_postcomp _ _ (Pq.hu l h).2 h2

section CStage

variable (D q) {A₀ A₁ U0 Uq : M} (f : A₀ ⟶ A₁) {u0 : U0 ⟶ A₁} {uq : Uq ⟶ A₁} (c1 : U0 ⟶ Uq)
  (hc : c1 ≫ uq = u0)

include hc in
lemma kMap_w : (col D q _ ≫ ev (tT D 0 (dg 0 f)) u0 ≫ c1) ≫ uq =
    tensMap D (pullback.fst (adj D Δ[0] (tT D 0 (dg 0 f))) (cotMap D Δ[0] u0)) Δ[q] ≫
      tT D q (dg q f) := by
  rw [Category.assoc, Category.assoc, hc, ev_spec, ← col_tT_dg q f, ← Category.assoc,
    ← Category.assoc, col_nat, Category.assoc]

/-- The stage comparison `P^0 = A₀ ×_{A₁} U₀ → P^q = A₀ ×_{A₁^{Δ[q]}} U_q^{Δ[q]}`. -/
def kMap : Pf (tT D 0 (dg 0 f)) u0 ⟶ Pf (tT D q (dg q f)) uq :=
  toPf _ uq (pullback.fst _ _) (col D q _ ≫ ev _ u0 ≫ c1) (kMap_w D q f c1 hc)

/-- `c₀ = Q(P^0 → P^q)`. -/
def kc : cU (tT D 0 (dg 0 f)) u0 ⟶ cU (tT D q (dg q f)) uq :=
  (SimplicialModelFunctionComplex.Q D.factCof).map (kMap D q f c1 hc)

lemma kc_cu : kc D q f c1 hc ≫ cu _ uq = cu _ u0 := by
  rw [kc, cu, reassoc_of% (SimplicialModelFunctionComplex.q_naturality D.factCof (kMap D q f c1 hc)), kMap, toPf_fst, cu]

lemma kc_cg : (col D q _ ≫ cg (tT D 0 (dg 0 f)) u0) ≫ c1 =
    tensMap D (kc D q f c1 hc) Δ[q] ≫ cg _ uq := by
  rw [cg, cg, ← Category.assoc (tensMap D _ Δ[q]), ← StrongCotensorPrefixRefinement.Prefix.tensMap_comp', kc,
    SimplicialModelFunctionComplex.q_naturality, StrongCotensorPrefixRefinement.Prefix.tensMap_comp', kMap]
  simp only [Category.assoc, tens_toPf_ev]
  rw [reassoc_of% (col_nat (D := D) (q := q) (SimplicialModelFunctionComplex.q D.factCof (Pf (tT D 0 (dg 0 f)) u0)))]

end CStage

/-- The comparison of the zero prefixes: the identity of `T`. -/
def cmpZero (O : OCRun M 0) : Cmp (q := q) (canon (O.run D 0)) (canon (O.run D q)) where
  c _ _ := 𝟙 O.T
  hu l h := Category.id_comp _
  hg l h := absurd h (Nat.not_lt_zero l)
  htop := by simp [canon, zeroPrefix]; rfl

/-- Extend a comparison of the tails by the stage comparison. -/
def cmpSucc (O : OCRun M (i + 1))
    (C : Cmp (q := q) (canon (O.tail.run D 0)) (canon (O.tail.run D q))) :
    Cmp (q := q) (canon (O.run D 0)) (canon (O.run D q)) where
  c l h := match l, h with
    | 0, _ => kc D q (O.f 0 (Nat.succ_pos i)) (C.c 0 (Nat.zero_le _)) (C.hu 0 (Nat.zero_le _))
    | l + 1, h => C.c l (Nat.le_of_succ_le_succ h)
  hu l h := match l, h with
    | 0, _ => kc_cu _ _ _ _ _
    | l + 1, h => C.hu l (Nat.le_of_succ_le_succ h)
  hg l h := match l, h with
    | 0, _ => kc_cg _ _ _ _ _
    | l + 1, h => C.hg l (Nat.lt_of_succ_lt_succ h)
  htop := C.htop

/-- **The comparison** `c : canon (O at Δ[0]) → canon (O at Δ[q])`, by downward induction from
the identity on `T`. -/
def cmp {i : ℕ} (O : OCRun M i) : Cmp (q := q) (canon (O.run D 0)) (canon (O.run D q)) :=
  match i, O with
  | 0, O => cmpZero O
  | _ + 1, O => cmpSucc O (cmp O.tail)

/-! ### Naturality in ordinary marked inputs -/

/-- An ordinary marked map of ordinary positive prefixes. -/
structure OCRun.Hom (O O' : OCRun M i) where
  α : ∀ l, l ≤ i → (O.A l ⟶ O'.A l)
  wα : ∀ l (h : l ≤ i), weakEquivalences M (α l h)
  αT : O.T ⟶ O'.T
  wT : weakEquivalences M αT
  hf : ∀ l (h : l < i), O.f l h ≫ α (l + 1) h = α l h.le ≫ O'.f l h
  ht : O.t ≫ α i le_rfl = αT ≫ O'.t

variable (D q) in
/-- The induced map of the constant-simplex runs. -/
def OCRun.Hom.run {O O' : OCRun M i} (φ : OCRun.Hom O O') :
    Run.Hom (O.run D q) (O'.run D q) where
  α := φ.α
  wα := φ.wα
  αT := φ.αT
  wT := φ.wT
  hf l h := by
    apply oT_injective
    change oT D q (tT D q (dg q (O.f l h)) ≫ φ.α (l + 1) h) =
      oT D q (tensMap D (φ.α l h.le) Δ[q] ≫ tT D q (dg q (O'.f l h)))
    rw [oT_comp, oT_tT, oT_tens_comp, oT_tT, ← dg_comp, ← dg_comp, φ.hf]
  ht := φ.ht

/-- The tail of a map of ordinary prefixes. -/
def OCRun.Hom.tail {O O' : OCRun M (i + 1)} (φ : OCRun.Hom O O') : OCRun.Hom O.tail O'.tail where
  α l h := φ.α (l + 1) (Nat.succ_le_succ h)
  wα l h := φ.wα (l + 1) (Nat.succ_le_succ h)
  αT := φ.αT
  wT := φ.wT
  hf l h := φ.hf (l + 1) (Nat.succ_lt_succ h)
  ht := φ.ht

lemma kc_natural {A₀ A₁ U0 Uq A₀' A₁' U0' Uq' : M} {f : A₀ ⟶ A₁} {f' : A₀' ⟶ A₁'}
    {u0 : U0 ⟶ A₁} {uq : Uq ⟶ A₁} {u0' : U0' ⟶ A₁'} {uq' : Uq' ⟶ A₁'} {c1 : U0 ⟶ Uq}
    {c1' : U0' ⟶ Uq'} (hc : c1 ≫ uq = u0) (hc' : c1' ≫ uq' = u0') (α₀ : A₀ ⟶ A₀') (α₁ : A₁ ⟶ A₁')
    (γ0 : U0 ⟶ U0') (γq : Uq ⟶ Uq')
    (hf0 : tT D 0 (dg 0 f) ≫ α₁ = tensMap D α₀ Δ[0] ≫ tT D 0 (dg 0 f'))
    (hfq : tT D q (dg q f) ≫ α₁ = tensMap D α₀ Δ[q] ≫ tT D q (dg q f'))
    (hγ0 : γ0 ≫ u0' = u0 ≫ α₁) (hγq : γq ≫ uq' = uq ≫ α₁) (hn : c1 ≫ γq = γ0 ≫ c1') :
    kc D q f c1 hc ≫ cMap α₀ α₁ γq hfq hγq = cMap α₀ α₁ γ0 hf0 hγ0 ≫ kc D q f' c1' hc' := by
  rw [kc, cMap, cMap, kc, ← Functor.map_comp, ← Functor.map_comp]
  congr 1
  apply Pf_ext
  · simp only [Category.assoc, kMap, pfMap, toPf_fst, toPf_fst_assoc]
  · simp only [StrongCotensorPrefixRefinement.Prefix.tensMap_comp', Category.assoc, kMap, pfMap, tens_toPf_ev,
      tens_toPf_ev_assoc]
    rw [reassoc_of% (col_nat (D := D) (q := q) _)]
    simp only [Category.assoc, tens_toPf_ev_assoc, hn]

/-- **Naturality** of the comparison in ordinary marked maps of inputs: it commutes levelwise with
the canonical prefix maps (`canonMap`) at `Δ[0]` and at `Δ[q]`. -/
theorem cmp_natural {i : ℕ} {O O' : OCRun M i} (φ : OCRun.Hom O O') (l : ℕ) (h : l ≤ i) :
    (cmp (D := D) (q := q) O).c l h ≫ (canonMap (φ.run D q)).c l h =
      (canonMap (φ.run D 0)).c l h ≫ (cmp (D := D) (q := q) O').c l h :=
  match i, O, O', φ, l, h with
  | 0, _, _, φ, _, _ => (Category.id_comp _).trans (Category.comp_id _).symm
  | _ + 1, _, _, φ, l, h => match l, h with
    | 0, _ => kc_natural _ _ _ _ _ _ _ _ _ _ (cmp_natural φ.tail 0 (Nat.zero_le _))
    | l + 1, h => cmp_natural φ.tail l (Nat.le_of_succ_le_succ h)

/-! ### Seams of a comparison -/

open StableAdams.GammaSpaceHomotopyTheory.ConstantPositiveRunCompletion.RunOrd (res_comp res_id oT_col)

/-- One seam of a comparison, as `q`-arrows: `res(g⁰_l) ≫ c_{l+1} = c_l ≫ g^q_l`. -/
lemma Cmp.seam {O : OCRun M i} {P0 : Prefix (O.run D 0)} {Pq : Prefix (O.run D q)}
    (C : Cmp P0 Pq) (l : ℕ) (h : l < i) :
    dg q (C.c l h.le) ≫ oT D q (Pq.g l h) = res q (oT D 0 (P0.g l h)) ≫ dg q (C.c (l + 1) h) := by
  rw [← oT_tens_comp, ← C.hg l h, oT_comp, oT_col]

end StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre
