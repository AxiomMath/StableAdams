module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquivConnected
public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classifying classes of locally constant rank

The monoid `VectC X = Σ k, [X, G∞(k)]` fixes one global rank, so on a disconnected base it does not see
bundles whose rank differs between components. Here the classifying object is the whole disjoint union
`MS = Σ n, G∞(n)`, so the rank of a class is a locally constant function on `X`.

For a compact space `X`:

* `sumP`, `sumS`: the pointwise interleaved sum of maps `X → MS`; continuous because each pair of rank pieces is a
  compact clopen subspace (`continuous_sumP_comp`), and compatible with homotopy (`sumS_homotopic`);
* `sigM`, `sigH`: rankwise self-maps and rankwise homotopies of `G∞(n)` lifted to `MS`;
* **`VectS X = [X, MS]`** is a commutative monoid (`instAddCommMonoidVectS`): associativity, units and
  commutativity from the rankwise homotopies `unitRHomotopy`, `unitLHomotopy`, `oddRotHomotopy assocEmb`,
  `rotHomotopy` and the identities `gConj_assoc`, `reGfun_sumGinf`;
* `rankS : VectS X →+ (X → ℕ)`, the locally constant rank, and `KZeroS X = GrothendieckAddGroup (VectS X)` with
  `rankKS : KZeroS X →+ (X → ℤ)`;
* `vlineS`, **`vclassS_shift`**: `[shiftT ∘ g] = [ℂ] + [g]` (prepend-unit stabilization is addition of the trivial
  line, through `oddRotHomotopy preEmb`/`ilEmb` and `gConj_sInf`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Set Function Topology
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- The classifying space of all ranks. -/
abbrev MS : Type := Σ n, Ginf n

/-- The pointwise interleaved sum on `MS`. -/
def sumP (u v : MS) : MS := ⟨u.1 + v.1, sumGinf u.2 v.2⟩

theorem continuous_rankMS {Y : Type} [TopologicalSpace Y] (f : C(Y, MS)) : Continuous fun y => (f y).1 :=
  (continuous_sigma fun _ => continuous_const).comp f.continuous

/-- The rank-`a` part of a map to `MS` over the set where it has rank `a`. -/
def rankPart {Y : Type} [TopologicalSpace Y] (f : C(Y, MS)) (a : ℕ) (U : Set Y) (hU : ∀ z ∈ U, (f z).1 = a) :
    C(U, Ginf a) :=
  ⟨fun z => cast (congrArg Ginf (hU z.1 z.2)) (f z).2, by
    refine (Topology.IsOpenEmbedding.sigmaMk : IsOpenEmbedding (Sigma.mk a : Ginf a → MS)).isEmbedding.continuous_iff.2 ?_
    exact (f.continuous.comp continuous_subtype_val).congr fun z => ginfSigma_eq_cast (f z) (hU z.1 z.2)⟩

theorem rankPart_spec {Y : Type} [TopologicalSpace Y] (f : C(Y, MS)) (a : ℕ) (U : Set Y)
    (hU : ∀ z ∈ U, (f z).1 = a) (z : U) : f z = ⟨a, rankPart f a U hU z⟩ :=
  ginfSigma_eq_cast (f z) (hU z.1 z.2)

/-- **The pointwise sum of two maps from a compact space to `MS` is continuous.** -/
theorem continuous_sumP_comp {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f g : C(Y, MS)) :
    Continuous fun y => sumP (f y) (g y) := by
  rw [continuous_iff_continuousAt]
  intro y
  let U : Set Y := {z | (f z).1 = (f y).1 ∧ (g z).1 = (g y).1}
  have hUo : IsOpen U := ((isOpen_discrete {(f y).1}).preimage (continuous_rankMS f)).inter
    ((isOpen_discrete {(g y).1}).preimage (continuous_rankMS g))
  have hUc : IsClosed U := ((isClosed_discrete {(f y).1}).preimage (continuous_rankMS f)).inter
    ((isClosed_discrete {(g y).1}).preimage (continuous_rankMS g))
  have : CompactSpace U := isCompact_iff_compactSpace.1 hUc.isCompact
  let fa := rankPart f (f y).1 U fun z hz => hz.1
  let gb := rankPart g (g y).1 U fun z hz => hz.2
  have hrest : ∀ z : U, sumP (f z) (g z) = ⟨(f y).1 + (g y).1, sumGinf (fa z) (gb z)⟩ := fun z =>
    (congrArg₂ sumP (rankPart_spec f _ U (fun z hz => hz.1) z) (rankPart_spec g _ U (fun z hz => hz.2) z)).trans rfl
  have hc : ContinuousOn (fun y => sumP (f y) (g y)) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_sigmaMk.comp (continuous_sumGinf_compact fa gb)).congr fun z => (hrest z).symm
  exact hc.continuousAt (hUo.mem_nhds ⟨rfl, rfl⟩)

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- The pointwise sum of maps to `MS`. -/
def sumS (f g : C(X, MS)) : C(X, MS) := ⟨fun x => sumP (f x) (g x), continuous_sumP_comp f g⟩

theorem sumS_homotopic {f f' g g' : C(X, MS)} (hf : f.Homotopic f') (hg : g.Homotopic g') :
    (sumS f g).Homotopic (sumS f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨⟨⟨fun p => sumP (F p) (G p), continuous_sumP_comp F.toContinuousMap G.toContinuousMap⟩,
    fun x => by
      change sumP (F (0, x)) (G (0, x)) = sumP (f x) (g x)
      rw [F.apply_zero, G.apply_zero],
    fun x => by
      change sumP (F (1, x)) (G (1, x)) = sumP (f' x) (g' x)
      rw [F.apply_one, G.apply_one]⟩⟩

/-! ### Rankwise self-maps and homotopies -/

/-- A rankwise self-map of `MS`. -/
def sigM (φ : ∀ n, C(Ginf n, Ginf n)) : C(MS, MS) :=
  ⟨Sigma.map id fun n => φ n, continuous_sigma_map.2 fun n => (φ n).continuous⟩

theorem sigM_apply (φ : ∀ n, C(Ginf n, Ginf n)) (n : ℕ) (P : Ginf n) : sigM φ ⟨n, P⟩ = ⟨n, φ n P⟩ := rfl

theorem sigM_id : sigM (fun n => ContinuousMap.id (Ginf n)) = ContinuousMap.id MS := ContinuousMap.ext fun _ => rfl

/-- A rankwise homotopy, lifted to `MS`. -/
def sigH {φ ψ : ∀ n, C(Ginf n, Ginf n)} (H : ∀ n, (φ n).Homotopy (ψ n)) : (sigM φ).Homotopy (sigM ψ) where
  toFun p := ⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩
  continuous_toFun := by
    have e : (fun p : I × MS => (⟨p.2.1, H p.2.1 (p.1, p.2.2)⟩ : MS)) =
        (fun q : Σ n, Ginf n × I => (⟨q.1, H q.1 (q.2.2, q.2.1)⟩ : MS)) ∘
          ((Homeomorph.prodComm I MS).trans Homeomorph.sigmaProdDistrib) := rfl
    rw [e]
    exact (continuous_sigma fun n => (continuous_sigmaMk : Continuous (Sigma.mk n : Ginf n → MS)).comp
      ((H n).continuous.comp (continuous_snd.prodMk continuous_fst))).comp (Homeomorph.continuous _)
  map_zero_left p := by
    obtain ⟨n, P⟩ := p
    exact congrArg (Sigma.mk n) ((H n).apply_zero P)
  map_one_left p := by
    obtain ⟨n, P⟩ := p
    exact congrArg (Sigma.mk n) ((H n).apply_one P)

/-- A rankwise homotopy from the identity, lifted to `MS`. -/
def liftHtp {ψ : ∀ n, C(Ginf n, Ginf n)} (H : ∀ n, (ContinuousMap.id (Ginf n)).Homotopy (ψ n)) :
    (ContinuousMap.id MS).Homotopy (sigM ψ) :=
  (sigH H).cast sigM_id rfl

theorem sig_re {m n : ℕ} (h : m = n) (Y : Ginf m) : (⟨m, Y⟩ : MS) = ⟨n, reGfun h Y⟩ := by
  subst h; rfl

theorem sigMap_re (φ : ∀ n, C(Ginf n, Ginf n)) {m n : ℕ} (h : m = n) (Y : Ginf m) :
    (⟨n, φ n (reGfun h Y)⟩ : MS) = ⟨m, φ m Y⟩ := by
  subst h; rfl

/-! ### The monoid -/

variable (X) in
/-- The homotopy relation on maps `X → MS`. -/
def htSetoidS : Setoid C(X, MS) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

variable (X) in
/-- **Classifying classes of locally constant rank**, `[X, MS]`. -/
abbrev VectS : Type := Quotient (htSetoidS X)

/-- The constant rank-zero map. -/
def zeroS : C(X, MS) := ContinuousMap.const X ⟨0, zeroG⟩

instance : Add (VectS X) := ⟨Quotient.map₂ sumS fun _ _ hf _ _ hg => sumS_homotopic hf hg⟩

instance : Zero (VectS X) := ⟨⟦zeroS⟧⟩

theorem vaddS_mk (f g : C(X, MS)) : (⟦f⟧ : VectS X) + ⟦g⟧ = ⟦sumS f g⟧ := rfl

theorem assoc_pt (u v w : MS) :
    sigM (fun n => gConj assocEmb n) (sumP (sumP u v) w) = sigM (fun n => unitL n) (sumP u (sumP v w)) := by
  obtain ⟨a, P⟩ := u
  obtain ⟨b, Q⟩ := v
  obtain ⟨c, R⟩ := w
  change (⟨a + b + c, gConj assocEmb (a + b + c) (sumGinf (sumGinf P Q) R)⟩ : MS) =
    ⟨a + (b + c), unitL (a + (b + c)) (sumGinf P (sumGinf Q R))⟩
  rw [gConj_assoc]
  exact sigMap_re (fun n => unitL n) (Nat.add_assoc a b c).symm _

theorem vaddS_assoc (u v w : VectS X) : u + v + w = u + (v + w) := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  induction w using Quotient.inductionOn with | h h => ?_
  refine Quotient.sound ?_
  change (sumS (sumS f g) h).Homotopic (sumS f (sumS g h))
  have h1 := htp_id (liftHtp fun n => unitRHomotopy n) (sumS (sumS f g) h)
  have h2 := htp_of (sigH fun n => oddRotHomotopy assocEmb n) (sumS (sumS f g) h)
  have e3 : (sigM fun n => gConj assocEmb n).comp (sumS (sumS f g) h) =
      (sigM fun n => unitL n).comp (sumS f (sumS g h)) :=
    ContinuousMap.ext fun x => assoc_pt (f x) (g x) (h x)
  rw [e3] at h2
  exact (h1.trans h2).trans (htp_id (liftHtp fun n => unitLHomotopy n) _).symm

theorem zero_sumP (u : MS) : sumP ⟨0, zeroG⟩ u = sigM (fun n => unitL n) u := by
  obtain ⟨n, P⟩ := u
  exact sig_re (Nat.zero_add n) _

theorem sumP_zero (u : MS) : sumP u ⟨0, zeroG⟩ = sigM (fun n => unitR n) u := by
  obtain ⟨n, P⟩ := u
  exact sig_re (Nat.add_zero n) _

theorem vzeroS_add (u : VectS X) : 0 + u = u := by
  induction u using Quotient.inductionOn with | h f => ?_
  refine Quotient.sound ?_
  change (sumS zeroS f).Homotopic f
  have e : sumS zeroS f = (sigM fun n => unitL n).comp f := ContinuousMap.ext fun x => zero_sumP (f x)
  rw [e]
  exact (htp_id (liftHtp fun n => unitLHomotopy n) f).symm

theorem vaddS_zero (u : VectS X) : u + 0 = u := by
  induction u using Quotient.inductionOn with | h f => ?_
  refine Quotient.sound ?_
  change (sumS f zeroS).Homotopic f
  have e : sumS f zeroS = (sigM fun n => unitR n).comp f := ContinuousMap.ext fun x => sumP_zero (f x)
  rw [e]
  exact (htp_id (liftHtp fun n => unitRHomotopy n) f).symm

theorem comm_pt (u v : MS) : sumP v u = sigM (fun n => swapGC n) (sumP u v) := by
  obtain ⟨n, P⟩ := u
  obtain ⟨m, Q⟩ := v
  exact (sig_re (Nat.add_comm m n) _).trans (congrArg (Sigma.mk (n + m)) (reGfun_sumGinf P Q))

theorem vaddS_comm (u v : VectS X) : u + v = v + u := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  refine Quotient.sound ?_
  change (sumS f g).Homotopic (sumS g f)
  have e : sumS g f = (sigM fun n => swapGC n).comp (sumS f g) := ContinuousMap.ext fun x => comm_pt (f x) (g x)
  rw [e]
  exact htp_id (liftHtp fun n => rotHomotopy n) (sumS f g)

/-- **The commutative monoid of classes of locally constant rank.** -/
instance instAddCommMonoidVectS : AddCommMonoid (VectS X) where
  add_assoc := vaddS_assoc
  zero_add := vzeroS_add
  add_zero := vaddS_zero
  add_comm := vaddS_comm
  nsmul := nsmulRec

/-! ### Locally constant rank -/

theorem rank_homotopic {f g : C(X, MS)} (h : f.Homotopic g) : (fun x => (f x).1) = fun x => (g x).1 := by
  obtain ⟨H⟩ := h
  funext x
  have hc : Continuous fun t : I => (H (t, x)).1 :=
    continuous_rankMS H.toContinuousMap |>.comp (continuous_id.prodMk continuous_const)
  have := PreconnectedSpace.constant inferInstance hc (x := 0) (y := 1)
  simpa [H.apply_zero, H.apply_one] using this

/-- **The locally constant rank of a class.** -/
def rankS : VectS X →+ (X → ℕ) where
  toFun := Quotient.lift (fun f : C(X, MS) => fun x => (f x).1) fun _ _ h => rank_homotopic h
  map_zero' := rfl
  map_add' u v := by
    induction u using Quotient.inductionOn with | h f => ?_
    induction v using Quotient.inductionOn with | h g => ?_
    rfl

theorem rankS_mk (f : C(X, MS)) (x : X) : rankS (⟦f⟧ : VectS X) x = (f x).1 := rfl

variable (X) in
/-- **The group completion of the classes of locally constant rank.** -/
abbrev KZeroS : Type := Algebra.GrothendieckAddGroup (VectS X)

/-- The locally constant virtual rank. -/
def rankKS : KZeroS X →+ (X → ℤ) :=
  Algebra.GrothendieckAddGroup.lift ((AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) X).comp rankS)

theorem rankKS_of (v : VectS X) (x : X) : rankKS (Algebra.GrothendieckAddGroup.of v) x = (rankS v x : ℤ) := by
  have h := congrArg (fun φ : VectS X →+ (X → ℤ) => φ v)
    (Algebra.GrothendieckAddGroup.lift.symm_apply_apply
      ((AddMonoidHom.compLeft (Nat.castAddMonoidHom ℤ) X).comp (rankS (X := X))))
  rw [Algebra.GrothendieckAddGroup.lift_symm_apply] at h
  exact congrFun h x

/-! ### The trivial line and stabilization -/

/-- The constant trivial line. -/
def lineS : C(X, MS) := ContinuousMap.const X ⟨1, lineG⟩

/-- The class of the trivial line. -/
def vlineS : VectS X := ⟦lineS⟧

theorem shift_pt (u : MS) :
    sigM (fun n => gConj preEmb n) (shiftT u) = sigM (fun n => gConj ilEmb n) (sumP ⟨1, lineG⟩ u) := by
  obtain ⟨n, P⟩ := u
  change (⟨n + 1, gConj preEmb (n + 1) (sInf P)⟩ : MS) = ⟨1 + n, gConj ilEmb (1 + n) (sumGinf lineG P)⟩
  rw [gConj_sInf]
  exact sigMap_re (fun n => gConj ilEmb n) (Nat.add_comm 1 n) _

/-- **Prepend-unit stabilization adds the trivial line**, for maps of locally constant rank. -/
theorem vclassS_shift (g : C(X, MS)) : (⟦(shItC 1).comp g⟧ : VectS X) = vlineS + ⟦g⟧ := by
  refine Quotient.sound ?_
  change ((shItC 1).comp g).Homotopic (sumS lineS g)
  have h1 := htp_id (liftHtp fun n => unitRHomotopy n) ((shItC 1).comp g)
  have h2 := htp_of (sigH fun n => oddRotHomotopy preEmb n) ((shItC 1).comp g)
  have e : (sigM fun n => gConj preEmb n).comp ((shItC 1).comp g) =
      (sigM fun n => gConj ilEmb n).comp (sumS lineS g) := ContinuousMap.ext fun x => shift_pt (g x)
  rw [e] at h2
  have h3 := htp_of (sigH fun n => oddRotHomotopy ilEmb n) (sumS lineS g)
  have h4 := htp_id (liftHtp fun n => unitRHomotopy n) (sumS lineS g)
  exact ((h1.trans h2).trans h3.symm).trans h4.symm

theorem vclassS_shIt (g : C(X, MS)) : ∀ i, (⟦(shItC i).comp g⟧ : VectS X) = i • vlineS + ⟦g⟧
  | 0 => by rw [zero_nsmul, zero_add]; rfl
  | i + 1 => by
    have e : (shItC (i + 1)).comp g = (shItC 1).comp ((shItC i).comp g) :=
      ContinuousMap.ext fun x => Function.iterate_succ_apply' shiftT i (g x)
    rw [e, vclassS_shift, vclassS_shIt g i, succ_nsmul', add_assoc]

end StableAdams.ConnectiveComplexKTheory.KGeom
