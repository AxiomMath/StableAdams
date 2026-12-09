module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphPushout
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.WordLengthBound
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.BeadCount
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.CellCoproduct
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# (G2): the square of graphs of `𝔖 L' = 𝔖(N W ⊔_{∐Δ[1]} ∐J)` is a pushout

Arrows of length `≤ 1` in `(𝔖 K)_q` are identities or single normal beads (`len_le_one_cases`).

* `rz_congr`, `inIm_rz`: a single bead whose simplex lies in the image of a monomorphism `g` is
  realized by an arrow in the image of `(𝔖 g)_q`;
* `nfl_map_single`: under any `g`, a normal bead with nondegenerate image normalizes to the pushed
  bead;
* levelwise facts of `lw_pushout0` in `Type`: `lw_pb` (a `∐J`-simplex whose image comes
  from `N W` comes from `∐Δ[1]`), `lw_inj` (injectivity off `∐Δ[1]`), `lw_cover`, `wJ_surj0`,
  `liftW_surj0`; **`jL_nonDeg`**: a nondegenerate simplex of `∐J` not in `∐Δ[1]` stays
  nondegenerate in `L'`;
* **`hpo_graph`**: input `hpo` of `star_of_graph`, for every degree `q`, through the
  generic `graph_isPushout`.

Identity arrows of `W` (whose `Δ[1]` collapses to a vertex under `wAtt0`), coincident vertices and
degenerate beads are all covered: `wAtt0` never needs to be injective, only `wJ` and `liftW`.
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch

section Rig

variable {K K' : SSet.{u}} {q : ℕ}

lemma rz_congr {l l' : List (NB K q)} (hl : l = l') {x x' y y' : K _⦋0⦌} (hx : x = x')
    (hy : y = y') (h : Chn x y l) (h' : Chn x' y' l') : HEq (rz l x y h) (rz l' x' y' h') := by
  subst hl hx hy
  rfl

lemma normB_length_le_flag {n : ℕ} (σ : K _⦋n⦌) (F : Fl n q) (hb : F.bot = {0, Fin.last n})
    (ht : F.top = Finset.univ) : (normB n σ F).length ≤ 1 := by
  rw [normB_ez _ _ ht (intJ_empty_of_bot _ hb)]
  exact ezB_length_le _ _

variable (K q) in
/-- The object of `(𝔖 K)_q` at a vertex. -/
abbrev obV (v : K _⦋0⦌) : Deg (RigS K) q := ForgetEnrichment.of SSet.{u} (Rig.mk v)

lemma chn_single (b : NB K q) : Chn b.src b.tgt [b] := by
  constructor <;> rfl

lemma rigLen_rz (l : List (NB K q)) (x y : K _⦋0⦌) (hc : Chn x y l) :
    (rigLen K q).len (rz l x y hc : obV K q x ⟶ obV K q y) =
      (l.flatMap fun b => normB (b.m + 1) b.τ b.F).length := by
  refine (rigLen_eq _).trans ?_
  exact congrArg List.length (RigidifiedRightCone.nfF_rz_any l _ _ hc)

/-- **Arrows of length `≤ 1`** are identities or single normal beads. -/
lemma len_le_one_cases {X Y : Deg (RigS K) q} (f : X ⟶ Y) (h : (rigLen K q).len f ≤ 1) :
    (rigLen K q).len f = 0 ∨ ∃ (b : NB K q) (_ : b.Normal) (hc : Chn (dv X) (dv Y) [b]),
      (rigLen K q).len f = 1 ∧ f = rz [b] (dv X) (dv Y) hc := by
  obtain ⟨⟨l, hn, hc⟩, hl⟩ := (nfEquiv q (dv X) (dv Y)).surjective f
  change rz l (dv X) (dv Y) hc = f at hl
  subst hl
  have hlen : (rigLen K q).len (rz l (dv X) (dv Y) hc : X ⟶ Y) = l.length := by
    refine (rigLen_eq _).trans ?_
    exact congrArg List.length (nfF_rz l _ _ hc hn)
  match l, hn, hc, hlen with
  | [], _, _, hlen => exact Or.inl hlen
  | [b], hn, hc, hlen => exact Or.inr ⟨b, hn b List.mem_cons_self, hc, hlen, rfl⟩
  | _ :: _ :: _, _, _, hlen => rw [hlen] at h; simp at h

/-- **A single bead in the image of a monomorphism.** -/
lemma inIm_rz (g : K ⟶ K') [Mono g] {X Y : Deg (RigS K') q} (b : NB K' q)
    (hc : Chn (dv X) (dv Y) [b]) (hτ : b.τ ∈ Set.range (g.app _)) :
    InIm (degFun (rigS g) q) (rz [b] (dv X) (dv Y) hc : X ⟶ Y) := by
  obtain ⟨t, ht⟩ := hτ
  have h0 : g.app _ (vtx K t (tO _ 0)) = dv X := by
    rw [← vtx_push, ht]; exact hc.1
  have h1 : g.app _ (vtx K t (tO _ (Fin.last _))) = dv Y := by
    rw [← vtx_push, ht]; exact hc.2
  have hc' : Chn (g.app _ (vtx K t (tO _ 0))) (g.app _ (vtx K t (tO _ (Fin.last _)))) [b] := by
    rw [h0, h1]; exact hc
  obtain ⟨w, hw⟩ := HomwiseAnodyneRigidification.lift_word (q := q) g [b] _ _ hc' (by
    intro c hc
    rw [List.mem_singleton.1 hc]
    exact ⟨t, ht⟩)
  refine ⟨ForgetEnrichment.of SSet.{u} (Rig.mk (vtx K t (tO _ 0))),
    ForgetEnrichment.of SSet.{u} (Rig.mk (vtx K t (tO _ (Fin.last _)))), w,
    congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS K') q)) h0,
    congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS K') q)) h1, ?_⟩
  change HEq (((rigMap g).map _ _).app (op ⦋q⦌) w) _
  rw [hw]
  exact rz_congr rfl h0 h1 _ _

lemma normal_push (g : K ⟶ K') (b : NB K q) (hb : b.Normal)
    (hn : g.app _ b.τ ∈ K'.nonDegenerate _) : (nbPush g b).Normal :=
  ⟨hn, hb.2.1, hb.2.2⟩

/-- **The normal form of the image of a single normal bead with nondegenerate image.** -/
lemma nfl_map_single (g : K ⟶ K') (b : NB K q) (hb : b.Normal)
    (hn : g.app _ b.τ ∈ K'.nonDegenerate _) {x y : K _⦋0⦌} (hc : Chn x y [b]) :
    nfl (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz [b] x y hc) :
      mkO K' q (g.app _ x) ⟶ mkO K' q (g.app _ y)) = [nbPush g b] := by
  refine (RigidifiedRightCone.nfF_rigMap g [b] x y hc).trans ?_
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact normB_normal (nbPush g b) (normal_push g b hb hn)

lemma nbPush_inj_τ {K₁ K₂ : SSet.{u}} {g : K₁ ⟶ K'} {g' : K₂ ⟶ K'} {b : NB K₁ q} {b' : NB K₂ q}
    (h : nbPush g b = nbPush g' b') :
    b.m = b'.m ∧ HEq (g.app _ b.τ) (g'.app _ b'.τ) ∧ HEq b.F b'.F := by
  obtain ⟨m, τ, F⟩ := b
  obtain ⟨m', τ', F'⟩ := b'
  simp only [nbPush, NB.mk.injEq] at h
  exact h

end Rig

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

section Square

variable (n : SimplexCategoryᵒᵖ)

lemma lw_po_app : IsPushout ((TotalMarkingReduction.wAtt0 X W).app n) ((wJ X W).app n) ((liftW X W).app n)
    ((TotalMarkingReduction.jL X W).app n) :=
  (TotalMarkingReduction.lw_pushout0 X W).map ((evaluation _ _).obj n)

omit [W.IsMultiplicative] in
lemma wJ_inj : Function.Injective ((wJ X W).app n) :=
  (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 inferInstance n)

/-- A `∐J`-simplex whose image comes from `N W` comes from `∐Δ[1]`. -/
lemma lw_pb {τ : (SB X W).obj n} {v : (SV X W).obj n}
    (h : (TotalMarkingReduction.jL X W).app n τ = (liftW X W).app n v) :
    ∃ a, (wJ X W).app n a = τ ∧ (TotalMarkingReduction.wAtt0 X W).app n a = v := by
  have hp := Types.isPullback_of_isPushout (lw_po_app X W n).flip (wJ_inj X W n)
  rw [Types.isPullback_iff] at hp
  exact hp.2.2 τ v h

/-- Injectivity off `∐Δ[1]`. -/
lemma lw_inj {τ τ' : (SB X W).obj n} (hτ : τ ∉ Set.range ((wJ X W).app n))
    (h : (TotalMarkingReduction.jL X W).app n τ = (TotalMarkingReduction.jL X W).app n τ') : τ = τ' := by
  have hmJ : Mono ((wJ X W).app n) := (mono_iff_injective _).2 (wJ_inj X W n)
  rcases TotalMarkingReduction.types_inl_eq_inl (hf := hmJ) (lw_po_app X W n).flip.isColimit h with
    h2 | ⟨x₀, y₀, -, rfl, -⟩
  · exact h2
  · exact (hτ ⟨x₀, rfl⟩).elim

lemma lw_w_app (a : (SA X W).obj n) :
    (liftW X W).app n ((TotalMarkingReduction.wAtt0 X W).app n a) =
      (TotalMarkingReduction.jL X W).app n ((wJ X W).app n a) :=
  congrArg (fun f => f.app n a) (TotalMarkingReduction.lw_pushout0 X W).w

/-- Joint surjectivity. -/
lemma lw_cover (v : (SD X W).obj n) :
    (∃ x, (liftW X W).app n x = v) ∨ ∃ y, (TotalMarkingReduction.jL X W).app n y = v := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨k⟩ := n
  induction k using SimplexCategory.rec with | _ m => ?_
  rcases hv with ⟨x, hx⟩ | ⟨w, y, hy⟩
  · exact Or.inl ⟨x, Subtype.ext hx⟩
  · exact Or.inr ⟨(Sigma.ι (fun _ : WIdx X W => StableAdams.SectionedFibrationClassification.QCat.J.{u}) w).app _ y, Subtype.ext hy⟩

end Square

omit [W.IsMultiplicative] in
lemma wJ_surj0 : Function.Surjective ((wJ X W).app (op ⦋0⦌)) := by
  intro s
  have hc := isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌))
    (colimit.isColimit (Discrete.functor fun _ : WIdx X W => StableAdams.SectionedFibrationClassification.QCat.J.{u}))
  obtain ⟨⟨w⟩, t, rfl⟩ := Types.jointly_surjective_of_isColimit hc s
  obtain ⟨v, rfl⟩ := ΔJ_bij.2 t
  refine ⟨(Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) w).app _ v, ?_⟩
  change (Sigma.ι (fun _ : WIdx X W => (Δ[1] : SSet.{u})) w ≫ wJ X W).app _ v = _
  rw [wJ, Sigma.ι_map]
  rfl

lemma liftW_surj0 (v : (SD X W) _⦋0⦌) : ∃ x, (liftW X W).app _ x = v := by
  rcases lw_cover X W _ v with h | ⟨y, rfl⟩
  · exact h
  · obtain ⟨a, rfl⟩ := wJ_surj0 X W y
    exact ⟨_, lw_w_app X W _ a⟩

/-- **Nondegenerate simplices of `∐J` off `∐Δ[1]` stay nondegenerate in `L'`.** -/
theorem jL_nonDeg {m : ℕ} (τ : (SB X W) _⦋m⦌) (hτ : τ ∈ (SB X W).nonDegenerate m)
    (hr : τ ∉ Set.range ((wJ X W).app _)) :
    (TotalMarkingReduction.jL X W).app _ τ ∈ (SD X W).nonDegenerate m := by
  rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.mem_degenerate_iff]
  rintro ⟨k, hk, f, hf, z, hz⟩
  rcases lw_cover X W _ z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have e : (TotalMarkingReduction.jL X W).app _ τ = (liftW X W).app _ ((SV X W).map f.op x) :=
      hz.symm.trans (NatTrans.naturality_apply (liftW X W) f.op x).symm
    obtain ⟨a, ha, -⟩ := lw_pb X W _ e
    exact hr ⟨a, ha⟩
  · have e : (TotalMarkingReduction.jL X W).app _ ((SB X W).map f.op y) = (TotalMarkingReduction.jL X W).app _ τ :=
      (NatTrans.naturality_apply (TotalMarkingReduction.jL X W) f.op y).trans hz
    by_cases hy : (SB X W).map f.op y ∈ Set.range ((wJ X W).app _)
    · obtain ⟨a, ha⟩ := hy
      have e2 : (TotalMarkingReduction.jL X W).app _ τ = (liftW X W).app _ ((TotalMarkingReduction.wAtt0 X W).app _ a) := by
        rw [lw_w_app, ha, e]
      obtain ⟨a', ha', -⟩ := lw_pb X W _ e2
      exact hr ⟨a', ha'⟩
    · have := lw_inj X W _ hy e
      apply hτ
      rw [SSet.mem_degenerate_iff]
      exact ⟨k, hk, f, hf, y, this⟩

/-! ### The arrow conditions -/

section Arrows

variable (q : ℕ)

local notation "jF" => degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q
local notation "iF" => degFun (rigS (wJ X W)) q
local notation "rF" => degFun (rigS (liftW X W)) q
local notation "sF" => degFun (rigS (TotalMarkingReduction.jL X W)) q

lemma sq_fun : jF ⋙ rF = iF ⋙ sF := by
  rw [← FreeLengthFiltration.degFun_comp, ← FreeLengthFiltration.degFun_comp, ← TotalMarkingReduction.rigS_comp, ← TotalMarkingReduction.rigS_comp,
    (TotalMarkingReduction.lw_pushout0 X W).w]

omit [W.IsMultiplicative] in
lemma hiobj (b : Deg (RigS (SB X W)) q) : ∃ a, (iF).obj a = b := by
  obtain ⟨a, ha⟩ := wJ_surj0 X W (dv b)
  exact ⟨ForgetEnrichment.of SSet.{u} (Rig.mk a),
    congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS (SB X W)) q)) ha⟩

lemma rObj (d : Deg (RigS (SD X W)) q) : ∃ v, (rF).obj v = d := by
  obtain ⟨a, ha⟩ := liftW_surj0 X W (dv d)
  exact ⟨ForgetEnrichment.of SSet.{u} (Rig.mk a),
    congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS (SD X W)) q)) ha⟩

/-- (Hd) -/
lemma arrow_Hd {d₀ d₁ : Deg (RigS (SD X W)) q} (e : d₀ ⟶ d₁) (he : (rigLen (SD X W) q).len e ≤ 1) :
    InIm1 rF (rigLen (SV X W) q) e ∨ InIm1 sF (rigLen (SB X W) q) e := by
  rcases len_le_one_cases e he with h0 | ⟨b, hb, hc, h1, rfl⟩
  · left
    refine inIm1_of_len _ _ _ (fun f => rigLen_map (liftW X W) f) _ he ?_
    exact inIm_id _ rF (rObj X W q) e h0
  · rcases lw_cover X W _ b.τ with ⟨x, hx⟩ | ⟨y, hy⟩
    · left
      refine inIm1_of_len _ _ _ (fun f => rigLen_map (liftW X W) f) _ he ?_
      exact inIm_rz (liftW X W) b hc ⟨x, hx⟩
    · right
      let b' : NB (SB X W) q := ⟨b.m, y, b.F⟩
      have hpb : nbPush (TotalMarkingReduction.jL X W) b' = b := by
        obtain ⟨m, τ, F⟩ := b
        change (⟨m, (TotalMarkingReduction.jL X W).app _ y, F⟩ : NB (SD X W) q) = ⟨m, τ, F⟩
        rw [hy]
      have hs : (TotalMarkingReduction.jL X W).app _ b'.src = dv d₀ := by
        rw [← vtx_push]; exact (congrArg NB.src hpb).trans hc.1
      have ht : (TotalMarkingReduction.jL X W).app _ b'.tgt = dv d₁ := by
        rw [← vtx_push]; exact (congrArg NB.tgt hpb).trans hc.2
      refine ⟨obV _ q b'.src, obV _ q b'.tgt, rz [b'] b'.src b'.tgt (chn_single b'), ?_,
        congrArg (fun v => (obV (SD X W) q v)) hs, congrArg (fun v => (obV (SD X W) q v)) ht, ?_⟩
      · rw [rigLen_rz, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact normB_length_le_flag _ _ hb.2.1 hb.2.2
      · refine HEq.trans (heq_of_eq (rigMap_rz (TotalMarkingReduction.jL X W) [b'] b'.src b'.tgt
          (chn_single b'))) ?_
        exact rz_congr (by rw [List.map_cons, List.map_nil, hpb]) hs ht _ _

/-- Generators of `∐J` off `∐Δ[1]`. -/
lemma gen_off {b₀ b₁ : Deg (RigS (SB X W)) q} (f : b₀ ⟶ b₁)
    (hf : (rigLen (SB X W) q).len f = 1) (hn : ¬ InIm iF f) :
    ∃ (b : NB (SB X W) q) (_ : b.Normal) (hc : Chn (dv b₀) (dv b₁) [b]),
      f = rz [b] (dv b₀) (dv b₁) hc ∧ b.τ ∉ Set.range ((wJ X W).app _) ∧
      nfl (((sF).map f : _) : mkO (SD X W) q ((TotalMarkingReduction.jL X W).app _ (dv b₀)) ⟶
        mkO (SD X W) q ((TotalMarkingReduction.jL X W).app _ (dv b₁))) = [nbPush (TotalMarkingReduction.jL X W) b] := by
  rcases len_le_one_cases f (le_of_eq hf) with h0 | ⟨b, hb, hc, -, rfl⟩
  · omega
  · have hr : b.τ ∉ Set.range ((wJ X W).app _) := fun h => hn (inIm_rz (wJ X W) b hc h)
    exact ⟨b, hb, hc, rfl, hr,
      nfl_map_single (TotalMarkingReduction.jL X W) b hb (jL_nonDeg X W b.τ hb.1 hr) hc⟩

/-- (He) -/
lemma arrow_He {b₀ b₁ : Deg (RigS (SB X W)) q} (f : b₀ ⟶ b₁)
    (hf : (rigLen (SB X W) q).len f ≤ 1) {v₀ v₁ : Deg (RigS (SV X W)) q} (g : v₀ ⟶ v₁)
    (h₀ : (rF).obj v₀ = (sF).obj b₀) (h₁ : (rF).obj v₁ = (sF).obj b₁) (hh : HEq ((rF).map g) ((sF).map f)) :
    InIm iF f := by
  by_contra hn
  rcases Nat.lt_or_ge ((rigLen (SB X W) q).len f) 1 with h | h
  · exact hn (inIm_id (rigLen (SB X W) q) iF (hiobj X W q) f (by omega))
  · obtain ⟨b, hb, hc, rfl, hr, hnf⟩ := gen_off X W q f (by omega) hn
    have e1 := HomwiseAnodyneRigidification.CellData.nf_rigMap_f (f := liftW X W) (q := q) (x := dv v₀) (y := dv v₁) g
    have e2 := nfl_heq (congrArg dv h₀) (congrArg dv h₁) _ _ hh
    have e3 : ((nfF q).map (X := mkO (SV X W) q (dv v₀)) (Y := mkO (SV X W) q (dv v₁)) g).map
        (RigidifiedRightCone.NB.push (liftW X W)) = [nbPush (TotalMarkingReduction.jL X W) b] := e1.symm.trans (e2.trans hnf)
    obtain ⟨c, -, hcb⟩ := List.mem_map.1 (e3 ▸ List.mem_singleton_self _ :
      nbPush (TotalMarkingReduction.jL X W) b ∈ _)
    obtain ⟨hm, hτ, -⟩ := nbPush_inj_τ (g := liftW X W) (g' := TotalMarkingReduction.jL X W) hcb
    obtain ⟨cm, cτ, cF⟩ := c
    obtain ⟨bm, bτ, bF⟩ := b
    change cm = bm at hm
    subst hm
    obtain ⟨a, ha, -⟩ := lw_pb X W _ (eq_of_heq hτ).symm
    exact hr ⟨a, ha⟩

/-- (Hf) -/
lemma arrow_Hf {b₀ b₁ b₀' b₁' : Deg (RigS (SB X W)) q} (f : b₀ ⟶ b₁) (f' : b₀' ⟶ b₁')
    (hf : (rigLen (SB X W) q).len f = 1) (hf' : (rigLen (SB X W) q).len f' = 1)
    (hn : ¬ InIm iF f) (hn' : ¬ InIm iF f') (h₀ : (sF).obj b₀ = (sF).obj b₀')
    (h₁ : (sF).obj b₁ = (sF).obj b₁') (hh : HEq ((sF).map f) ((sF).map f')) :
    b₀ = b₀' ∧ b₁ = b₁' ∧ HEq f f' := by
  obtain ⟨b, hb, hc, rfl, hr, hnf⟩ := gen_off X W q f hf hn
  obtain ⟨b', hb', hc', rfl, hr', hnf'⟩ := gen_off X W q f' hf' hn'
  have e := (hnf.symm.trans (nfl_heq (congrArg dv h₀) (congrArg dv h₁) _ _ hh)).trans hnf'
  have e' := List.head_eq_of_cons_eq e
  obtain ⟨hm, hτ, hF⟩ := nbPush_inj_τ e'
  have hbb : b = b' := by
    obtain ⟨bm, bτ, bF⟩ := b
    obtain ⟨bm', bτ', bF'⟩ := b'
    change bm = bm' at hm
    subst hm
    have := lw_inj X W _ hr (eq_of_heq hτ)
    change bτ = bτ' at this
    subst this
    have hF' := eq_of_heq hF
    change bF = bF' at hF'
    subst hF'
    rfl
  subst hbb
  have hx : dv b₀ = dv b₀' := hc.1.symm.trans hc'.1
  have hy : dv b₁ = dv b₁' := hc.2.symm.trans hc'.2
  refine ⟨congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS (SB X W)) q)) hx,
    congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : Deg (RigS (SB X W)) q)) hy,
    rz_congr rfl hx hy _ _⟩

/-- (Hf') -/
lemma arrow_Hf' {b₀ b₁ : Deg (RigS (SB X W)) q} (f : b₀ ⟶ b₁)
    (hf : (rigLen (SB X W) q).len f = 1) (hn : ¬ InIm iF f) :
    (rigLen (SD X W) q).len ((sF).map f) = 1 := by
  obtain ⟨b, _, hc, rfl, _, hnf⟩ := gen_off X W q f hf hn
  refine (rigLen_eq _).trans ?_
  exact (congrArg List.length hnf).trans rfl

end Arrows

/-- **(G2), input `hpo` of `star_of_graph`: the square of graphs is a pushout.** -/
theorem hpo_graph (q : ℕ) :
    IsPushout (res (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)) _ _ (hj_graph X W q))
      (res (nerveMap (degFun (rigS (wJ X W)) q)) _ _ (Fl_le_rigS (wJ X W) q 1))
      (res (nerveMap (degFun (rigS (liftW X W)) q)) _ _ (Fl_le_rigS (liftW X W) q 1))
      (res (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) _ _ (hs_graph X W q)) :=
  graph_isPushout (rigLen (SA X W) q) (rigLen (SB X W) q) (rigLen (SV X W) q) (rigLen (SD X W) q)
    _ _ _ _ (sq_fun X W q) _ _ _ _ (fun f => rigLen_map (wJ X W) f) (hiobj X W q)
    (fun e he => arrow_Hd X W q e he) (fun f hf _ _ g h₀ h₁ hh => arrow_He X W q f hf g h₀ h₁ hh)
    (fun f f' hf hf' hn hn' h₀ h₁ hh => arrow_Hf X W q f f' hf hf' hn hn' h₀ h₁ hh)
    (fun f hf hn => arrow_Hf' X W q f hf hn)

end StableAdams.GammaSpaceHomotopyTheory.RigidificationGraphPushout
