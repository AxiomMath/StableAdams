module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.InfiniteFrame
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.LevelTransport.Continuous
import Mathlib.Tactic.Basify
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rotation
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the frame push on compact families

Framed objects of `𝒯` carry the colimit topology of `F∞`, assembled over all ranks:
`FSig = Σ m, F∞(m)`.

* **`sigma_eq_cast`**, **`continuous_sigma_of`**: a map into a sigma space with a continuous index is continuous
  as soon as it is continuous on every fibre of the index;
* **`continuous_vFS`**: the value matrix of a framed point depends continuously on it;
* **`bdd_finf`**, **`bdd_fsig`**: a compact family of points of `F∞` (of `FSig`) has uniformly bounded support. This is
  the stage lift `exists_liftF_of_compact`;
* **`continuous_finfOf_bdd`**: a continuous family of value isometries with uniformly bounded support is a continuous
  family in `F∞(M)`. It factors through one finite frame stage;
* **`pushS`**: the push of a framed point along an arrow of `𝒯`, on `FSig`; **`pushD`** is the push
  on composable pairs (`PushDom`), and **`continuous_pushD_comp`**: on every compact family of
  composable pairs, the push is continuous (into the colimit topology).
-/

noncomputable section

open Finset Matrix Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Maps into sigma spaces -/

theorem sigma_eq_cast {Y : ℕ → Type*} (p : Σ i, Y i) {i : ℕ} (h : p.1 = i) : (⟨i, h ▸ p.2⟩ : Σ i, Y i) = p := by
  subst h; rfl

/-- **A map into a sigma space is continuous if its index is continuous and it is continuous on each fibre.** -/
theorem continuous_sigma_of {X : Type*} [TopologicalSpace X] {Y : ℕ → Type*} [∀ i, TopologicalSpace (Y i)]
    (f : X → Σ i, Y i) (h1 : Continuous fun x => (f x).1)
    (h2 : ∀ i, Continuous fun x : {x // (f x).1 = i} => (x.2 ▸ (f x.1).2 : Y i)) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hO : IsOpen {y | (f y).1 = (f x).1} := (isOpen_discrete {(f x).1}).preimage h1
  have hc : ContinuousOn f {y | (f y).1 = (f x).1} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h3 := (continuous_sigmaMk (σ := Y) (i := (f x).1)).comp (h2 (f x).1)
    refine h3.congr fun y => ?_
    exact sigma_eq_cast (f y.1) y.2
  exact hc.continuousAt (hO.mem_nhds rfl)

/-! ### Values of framed points -/

/-- Framed points of all ranks. -/
abbrev FSig : Type := Σ m, Finf m

theorem continuous_finf_val (m : ℕ) : Continuous fun V : Finf m => V.1 :=
  Union.continuous_of_stg _ fun N => continuous_padF m N

theorem continuous_vF (m : ℕ) : Continuous (vF m) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [vF]
  split_ifs
  · exact (continuous_apply _).comp (continuous_apply i)
  · exact continuous_const

/-- **The value matrix of a framed point is continuous.** -/
theorem continuous_vFS : Continuous fun p : FSig => vF p.1 p.2.1 :=
  continuous_sigma fun m => (continuous_vF m).comp (continuous_finf_val m)

theorem vF_cast {m m' : ℕ} (h : m = m') (V : Finf m) : vF m' (h ▸ V).1 = vF m V.1 := by subst h; rfl

/-! ### Uniform bounds on compact families -/

theorem bdd_finf {S : Type*} [TopologicalSpace S] [CompactSpace S] {m : ℕ} (g : C(S, Finf m)) :
    ∃ R, ∀ s, RS R m (vF m (g s).1) := by
  obtain ⟨N, h, hh⟩ := exists_liftF_of_compact g
  exact ⟨N, fun s => by rw [← hh s]; exact vF_padF (h s)⟩

theorem bdd_fsig {S : Type*} [TopologicalSpace S] [CompactSpace S] (g : C(S, FSig)) :
    ∃ R, ∀ s, RS R (g s).1 (vF (g s).1 (g s).2.1) := by
  have hidx : Continuous fun s => (g s).1 :=
    (continuous_sigma fun i => (continuous_const : Continuous fun _ : Finf i => i)).comp g.continuous
  have hfin : (Set.range fun s => (g s).1).Finite := (isCompact_range hidx).finite_of_discrete
  have hm : ∀ m, ∃ R, ∀ s (_ : (g s).1 = m), RS R (g s).1 (vF (g s).1 (g s).2.1) := by
    intro m
    let Sm := {s | (g s).1 = m}
    have hcl : IsClosed Sm := (isClosed_discrete {m}).preimage hidx
    have : CompactSpace Sm := isCompact_iff_compactSpace.1 hcl.isCompact
    let gm : Sm → Finf m := fun s => s.2 ▸ (g s.1).2
    have hgm : Continuous gm := by
      rw [(Topology.IsEmbedding.sigmaMk (σ := fun m => Finf m) (i := m)).continuous_iff]
      refine (g.continuous.comp continuous_subtype_val).congr fun s => ?_
      exact (sigma_eq_cast (g s.1) s.2).symm
    obtain ⟨R, hR⟩ := bdd_finf ⟨gm, hgm⟩
    refine ⟨R, fun s hs => ?_⟩
    have e := hR ⟨s, hs⟩
    change RS R m (vF m (hs ▸ (g s).2).1) at e
    rw [vF_cast] at e
    exact hs ▸ e
  choose R hR using hm
  refine ⟨hfin.toFinset.sup R, fun s => ?_⟩
  exact RS_mono (hR (g s).1 s rfl) (Finset.le_sup (f := R) (hfin.mem_toFinset.2 ⟨s, rfl⟩)) le_rfl

/-! ### Continuity into `F∞` -/

theorem padF_ofVal {R M : ℕ} {W : ℕ → ℕ → ℂ} (hW : RS R M W) (X : Frame M R)
    (hX : X.1 = Matrix.of fun (i : Fin R) (a : Fin M) => W i a) : padF M R X = unvF M W := by
  funext i a
  simp only [padF, unvF, hX, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hW i a (Or.inl (by omega))).symm

/-- **A bounded continuous family of value isometries is continuous in `F∞(M)`.** -/
theorem continuous_finfOf_bdd {X : Type*} [TopologicalSpace X] {M B : ℕ} {W : X → ℕ → ℕ → ℂ} (hW : Continuous W)
    (hB : ∀ x, RS B M (W x)) (hiso : ∀ x, mmV B (ctV (W x)) (W x) = idV M) :
    Continuous fun x => finfOf (W x) (hB x) (hiso x) := by
  have hX : ∀ x, (Matrix.of fun (i : Fin B) (a : Fin M) => W x i a) ∈ Frame M B := fun x => by
    obtain ⟨N, Y, hY⟩ := finf_mem (hB x) (hiso x)
    change (Matrix.of fun (i : Fin B) (a : Fin M) => W x i a)ᴴ * (Matrix.of fun (i : Fin B) (a : Fin M) => W x i a)
      = (1 : Matrix (Fin M) (Fin M) ℂ)
    ext a b
    have e := congrFun (congrFun (hiso x) a) b
    simp only [mmV, ctV, idV] at e
    rw [← Fin.sum_univ_eq_sum_range (fun i => star (W x i a) * W x i b)] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [e]
    simp [a.2, Fin.ext_iff]
  let fr : X → Frame M B := fun x => ⟨_, hX x⟩
  have hfr : Continuous fr := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_matrix fun i a => ?_
    exact (continuous_apply (a : ℕ)).comp ((continuous_apply (i : ℕ)).comp hW)
  refine ((Union.continuous_stg (padF M) B).comp hfr).congr fun x => ?_
  exact Subtype.ext (padF_ofVal (hB x) (fr x) rfl)

/-! ### The push on `FSig` -/

/-- **The push of a framed point along an arrow of `𝒯`.** -/
def pushS (f : SMor) (hf : f.β = idV f.n) (V : FSig) (hV : V.1 = f.m) : FSig :=
  ⟨f.M, framePushF f hf (hV ▸ V.2)⟩

theorem vF_pushS (f : SMor) (hf : f.β = idV f.n) (V : FSig) (hV : V.1 = f.m) :
    vF (pushS f hf V hV).1 (pushS f hf V hV).2.1 = framePush f (vF V.1 V.2.1) := by
  change vF f.M (framePushF f hf (hV ▸ V.2)).1 = _
  rw [vF_framePushF, vF_cast]

/-- Composable pairs of an arrow of `𝒯` and a framed point at its source. -/
abbrev PushDom : Type := {p : TelArrSub × FSig // p.2.1 = p.1.1.m}

/-- The push on composable pairs. -/
def pushD (p : PushDom) : FSig := pushS p.1.1.1 p.1.1.2 p.1.2 p.2

theorem continuous_shV_fam {X : Type} [TopologicalSpace X] {c : X → ℕ} {V : X → ℕ → ℕ → ℂ} (hc : Continuous c)
    (hV : Continuous V) : Continuous fun x => shV (c x) (V x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h' : Continuous fun y => shV (c x) (V y) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [shV]
    split_ifs
    · exact continuous_entry hV _ _
    · exact continuous_const
  exact h'.continuousAt.congr ((eventually_eq_of_continuous_nat hc x).mono fun y hy => by dsimp only; rw [hy])

/-- **The value of the push is continuous on composable pairs.** -/
theorem continuous_pushVal : Continuous fun p : PushDom => framePush p.1.1.1 (vF p.1.2.1 p.1.2.2.1) := by
  have hf : Continuous fun p : PushDom => p.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hV : Continuous fun p : PushDom => vF p.1.2.1 p.1.2.2.1 :=
    continuous_vFS.comp (continuous_snd.comp continuous_subtype_val)
  unfold framePush
  refine (continuous_mmV_fam (cont_m.comp hf) (continuous_shV_fam ((cont_N.comp hf).sub (cont_n.comp hf)) hV)
    (continuous_ctV_fam (cont_α.comp hf))).add (continuous_mmV_fam (cont_N.comp hf) ?_
    (continuous_ctV_fam (cont_φ.comp hf)))
  exact (continuous_of_discreteTopology (f := fun q : ℕ × ℕ => eW q.1 q.2)).comp
    ((cont_n.comp hf).prodMk (cont_N.comp hf))

/-- **On every compact family, the push is continuous into the colimit topology.** -/
theorem continuous_pushD_comp {S : Type*} [TopologicalSpace S] [CompactSpace S] (g : C(S, PushDom)) :
    Continuous fun s => pushD (g s) := by
  have hf : Continuous fun s => (g s).1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp g.continuous))
  obtain ⟨R, hR⟩ := bdd_fsig ⟨fun s => (g s).1.2, continuous_snd.comp (continuous_subtype_val.comp g.continuous)⟩
  have hNfin : (Set.range fun s => (g s).1.1.1.N).Finite :=
    (isCompact_range (cont_N.comp hf)).finite_of_discrete
  obtain ⟨Nb, hNb⟩ := hNfin.bddAbove
  have hNle : ∀ s, (g s).1.1.1.N ≤ Nb := fun s => hNb ⟨s, rfl⟩
  let B := Nb + R
  have hW : Continuous fun s => framePush (g s).1.1.1 (vF (g s).1.2.1 (g s).1.2.2.1) :=
    continuous_pushVal.comp g.continuous
  have hsupp : ∀ s, RS (B) (g s).1.1.1.M (framePush (g s).1.1.1 (vF (g s).1.2.1 (g s).1.2.2.1)) := fun s => by
    have hm : (g s).1.2.1 = (g s).1.1.1.m := (g s).2
    have hRs : RS R (g s).1.1.1.m (vF (g s).1.2.1 (g s).1.2.2.1) := hm ▸ hR s
    have h1 := hNle s
    refine RS_add (RS_mmV (fun k l hk => RS_shV hRs k l (Or.inl (by omega))) (colS (RS_ctV (g s).1.1.1.sα))) ?_
    exact RS_mmV (fun k l hk => RS_eW _ _ k l (Or.inl (by omega))) (colS (RS_ctV (g s).1.1.1.sφ))
  refine continuous_sigma_of _ ((cont_M.comp hf).congr fun s => rfl) fun M => ?_
  have hisoG : ∀ s, mmV B (ctV (framePush (g s).1.1.1 (vF (g s).1.2.1 (g s).1.2.2.1)))
      (framePush (g s).1.1.1 (vF (g s).1.2.1 (g s).1.2.2.1)) = idV (g s).1.1.1.M := fun s => by
    have hm : (g s).1.2.1 = (g s).1.1.1.m := (g s).2
    obtain ⟨R', hR', hiso'⟩ := finf_val (g s).1.2.1 (g s).1.2.2
    have hRs : RS R (g s).1.2.1 (vF (g s).1.2.1 (g s).1.2.2.1) := hR s
    have hisoR : mmV R (ctV (vF (g s).1.2.1 (g s).1.2.2.1)) (vF (g s).1.2.1 (g s).1.2.2.1) =
        idV (g s).1.2.1 := by
      rw [mmV_size_le' (S := R + R') (Nat.le_add_right R R') (fun k l hk => rowS hRs k l hk)]
      rw [mmV_size_le' (S := R + R') (Nat.le_add_left R' R) (fun k l hk => rowS hR' k l hk)] at hiso'
      exact hiso'
    have hR'' : RS R (g s).1.1.1.m (vF (g s).1.2.1 (g s).1.2.2.1) := hm ▸ hRs
    have hiso'' : mmV R (ctV (vF (g s).1.2.1 (g s).1.2.2.1)) (vF (g s).1.2.1 (g s).1.2.2.1) =
        idV (g s).1.1.1.m := hm ▸ hisoR
    have e := framePush_iso (g s).1.1.1 (g s).1.1.2 hR'' hiso''
    have hs := hsupp s
    have hle := hNle s
    have hnN := telArr_nN (g s).1.1.1 (g s).1.1.2
    have hs' : RS ((g s).1.1.1.N - (g s).1.1.1.n + R) (g s).1.1.1.M
        (framePush (g s).1.1.1 (vF (g s).1.2.1 (g s).1.2.2.1)) := by
      refine RS_add (RS_mmV (fun k l hk => RS_shV hR'' k l (Or.inl hk)) (colS (RS_ctV (g s).1.1.1.sα))) ?_
      exact RS_mmV (fun k l hk => RS_eW _ _ k l (Or.inl (by omega))) (colS (RS_ctV (g s).1.1.1.sφ))
    rwa [mmV_size_le' (S := B) (by omega) (fun k l hk => rowS hs' k l hk)] at e
  have hiso : ∀ x : {s // (pushD (g s)).1 = M},
      mmV B (ctV (framePush (g x.1).1.1.1 (vF (g x.1).1.2.1 (g x.1).1.2.2.1)))
        (framePush (g x.1).1.1.1 (vF (g x.1).1.2.1 (g x.1).1.2.2.1)) = idV M := fun x => by
    have e := hisoG x.1
    have hM : (g x.1).1.1.1.M = M := x.2
    rwa [hM] at e
  have hsuppM : ∀ x : {s // (pushD (g s)).1 = M},
      RS B M (framePush (g x.1).1.1.1 (vF (g x.1).1.2.1 (g x.1).1.2.2.1)) := fun x => by
    have e := hsupp x.1
    have hM : (g x.1).1.1.1.M = M := x.2
    rwa [hM] at e
  refine (continuous_finfOf_bdd (hW.comp continuous_subtype_val) hsuppM hiso).congr fun x => ?_
  apply finf_ext
  refine (vF_unvF (hsuppM x)).trans ?_
  rw [vF_cast]
  exact (vF_pushS _ _ _ _).symm

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
