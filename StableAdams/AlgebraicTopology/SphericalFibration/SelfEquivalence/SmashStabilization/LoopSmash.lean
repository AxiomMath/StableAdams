module

import all Mathlib.AlgebraicTopology.SingularSet
import all TauCeti.Topology.Homotopy.GenLoop.Map
public import StableAdams.AlgebraicTopology.Localization.Sphere.Spectrum.RepresentabilityAdditive
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreeScalar
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.DegreeScalarOfNatural
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev A := RV (X p) (m+1)
private abbrev a := rpt (X p) (m+1)

private def pairPoint (v : A p m) (w : A p 0) : A p (m+1) :=
  (eP (X p) m 0).symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair v w))

private theorem pair_base {v : A p m} {w : A p 0} (h : v = a p m ∨ w = a p 0) :
    pairPoint p m v w = a p (m+1) := by
  apply (eP (X p) m 0).injective
  rw [pairPoint, Homeomorph.apply_symm_apply, eP_rpt]
  exact Quot.sound ⟨h, Or.inl rfl⟩

/-- The cubical external smash with a rank-one 2-loop, in the actual next May realization. -/
def originalMayPositiveSmashLoop {d : ℕ}
    (v : Ω^ (Fin d) (A p m) (a p m)) (w : Ω^ (Fin 2) (A p 0) (a p 0)) :
    Ω^ (Fin (d+2)) (A p (m+1)) (a p (m+1)) := by
  let l (z : Cube (d+2)) := v (fun i => z (Fin.castAdd 2 i))
  let r (z : Cube (d+2)) := w (fun i => z (Fin.natAdd d i))
  refine ⟨⟨fun z => pairPoint p m (l z) (r z), ?_⟩, ?_⟩
  · have hl : Continuous l := v.1.continuous.comp (continuous_pi fun i => continuous_apply _)
    have hr : Continuous r := w.1.continuous.comp (continuous_pi fun i => continuous_apply _)
    apply (eP (X p) m 0).symm.continuous.comp
    apply StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp
    let Z := ULift.{1} (Cube (d+2))
    have hk : Continuous (fun z : Z => kpair (l z.down) (r z.down)) :=
      StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := A p m × A p 0) (fun z : Z => (l z.down, r z.down)) ((hl.comp continuous_uliftDown).prodMk (hr.comp continuous_uliftDown))
    exact hk.comp continuous_uliftUp
  · intro z hz
    have split := (Fin.append_castAdd_natAdd (f := z) (m := d) (n := 2))
    have hb := (append_mem_cubeBoundary_iff (fun i => z (Fin.castAdd 2 i))
      (fun i => z (Fin.natAdd d i))).mp (split.symm ▸ hz)
    apply pair_base
    rcases hb with h | h
    · exact Or.inl (v.2 _ h)
    · exact Or.inr (w.2 _ h)

theorem originalMayPositiveSmashLoop_append {d : ℕ}
    (v : Ω^ (Fin d) (A p m) (a p m)) (w : Ω^ (Fin 2) (A p 0) (a p 0))
    (s : Cube d) (t : Cube 2) :
    originalMayPositiveSmashLoop p m v w (Fin.append s t) =
      (eP (X p) m 0).symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (v s) (w t))) := by
  change pairPoint p m (v _) (w _) = _
  simp only [Fin.append_left, Fin.append_right]
  rfl

theorem originalMayPositiveSmashLoop_natural {d : ℕ} (f : PtMapSet (a p m) (a p m))
    (v : Ω^ (Fin d) (A p m) (a p m)) (w : Ω^ (Fin 2) (A p 0) (a p 0)) :
    originalMayPositiveSmashLoop p m (StableAdams.CubicalRelativeHomotopy.GenLoop.map f.1 f.2 v) w =
      StableAdams.CubicalRelativeHomotopy.GenLoop.map (originalMayPositiveSmashEndMap p m f).1
        (originalMayPositiveSmashEndMap p m f).2 (originalMayPositiveSmashLoop p m v w) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro z
  let e := eP (X p) m 0
  let v₀ := v (fun i => z (Fin.castAdd 2 i))
  let w₀ := w (fun i => z (Fin.natAdd d i))
  change e.symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair (f.1 v₀) w₀)) =
    e.symm (smC f.1 (ContinuousMap.id _) f.2 (show ContinuousMap.id _ (a p 0) = _ from rfl)
      (e (e.symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair v₀ w₀)))))
  rw [Homeomorph.apply_symm_apply]
  rfl

private theorem smashLoop_rel {d : ℕ} {v v' : Ω^ (Fin d) (A p m) (a p m)}
    (w : Ω^ (Fin 2) (A p 0) (a p 0)) (h : GenLoop.Homotopic v v') :
    GenLoop.Homotopic (originalMayPositiveSmashLoop p m v w) (originalMayPositiveSmashLoop p m v' w) := by
  obtain ⟨H⟩ := h
  let L (z : I × Cube (d+2)) := H (z.1, fun i => z.2 (Fin.castAdd 2 i))
  let R (z : I × Cube (d+2)) := w (fun i => z.2 (Fin.natAdd d i))
  refine ⟨{ toFun := fun z => pairPoint p m (L z) (R z)
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · have hl : Continuous L := H.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply _).comp continuous_snd))
    have hr : Continuous R := w.1.continuous.comp (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    apply (eP (X p) m 0).symm.continuous.comp
    apply StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp
    let Z := ULift.{1} (I × Cube (d+2))
    have hk := StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := A p m × A p 0) (fun z : Z => (L z.down, R z.down))
      ((hl.comp continuous_uliftDown).prodMk (hr.comp continuous_uliftDown))
    exact hk.comp continuous_uliftUp
  · intro z
    exact congrArg (fun v₀ => pairPoint p m v₀ (R (0,z))) (H.apply_zero _)
  · intro z
    exact congrArg (fun v₀ => pairPoint p m v₀ (R (1,z))) (H.apply_one _)
  · intro t z hz
    change pairPoint p m (L (t,z)) (R (t,z)) = _
    rw [(originalMayPositiveSmashLoop p m v w).2 z hz]
    have split := Fin.append_castAdd_natAdd (f := z) (m := d) (n := 2)
    rcases (append_mem_cubeBoundary_iff _ _).mp (split.symm ▸ hz) with hl | hr
    · exact pair_base p m (Or.inl ((H.eq_fst t hl).trans (v.2 _ hl)))
    · exact pair_base p m (Or.inr (w.2 _ hr))

theorem originalMayPositiveSmashLoop_transAt {d : ℕ} (i : Fin d) (v v' : Ω^ (Fin d) (A p m) (a p m))
    (w : Ω^ (Fin 2) (A p 0) (a p 0)) :
    originalMayPositiveSmashLoop p m (GenLoop.transAt i v v') w =
      GenLoop.transAt (Fin.castAdd 2 i) (originalMayPositiveSmashLoop p m v w)
        (originalMayPositiveSmashLoop p m v' w) := by
  refine GenLoop.ext _ _ fun z => ?_
  change pairPoint p m (GenLoop.transAt i v v' (fun j => z (Fin.castAdd 2 j))) _ = _
  rw [transAt_apply, transAt_apply]
  have hl (b : I) : (fun j => Function.update z (Fin.castAdd 2 i) b (Fin.castAdd 2 j)) =
      Function.update (fun j => z (Fin.castAdd 2 j)) i b :=
    Function.update_comp_eq_of_injective z (Fin.castAdd_injective d 2) i b
  have hr (b : I) : (fun j => Function.update z (Fin.castAdd 2 i) b (Fin.natAdd d j)) =
      fun j => z (Fin.natAdd d j) := by
    funext j
    apply Function.update_of_ne
    intro h
    have he := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at he
    omega
  split_ifs
  · change _ = pairPoint p m (v _) (w _)
    rw [hl, hr]
  · change _ = pairPoint p m (v' _) (w _)
    rw [hl, hr]

def originalMayPositiveSmashPi {d : ℕ} [NeZero d] (w : Ω^ (Fin 2) (A p 0) (a p 0)) :
    HomotopyGroup (Fin d) (A p m) (a p m) →* HomotopyGroup (Fin (d+2)) (A p (m+1)) (a p (m+1)) :=
  MonoidHom.mk' (Quotient.map (fun v => originalMayPositiveSmashLoop p m v w) (fun _ _ => smashLoop_rel p m w))
    (by
      rintro ⟨v⟩ ⟨v'⟩
      change Quotient.map (fun v => originalMayPositiveSmashLoop p m v w) _ (hcls v * hcls v') = hcls _ * hcls _
      rw [hcls_mul (0 : Fin d)]
      refine Eq.trans ?_ (hcls_mul (Fin.castAdd 2 (0 : Fin d)) _ _).symm
      exact congrArg hcls (originalMayPositiveSmashLoop_transAt p m 0 v' v w))

open StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

/-- The actual right smash commutes with every endomorphism on bottom homotopy. -/
theorem originalMayPositiveSmashPi_natural (w : Ω^ (Fin 2) (A p 0) (a p 0))
    (f : PtMapSet (a p m) (a p m)) (x : Additive (HomotopyGroup (Fin (2*m+2)) (A p m) (a p m))) :
    (originalMayPositiveSmashPi p m w).toAdditive (piEnd f x) =
      piEnd (originalMayPositiveSmashEndMap p m f) ((originalMayPositiveSmashPi p m w).toAdditive x) := by
  obtain ⟨v, hv⟩ := Quotient.exists_rep x.toMul
  change Additive.ofMul (hcls v) = x at hv
  subst x
  exact congrArg hcls (originalMayPositiveSmashLoop_natural p m f v w)

/-- Nonvanishing of one cubical right smash suffices to normalize every endomorphism degree. -/
theorem originalMayPositiveSmashScalar_eq_self_of_nonzero (w : Ω^ (Fin 2) (A p 0) (a p 0))
    (h : (originalMayPositiveSmashPi p m (d := 2*m+2) w).toAdditive ≠ 0) (r : StableAdams.ArithmeticFractureSquare.PLocal.R p) :
    originalMayPositiveSmashScalar p m r = r :=
  originalMayPositiveSmashScalar_eq_self_of_natural p m _ h (originalMayPositiveSmashPi_natural p m w) r

end StableAdams.SectionedFibrationClassification.CBar
