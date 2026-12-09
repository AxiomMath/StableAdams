module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapLocalization
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyFiberPairing
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.FiberMapNatTrans
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.ArithmeticFracture
  StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open scoped Topology

/-!
# The literal `𝒫_p` criterion for pairings of fibre maps (families of squares with a shared source)

A family of strict squares `q → q' r` (`r : ι`, any index type, the empty family included) of pointed Kan complexes
with a common source arrow `q : K → L`:

* `PMmapV_squareG`, `PM'mapV_squareG`: vertex-general strict squares of the `P_M`, `P_{M'}` maps;
* **`weq_hofibPair_PU_iff_PO`**: given weak `cmpNM`, `cmpMM`, `cmpMO` at the source corners and at every target corner,
  and base points `y₀ ∈ 𝒫_p L`, `z₀ ∈ P_{M'} L` with `cmpNM y₀ = cmpMM z₀`, the pairing of the fibre maps of the
  literal `PUMap` squares is weak iff the pairing of the fixed-localization fracture-pullback fibre maps is
  (`weq_hofibPair_cube_iff` along the comparison legs, with the actual naturality `cmpNM_naturalV`,
  `cmpMM_naturalV`, `cmpMO_naturalV`).
-/

noncomputable section

universe u v

namespace StableAdams.ArithmeticFractureSquare.ModP

section Squares

variable (p : ℕ) [hp : Fact p.Prime]
  {K L K' L' : SSet.{u}} [KanComplex K] [KanComplex L] [KanComplex K'] [KanComplex L']
  [KanComplex (completion p K)] [KanComplex (completion p L)] [KanComplex (completion p K')]
  [KanComplex (completion p L')] (q : K ⟶ L) (q' : K' ⟶ L') (bE : K ⟶ K') (bB : L ⟶ L')
  (e : q ≫ bB = bE ≫ q') {x : K _⦋0⦌} {y : L _⦋0⦌} {x' : K' _⦋0⦌} {v : L' _⦋0⦌}
  (hq : q.app _ x = y) (hE : bE.app _ x = x') (h1 : q'.app _ x' = v) (h2 : bB.app _ y = v)

include e in
theorem PMmapV_squareG :
    (PMmapV p q' x' h1).comp (PMmapV p bE x hE) = (PMmapV p bB y h2).comp (PMmapV p q x hq) := by
  subst hq hE; exact PMmapV_square p q q' bE bB e x h1 h2

include e in
theorem PM'mapV_squareG :
    (PM'mapV p q' x' h1).comp (PM'mapV p bE x hE) = (PM'mapV p bB y h2).comp (PM'mapV p q x hq) := by
  subst hq hE; exact PM'mapV_square p q q' bE bB e x h1 h2

end Squares

section Family

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type v}
  {K L : SSet.{u}} {K' L' : ι → SSet.{u}} [KanComplex K] [KanComplex L] [∀ r, KanComplex (K' r)]
  [∀ r, KanComplex (L' r)] [KanComplex (completion p K)] [KanComplex (completion p L)]
  [∀ r, KanComplex (completion p (K' r))] [∀ r, KanComplex (completion p (L' r))]
  (q : K ⟶ L) (q' : ∀ r, K' r ⟶ L' r) (bE : ∀ r, K ⟶ K' r) (bB : ∀ r, L ⟶ L' r)
  (e : ∀ r, q ≫ bB r = bE r ≫ q' r) {x : K _⦋0⦌} {y : L _⦋0⦌} {x' : ∀ r, K' r _⦋0⦌} {v : ∀ r, L' r _⦋0⦌}
  (hq : q.app _ x = y) (hE : ∀ r, (bE r).app _ x = x' r) (h1 : ∀ r, (q' r).app _ (x' r) = v r)
  (h2 : ∀ r, (bB r).app _ y = v r)

include e in
/-- **The pairing criterion from the literal `𝒫_p` to the fixed-localization fracture pullback `P_O`.** -/
theorem weq_hofibPair_PU_iff_PO
    (hNK : IsCubicalWeakEquivalence (cmpNM p K x)) (hNL : IsCubicalWeakEquivalence (cmpNM p L y))
    (hNK' : ∀ r, IsCubicalWeakEquivalence (cmpNM p (K' r) (x' r)))
    (hNL' : ∀ r, IsCubicalWeakEquivalence (cmpNM p (L' r) (v r)))
    (hMK : IsCubicalWeakEquivalence (cmpMM p K x)) (hML : IsCubicalWeakEquivalence (cmpMM p L y))
    (hMK' : ∀ r, IsCubicalWeakEquivalence (cmpMM p (K' r) (x' r)))
    (hML' : ∀ r, IsCubicalWeakEquivalence (cmpMM p (L' r) (v r)))
    (hOK : IsCubicalWeakEquivalence (cmpMO p K x)) (hOL : IsCubicalWeakEquivalence (cmpMO p L y))
    (hOK' : ∀ r, IsCubicalWeakEquivalence (cmpMO p (K' r) (x' r)))
    (hOL' : ∀ r, IsCubicalWeakEquivalence (cmpMO p (L' r) (v r)))
    (y₀ : PUp p L) (z₀ : hoPullback (rM' p L y) (lM' p L y)) (hyz : cmpNM p L y y₀ = cmpMM p L y z₀) :
    IsCubicalWeakEquivalence (hofibPair (f := (PUMap p q).hom) (f' := fun r => (PUMap p (q' r)).hom)
        (fun r => (PUMap p (bE r)).hom) (fun r => (PUMap p (bB r)).hom)
        (fun r => PUMap_square p q (q' r) (bE r) (bB r) (e r))
        (fun r => (rfl : (PUMap p (bB r)).hom y₀ = _))) ↔
      IsCubicalWeakEquivalence (hofibPair (f := fracMapV p q x hq) (f' := fun r => fracMapV p (q' r) (x' r) (h1 r))
        (fun r => fracMapV p (bE r) x (hE r)) (fun r => fracMapV p (bB r) y (h2 r))
        (fun r => fracMapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
        (fun r => (DFunLike.congr_fun (cmpMO_naturalV p (bB r) y (h2 r)) z₀).symm)) := by
  have A := weq_hofibPair_cube_iff (f := (PUMap p q).hom) (f' := fun r => (PUMap p (q' r)).hom)
    (g := PMmapV p q x hq) (g' := fun r => PMmapV p (q' r) (x' r) (h1 r))
    (fun r => (PUMap p (bE r)).hom) (fun r => (PUMap p (bB r)).hom)
    (fun r => PUMap_square p q (q' r) (bE r) (bB r) (e r))
    (fun r => PMmapV p (bE r) x (hE r)) (fun r => PMmapV p (bB r) y (h2 r))
    (fun r => PMmapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
    (cmpNM p K x) (cmpNM p L y) (cmpNM_naturalV p q x hq).symm
    (fun r => cmpNM p (K' r) (x' r)) (fun r => cmpNM p (L' r) (v r))
    (fun r => (cmpNM_naturalV p (q' r) (x' r) (h1 r)).symm)
    (fun r => cmpNM_naturalV p (bE r) x (hE r)) (fun r => cmpNM_naturalV p (bB r) y (h2 r))
    (y₀ := y₀) (fun r => rfl)
    (fun r => (DFunLike.congr_fun (cmpNM_naturalV p (bB r) y (h2 r)) y₀).symm) rfl (fun r => rfl)
    hNK hNL hNK' hNL'
  have B := weq_hofibPair_cube_iff (f := PM'mapV p q x hq) (f' := fun r => PM'mapV p (q' r) (x' r) (h1 r))
    (g := PMmapV p q x hq) (g' := fun r => PMmapV p (q' r) (x' r) (h1 r))
    (fun r => PM'mapV p (bE r) x (hE r)) (fun r => PM'mapV p (bB r) y (h2 r))
    (fun r => PM'mapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
    (fun r => PMmapV p (bE r) x (hE r)) (fun r => PMmapV p (bB r) y (h2 r))
    (fun r => PMmapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
    (cmpMM p K x) (cmpMM p L y) (cmpMM_naturalV p q x hq).symm
    (fun r => cmpMM p (K' r) (x' r)) (fun r => cmpMM p (L' r) (v r))
    (fun r => (cmpMM_naturalV p (q' r) (x' r) (h1 r)).symm)
    (fun r => cmpMM_naturalV p (bE r) x (hE r)) (fun r => cmpMM_naturalV p (bB r) y (h2 r))
    (y₀ := z₀) (fun r => rfl)
    (fun r => (DFunLike.congr_fun (cmpMM_naturalV p (bB r) y (h2 r)) z₀).symm) rfl (fun r => rfl)
    hMK hML hMK' hML'
  have C := weq_hofibPair_cube_iff (f := PM'mapV p q x hq) (f' := fun r => PM'mapV p (q' r) (x' r) (h1 r))
    (g := fracMapV p q x hq) (g' := fun r => fracMapV p (q' r) (x' r) (h1 r))
    (fun r => PM'mapV p (bE r) x (hE r)) (fun r => PM'mapV p (bB r) y (h2 r))
    (fun r => PM'mapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
    (fun r => fracMapV p (bE r) x (hE r)) (fun r => fracMapV p (bB r) y (h2 r))
    (fun r => fracMapV_squareG p q (q' r) (bE r) (bB r) (e r) hq (hE r) (h1 r) (h2 r))
    (cmpMO p K x) (cmpMO p L y) (cmpMO_naturalV p q x hq).symm
    (fun r => cmpMO p (K' r) (x' r)) (fun r => cmpMO p (L' r) (v r))
    (fun r => (cmpMO_naturalV p (q' r) (x' r) (h1 r)).symm)
    (fun r => cmpMO_naturalV p (bE r) x (hE r)) (fun r => cmpMO_naturalV p (bB r) y (h2 r))
    (y₀ := z₀) (fun r => rfl)
    (fun r => (DFunLike.congr_fun (cmpMO_naturalV p (bB r) y (h2 r)) z₀).symm) rfl (fun r => rfl)
    hOK hOL hOK' hOL'
  have hyz' : ∀ r, cmpNM p (L' r) (v r) ((PUMap p (bB r)).hom y₀) =
      cmpMM p (L' r) (v r) (PM'mapV p (bB r) y (h2 r) z₀) := fun r =>
    ((DFunLike.congr_fun (cmpNM_naturalV p (bB r) y (h2 r)) y₀).trans
      (congrArg (PMmapV p (bB r) y (h2 r)) hyz)).trans
      (DFunLike.congr_fun (cmpMM_naturalV p (bB r) y (h2 r)) z₀).symm
  exact A.trans ((weq_hofibPair_congr_pt _ _ _ _ hyz hyz' _).trans (B.symm.trans C))

end Family

section NatPair

variable {ι : Type v} (F G : PtCat.{u} ⥤ PtCat.{u}) (α : F ⟶ G) {X Y : PtCat.{u}} {X' Y' : ι → PtCat.{u}}
  (q : X ⟶ Y) (q' : ∀ r, X' r ⟶ Y' r) (bE : ∀ r, X ⟶ X' r) (bB : ∀ r, Y ⟶ Y' r) (e : ∀ r, q ≫ bB r = bE r ≫ q' r)

/-- The based pairing of the fibre maps of `F` applied to a family of strict squares with a shared source. -/
abbrev hofibPairBase := hofibPair (f := tf (F.map q)) (f' := fun r => tf (F.map (q' r)))
  (fun r => tf (F.map (bE r))) (fun r => tf (F.map (bB r))) (fun r => tf_square F q (q' r) (bE r) (bB r) (e r))
  (fun r => PtHom.map_base (F.map (bB r)))

include e in
/-- **The based pairing criterion along a natural transformation of pointed functors.** -/
theorem weq_hofibPairBase_natTrans_iff (hX : IsCubicalWeakEquivalence (tf (α.app X)))
    (hY : IsCubicalWeakEquivalence (tf (α.app Y))) (hX' : ∀ r, IsCubicalWeakEquivalence (tf (α.app (X' r))))
    (hY' : ∀ r, IsCubicalWeakEquivalence (tf (α.app (Y' r)))) :
    IsCubicalWeakEquivalence (hofibPairBase F q q' bE bB e) ↔
      IsCubicalWeakEquivalence (hofibPairBase G q q' bE bB e) :=
  (weq_hofibPair_cube_iff (fun r => tf (F.map (bE r))) (fun r => tf (F.map (bB r)))
    (fun r => tf_square F q (q' r) (bE r) (bB r) (e r))
    (fun r => tf (G.map (bE r))) (fun r => tf (G.map (bB r)))
    (fun r => tf_square G q (q' r) (bE r) (bB r) (e r))
    (tf (α.app X)) (tf (α.app Y)) (tf_nat F G α q).symm
    (fun r => tf (α.app (X' r))) (fun r => tf (α.app (Y' r))) (fun r => (tf_nat F G α (q' r)).symm)
    (fun r => tf_nat F G α (bE r)) (fun r => tf_nat F G α (bB r))
    (fun r => PtHom.map_base (F.map (bB r))) (fun r => hd_nat F G α (bB r) (PtHom.map_base (F.map (bB r))))
    rfl (fun _ => rfl) hX hY hX' hY').trans
  (weq_hofibPair_congr_pt (fun r => tf (G.map (bE r))) (fun r => tf (G.map (bB r)))
    (fun r => tf_square G q (q' r) (bE r) (bB r) (e r))
    (fun r => hd_nat F G α (bB r) (PtHom.map_base (F.map (bB r))))
    (PtHom.map_base (α.app Y) : tf (α.app Y) (pc (F.obj Y)).base = (pc (G.obj Y)).base)
    (fun r => (PtHom.map_base (α.app (Y' r)) : tf (α.app (Y' r)) (pc (F.obj (Y' r))).base = (pc (G.obj (Y' r))).base))
    (fun r => PtHom.map_base (G.map (bB r))))

end NatPair

section LegsPair

variable (p : ℕ) [hp : Fact p.Prime] {ι : Type} {X Y : PtSp.{u}} {X' Y' : ι → PtSp.{u}}
  (q : PtCat.of X ⟶ PtCat.of Y) (q' : ∀ r, PtCat.of (X' r) ⟶ PtCat.of (Y' r))
  (bE : ∀ r, PtCat.of X ⟶ PtCat.of (X' r)) (bB : ∀ r, PtCat.of Y ⟶ PtCat.of (Y' r))
  (e : ∀ r, q ≫ bB r = bE r ≫ q' r)
  [SimplyConnectedSpace X.carrier] [SimplyConnectedSpace Y.carrier] [∀ r, SimplyConnectedSpace (X' r).carrier]
  [∀ r, SimplyConnectedSpace (Y' r).carrier]
  [T2Space X.carrier] [Topology.CWComplex (Set.univ : Set X.carrier)] [T2Space Y.carrier]
  [Topology.CWComplex (Set.univ : Set Y.carrier)] [∀ r, T2Space (X' r).carrier]
  [∀ r, Topology.CWComplex (Set.univ : Set (X' r).carrier)] [∀ r, T2Space (Y' r).carrier]
  [∀ r, Topology.CWComplex (Set.univ : Set (Y' r).carrier)]
  (hX : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) X.carrier X.base)))
  (hY : ∀ k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) Y.carrier Y.base)))
  (hX' : ∀ r k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) (X' r).carrier (X' r).base)))
  (hY' : ∀ r k, Module.Finite ℤ (Additive (HomotopyGroup (Fin (k + 2)) (Y' r).carrier (Y' r).base)))

include e hX hY hX' hY' in
/-- **The based pairing criterion for `P = pbFunctor p` is that for `L_(p) = lFunctor (SP p)`.** -/
theorem weq_hofibPair_pb_iff_loc :
    IsCubicalWeakEquivalence (hofibPairBase (pbFunctor p) q q' bE bB e) ↔
      IsCubicalWeakEquivalence (hofibPairBase (lFunctor (SP p)) q q' bE bB e) :=
  (weq_hofibPairBase_natTrans_iff _ _ (zzE p) q q' bE bB e (isCubicalWeakEquivalence_counitPt _)
    (isCubicalWeakEquivalence_counitPt _) (fun _ => isCubicalWeakEquivalence_counitPt _)
    (fun _ => isCubicalWeakEquivalence_counitPt _)).symm.trans
  ((weq_hofibPairBase_natTrans_iff _ _ (zzD p) q q' bE bB e (weq_zzD p X hX) (weq_zzD p Y hY)
    (fun r => weq_zzD p (X' r) (hX' r)) (fun r => weq_zzD p (Y' r) (hY' r))).trans
  ((weq_hofibPairBase_natTrans_iff _ _ (zzC p) q q' bE bB e (weq_zzC p X hX) (weq_zzC p Y hY)
    (fun r => weq_zzC p (X' r) (hX' r)) (fun r => weq_zzC p (Y' r) (hY' r))).symm.trans
  (weq_hofibPairBase_natTrans_iff _ _ (zzA p) q q' bE bB e (weq_zzA p X) (weq_zzA p Y)
    (fun r => weq_zzA p (X' r)) (fun r => weq_zzA p (Y' r)))))

attribute [local instance] ptCatTop

include e hX hY hX' hY' in
/-- **The pairing criterion of the literal `𝒫_p` is that of the strict localization `L_(p)`.** For a family of strict
squares with a shared source, of pointed simply connected Hausdorff CW spaces with finitely generated `π_{k+2}`, the
pairing of the fibre maps of the literal `PUMap (Sing -)` squares over the unit point is weak iff the based pairing of
the fibre maps of `lFunctor (SP p)` is. No comparison weakness is assumed. -/
theorem weq_hofibPair_PU_sing_iff_loc :
    IsCubicalWeakEquivalence (hofibPair (f := (PUMap p (sg q)).hom) (f' := fun r => (PUMap p (sg (q' r))).hom)
        (fun r => (PUMap p (sg (bE r))).hom) (fun r => (PUMap p (sg (bB r))).hom)
        (fun r => PUMap_square p _ _ _ _ (sg_square q (q' r) (bE r) (bB r) (e r)))
        (fun r => (rfl : (PUMap p (sg (bB r))).hom
          ((thetaPU p (singX (PtCat.of Y))).hom (realPt (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))) = _))) ↔
      IsCubicalWeakEquivalence (hofibPairBase (lFunctor (SP p)) q q' bE bB e) := by
  have := kan_completion_SX p (PtCat.of X); have := kan_completion_SX p (PtCat.of Y)
  have : ∀ r, KanComplex (completion p (singX (PtCat.of (X' r)))) := fun r => kan_completion_SX p _
  have : ∀ r, KanComplex (completion p (singX (PtCat.of (Y' r)))) := fun r => kan_completion_SX p _
  obtain ⟨nX, mX, oX⟩ := weq_cmps_ptCat p hX
  obtain ⟨nY, mY, oY⟩ := weq_cmps_ptCat p hY
  have hX'c := fun r => weq_cmps_ptCat p (hX' r)
  have hY'c := fun r => weq_cmps_ptCat p (hY' r)
  obtain ⟨z₀, hz₀⟩ : ∃ z, z = thetaM' p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y))
      (realPt (singX (PtCat.of Y)) (sx₀ (PtCat.of Y))) := ⟨_, rfl⟩
  have hyz : cmpNM p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y))
      ((thetaPU p (singX (PtCat.of Y))).hom (realPt (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))) =
      cmpMM p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)) z₀ := by
    rw [hz₀]
    exact DFunLike.congr_fun (cmpNM_theta_eq_cmpMM_theta p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))
      (realPt (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))
  have S1 := weq_hofibPair_PU_iff_PO p (sg q) (fun r => sg (q' r)) (fun r => sg (bE r)) (fun r => sg (bB r))
    (fun r => sg_square q (q' r) (bE r) (bB r) (e r)) (sg_vertex q) (fun r => sg_vertex (bE r))
    (fun r => sg_vertex (q' r)) (fun r => sg_vertex (bB r)) nX nY (fun r => (hX'c r).1) (fun r => (hY'c r).1)
    mX mY (fun r => (hX'c r).2.1) (fun r => (hY'c r).2.1) oX oY (fun r => (hX'c r).2.2) (fun r => (hY'c r).2.2)
    _ z₀ hyz
  have hθ : cmpMO p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)) z₀ = (pbObj p (PtCat.of Y)).base := by
    rw [hz₀]
    exact DFunLike.congr_fun (cmpMO_theta p (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))
      (realPt (singX (PtCat.of Y)) (sx₀ (PtCat.of Y)))
  have hθ' : ∀ r, cmpMO p (singX (PtCat.of (Y' r))) (sx₀ (PtCat.of (Y' r)))
      (PM'mapV p (sg (bB r)) (sx₀ (PtCat.of Y)) (sg_vertex (bB r)) z₀) = (pbObj p (PtCat.of (Y' r))).base := fun r =>
    ((DFunLike.congr_fun (cmpMO_naturalV p (sg (bB r)) (sx₀ (PtCat.of Y)) (sg_vertex (bB r))) z₀).trans
      (congrArg (fracMapV p (sg (bB r)) (sx₀ (PtCat.of Y)) (sg_vertex (bB r))) hθ)).trans
      (PtHom.map_base ((pbFunctor p).map (bB r)))
  have S2 := weq_hofibPair_congr_pt (f := tf ((pbFunctor p).map q)) (f' := fun r => tf ((pbFunctor p).map (q' r)))
    (fun r => tf ((pbFunctor p).map (bE r))) (fun r => tf ((pbFunctor p).map (bB r)))
    (fun r => tf_square _ q (q' r) (bE r) (bB r) (e r))
    (fun r => (DFunLike.congr_fun (cmpMO_naturalV p (sg (bB r)) (sx₀ (PtCat.of Y)) (sg_vertex (bB r))) z₀).symm)
    hθ hθ' (fun r => PtHom.map_base ((pbFunctor p).map (bB r)))
  have S3 := weq_hofibPair_pb_iff_loc p q q' bE bB e hX hY hX' hY'
  have H1 : fracMapV p (sg q) (sx₀ (PtCat.of X)) (sg_vertex q) = tf ((pbFunctor p).map q) := rfl
  have H2 : ∀ r, fracMapV p (sg (bB r)) (sx₀ (PtCat.of Y)) (sg_vertex (bB r)) = tf ((pbFunctor p).map (bB r)) :=
    fun _ => rfl
  have H3 : ∀ r, fracMapV p (sg (q' r)) (sx₀ (PtCat.of (X' r))) (sg_vertex (q' r)) =
      tf ((pbFunctor p).map (q' r)) := fun _ => rfl
  have H4 : ∀ r, fracMapV p (sg (bE r)) (sx₀ (PtCat.of X)) (sg_vertex (bE r)) = tf ((pbFunctor p).map (bE r)) :=
    fun _ => rfl
  exact S1.trans ((weq_hofibPair_congr_maps _ _ _ _ H1 H3 H4 H2 _ _).trans (S2.trans S3))

end LegsPair

end StableAdams.ArithmeticFractureSquare.ModP
