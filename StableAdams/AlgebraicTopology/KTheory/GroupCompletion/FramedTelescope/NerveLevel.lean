module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Category
public import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
public import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The levels of `𝒯fr` over `𝒯`

A composable string of `𝒯fr` is a composable string of `𝒯` together with a frame at its source: every other frame
is pushed along the string.

* **`frLift F V`**: the framed string of a string `F` of `𝒯` and a frame `V` at its source;
* **`forget_frLift`**: forgetting the frames of `frLift F V` returns `F`;
* **`frLift_forget`**: every framed string is `frLift` of its underlying string and its source frame.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification Simplicial StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.HomologicalFibre

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

instance frObjCat : Category frCat.Obj := ArrowCat.category frCat.toArrowCat

instance frLevelTop (p : ℕ) : TopologicalSpace (frCat.Level p) := ContArrowCat.instTopologicalSpaceLevel frCat p

instance frLevelUcg (p : ℕ) : UCompactlyGeneratedSpace.{0} (frCat.Level p) :=
  ContArrowCat.instUCompactlyGeneratedSpaceLevel frCat p

/-- The telescope arrow of an arrow of `𝒯`. -/
def tA (g : telCat.Mor) : TelArrSub := ⟨(show telMor from g).1, (show telMor from g).2⟩

section Lift

variable {p : ℕ} (F : telCat.Level p) (V : FSig) (hV : V.1 = (F.obj 0 : ℕ × ℕ).1)

/-- The arrow `F₀ → Fᵢ`. -/
def a0 (i : Fin (p + 1)) : TelArrSub := tA (ContArrowCat.arr F 0 i (Fin.zero_le _))

theorem a0_m (i : Fin (p + 1)) : (a0 F i).1.m = (F.obj 0 : ℕ × ℕ).1 :=
  congrArg Prod.fst (src_arr F (Fin.zero_le i))

theorem a0_MN (i : Fin (p + 1)) : ((a0 F i).1.M, (a0 F i).1.N) = (F.obj i : ℕ × ℕ) :=
  tgt_arr F (Fin.zero_le i)

/-- The arrow `Fᵢ → Fⱼ`. -/
def aij (i j : Fin (p + 1)) (h : i ≤ j) : TelArrSub := tA (ContArrowCat.arr F i j h)

theorem aij_mn (i j : Fin (p + 1)) (h : i ≤ j) : ((aij F i j h).1.m, (aij F i j h).1.n) = (F.obj i : ℕ × ℕ) :=
  src_arr F h

theorem aij_MN (i j : Fin (p + 1)) (h : i ≤ j) : ((aij F i j h).1.M, (aij F i j h).1.N) = (F.obj j : ℕ × ℕ) :=
  tgt_arr F h

include hV in
theorem pd_ok (i : Fin (p + 1)) : V.1 = (a0 F i).1.m := hV.trans (a0_m F i).symm

/-- The push datum `(F₀ → Fᵢ, V)`. -/
def pd (i : Fin (p + 1)) : PushDom := ⟨(a0 F i, V), pd_ok F V hV i⟩

/-- The framed objects of the lift. -/
def lObj (i : Fin (p + 1)) : FrOb := frTgt (pd F V hV i)

theorem q_ok (i j : Fin (p + 1)) (h : i ≤ j) : (pushD (pd F V hV i)).1 = (aij F i j h).1.m :=
  (congrArg Prod.fst (a0_MN F i)).trans (congrArg Prod.fst (aij_mn F i j h)).symm

/-- The framed arrows of the lift. -/
def qij (i j : Fin (p + 1)) (h : i ≤ j) : PushDom :=
  ⟨(aij F i j h, pushD (pd F V hV i)), q_ok F V hV i j h⟩

theorem q_src (i j : Fin (p + 1)) (h : i ≤ j) : frSrc (qij F V hV i j h) = lObj F V hV i :=
  Prod.ext ((congrArg Prod.snd (aij_mn F i j h)).trans (congrArg Prod.snd (a0_MN F i)).symm) rfl

theorem a0_comp (i j : Fin (p + 1)) (h : i ≤ j) (hc) : sComp (a0 F i).1 (aij F i j h).1 hc = (a0 F j).1 :=
  congrArg (fun g : telCat.Mor => (show telMor from g).1) (arr_comp F (Fin.zero_le i) h
    ((tgt_arr F (Fin.zero_le i)).trans (src_arr F h).symm))

theorem q_tgt (i j : Fin (p + 1)) (h : i ≤ j) : frTgt (qij F V hV i j h) = lObj F V hV j := by
  refine Prod.ext ((congrArg Prod.snd (aij_MN F i j h)).trans (congrArg Prod.snd (a0_MN F j)).symm) ?_
  have hc : frTgt (pd F V hV i) = frSrc (qij F V hV i j h) := (q_src F V hV i j h).symm
  have e : frComp (pd F V hV i) (qij F V hV i j h) hc = pd F V hV j :=
    pushDom_ext (a0_comp F i j h (frComp_ok _ _ hc)) rfl
  exact (pushD_comp _ _ hc).symm.trans (congrArg pushD e)

/-- **The framed string of a string of `𝒯` and a frame at its source.** -/
def frLift : frCat.Level p where
  obj i := lObj F V hV i
  map {i j} h := ⟨qij F V hV i j (leOfHom h), q_src F V hV i j (leOfHom h), q_tgt F V hV i j (leOfHom h)⟩
  map_id i := ArrowCat.Hom.ext (pushDom_ext (by
    change (aij F i i _).1 = sId ((a0 F i).1.M, (a0 F i).1.N)
    rw [a0_MN]
    exact congrArg (fun g : telCat.Mor => (show telMor from g).1) (arr_self F i _)) rfl)
  map_comp {i j k} f g := ArrowCat.Hom.ext (pushDom_ext
    (congrArg (fun g : telCat.Mor => (show telMor from g).1)
      (arr_comp F (leOfHom f) (leOfHom g) ((tgt_arr F _).trans (src_arr F _).symm)).symm) rfl)

/-- **Forgetting the frames of a lift returns the string.** -/
theorem forget_frLift : frForget.levelMap p (frLift F V hV) = F :=
  level_ext (fun i => a0_MN F i) fun _ _ => rfl

end Lift

/-- **Every framed string is the lift of its string and its source frame.** -/
theorem frLift_forget {p : ℕ} (G : frCat.Level p) :
    frLift (frForget.levelMap p G) (show FrOb from G.obj 0).2 rfl = G := by
  have hs : ∀ i : Fin (p + 1), pd (frForget.levelMap p G) (show FrOb from G.obj 0).2 rfl i =
      (show PushDom from ContArrowCat.arr G 0 i (Fin.zero_le _)) := fun i =>
    pushDom_ext rfl (congrArg Prod.snd (src_arr G (Fin.zero_le i))).symm
  refine level_ext (fun i => ?_) fun i hi => ?_
  · change frTgt _ = _
    rw [hs i]
    exact tgt_arr G (Fin.zero_le _)
  · refine pushDom_ext rfl ?_
    change pushD _ = (show PushDom from ContArrowCat.arr G _ _ _).1.2
    rw [hs]
    have h1 := congrArg Prod.snd (src_arr G (show (⟨i, by omega⟩ : Fin (p + 1)) ≤ ⟨i + 1, by omega⟩ by
      simp [Fin.le_def]))
    have h2 := congrArg Prod.snd (tgt_arr G (Fin.zero_le (⟨i, by omega⟩ : Fin (p + 1))))
    exact h2.trans h1.symm

theorem frLift_congr {p : ℕ} (F : telCat.Level p) {V V' : FSig} (h : V = V') (hV : V.1 = (F.obj 0 : ℕ × ℕ).1)
    (hV' : V'.1 = (F.obj 0 : ℕ × ℕ).1) : frLift F V hV = frLift F V' hV' := by
  subst h; rfl

/-! ### Continuity of the lift -/

section Cont

variable {X : Type} [TopologicalSpace X] [UCompactlyGeneratedSpace.{0} X]

theorem continuous_pushD_cg {h : X → PushDom} (hh : Continuous h) : Continuous fun x => pushD (h x) :=
  continuous_from_uCompactlyGeneratedSpace _ fun _ g => continuous_pushD_comp ⟨h ∘ g, hh.comp g.continuous⟩

theorem continuous_tA : Continuous tA :=
  (continuous_subtype_val.comp (continuous_kspace_val (Y := telMor))).subtype_mk _

theorem continuous_arr' {p : ℕ} (i j : Fin (p + 1)) (h : i ≤ j) :
    Continuous fun F : telCat.Level p => ContArrowCat.arr F i j h :=
  ContArrowCat.continuous_arr (A := telCat) (j - i) i j h (by have := Fin.le_def.1 h; omega)

/-- **The lift is continuous** in a continuous family of strings and source frames. -/
theorem continuous_frLift {p : ℕ} {F : X → telCat.Level p} (hF : Continuous F) {V : X → FSig} (hVc : Continuous V)
    (hV : ∀ x, (V x).1 = ((F x).obj 0 : ℕ × ℕ).1) : Continuous fun x => frLift (F x) (V x) (hV x) := by
  have hpd : ∀ i, Continuous fun x => pd (F x) (V x) (hV x) i := fun i =>
    Continuous.subtype_mk (((continuous_tA.comp ((continuous_arr' 0 i (Fin.zero_le _)).comp hF))).prodMk hVc) _
  rw [ContArrowCat.continuous_toLevel_iff]
  refine Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun k => ?_)
  · refine toK (Y := FrOb) (f := fun x => lObj (F x) (V x) (hV x) i) ?_
    exact (cont_N.comp (continuous_subtype_val.comp (continuous_tA.comp
      ((continuous_arr' 0 i (Fin.zero_le _)).comp hF)))).prodMk (continuous_pushD_cg (hpd i))
  · have hk : (⟨k, by omega⟩ : Fin (p + 1)) ≤ ⟨k + 1, by omega⟩ := by simp [Fin.le_def]
    refine toK (Y := PushDom) (f := fun x => qij (F x) (V x) (hV x) _ _ hk) ?_
    exact Continuous.subtype_mk ((continuous_tA.comp ((continuous_arr' _ _ hk).comp hF)).prodMk
      (continuous_pushD_cg (hpd _))) _

end Cont

/-! ### The levels of `𝒯fr → 𝒯` are homotopy equivalences -/

/-- A chosen contraction of `F∞(m)`. -/
def finfHE (m : ℕ) : ContinuousMap.HomotopyEquiv (Finf m) Unit :=
  Classical.choice (@ContractibleSpace.hequiv_unit' (Finf m) _ (contractibleSpace_Finf m))

/-- The chosen frame of rank `m`. -/
def cFr (m : ℕ) : FSig := ⟨m, (finfHE m).invFun ()⟩

/-- The chosen contracting homotopy of `F∞(m)`. -/
def finfH (m : ℕ) : ContinuousMap.Homotopy ((finfHE m).invFun.comp (finfHE m).toFun) (ContinuousMap.id _) :=
  (finfHE m).left_inv.some

/-- The contraction of all framed points of each rank. -/
def hS (q : FSig × unitInterval) : FSig := ⟨q.1.1, finfH q.1.1 (q.2, q.1.2)⟩

theorem continuous_hS : Continuous hS := by
  have h : Continuous fun q : Σ m, Finf m × unitInterval => (⟨q.1, finfH q.1 (q.2.2, q.2.1)⟩ : FSig) :=
    continuous_sigma fun m => continuous_sigmaMk.comp ((finfH m).continuous.comp continuous_swap)
  exact (h.comp (Homeomorph.sigmaProdDistrib (X := Finf) (Y := unitInterval)).continuous).congr fun q => rfl

theorem hS_zero (W : FSig) : hS (W, 0) = cFr W.1 :=
  congrArg (Sigma.mk W.1) ((finfH W.1).apply_zero W.2)

theorem hS_one (W : FSig) : hS (W, 1) = W :=
  congrArg (Sigma.mk W.1) ((finfH W.1).apply_one W.2)

instance ucg_I_level (A : ContArrowCat.{0}) (p : ℕ) : UCompactlyGeneratedSpace.{0} (unitInterval × A.Level p) := by
  have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (A.Level p)
  exact uCompactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm _ _).continuous
    (Homeomorph.prodComm _ _).isQuotientMap.eq_coinduced

instance ucg_I_frLevel (p : ℕ) : UCompactlyGeneratedSpace.{0} (unitInterval × frCat.Level p) := ucg_I_level frCat p

theorem continuous_srcFrame (p : ℕ) : Continuous fun G : frCat.Level p => (show FrOb from G.obj 0).2 :=
  continuous_snd.comp ((continuous_kspace_val (Y := FrOb)).comp (ContArrowCat.continuous_obj (A := frCat) 0))

/-- The contracting homotopy on framed strings: contract the source frame and push it along the string. -/
def frH (p : ℕ) (q : unitInterval × frCat.Level p) : frCat.Level p :=
  frLift (frForget.levelMap p q.2) (hS ((show FrOb from q.2.obj 0).2, q.1)) rfl

theorem continuous_frH (p : ℕ) : Continuous (frH p) :=
  continuous_frLift (F := fun q : unitInterval × frCat.Level p => frForget.levelMap p q.2)
    (V := fun q => hS ((show FrOb from q.2.obj 0).2, q.1))
    ((frForget.continuous_levelMap p).comp continuous_snd)
    (continuous_hS.comp (((continuous_srcFrame p).comp continuous_snd).prodMk continuous_fst)) fun _ => rfl

/-- **Every level of `𝒯fr → 𝒯` is a homotopy equivalence**: a string of `𝒯` with the chosen source frame is a
homotopy inverse, by the contraction of `F∞`. -/
def frLevelHE (p : ℕ) : ContinuousMap.HomotopyEquiv (frCat.internalNerve.obj (Opposite.op ⦋p⦌))
    (telCat.internalNerve.obj (Opposite.op ⦋p⦌)) where
  toFun := (frForget.nerveMap.app (Opposite.op ⦋p⦌)).hom
  invFun := ⟨fun F => frLift (show telCat.Level p from F) (cFr (F.obj 0 : ℕ × ℕ).1) rfl,
    continuous_frLift (X := telCat.Level p) continuous_id
      ((continuous_of_discreteTopology (f := fun a : ℕ × ℕ => cFr a.1)).comp
        (ContArrowCat.continuous_obj (A := telCat) 0)) fun _ => rfl⟩
  left_inv := ⟨{
    toFun := frH p
    continuous_toFun := continuous_frH p
    map_zero_left := fun _ => frLift_congr _ (hS_zero _) _ _
    map_one_left := fun G => (frLift_congr _ (hS_one _) _ rfl).trans (frLift_forget G) }⟩
  right_inv := ⟨(ContinuousMap.Homotopy.refl _).cast rfl
    (ContinuousMap.ext fun F => forget_frLift (show telCat.Level p from F) _ _)⟩

/-- **`B_sing 𝒯fr → B_sing 𝒯` is a weak equivalence.** -/
theorem frForget_weak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence frForget.singNerveMap :=
  isWeakEquivalence_singNerveMap_of_level frForget frLevelHE fun _ => rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
