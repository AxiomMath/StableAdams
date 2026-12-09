module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PathFibration
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.GammaSpace.Spectrification.LevelOneCriterion
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.StableIffLevelEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From level one to all positive levels of `∇`, for maps of special Γ-spaces

Generic, any universe.

* `smashRightFun Y`, **`rshift B Y = B(- ∧ Y)`**, **`rshift_isSpecial`**: the right shift of a special Γ-space is special
  (Segal maps in the left smash variable);
* **`sphB B n`**: the Γ-space `X ↦ ∇(B(X ∧ -))ₙ = diag_k B(X ∧ Sⁿ_k)` (`SegalSpectrification.SegalDeloop.Dfun`);
  **`sphB_isSpecial`**: special for special `B`; `sphMap φ n` is the induced Γ-map;
* **`nablaLevel_succ_weak`**: for a map `φ` of special Γ-spaces, if `∇(φ)ₙ` is a weak equivalence so is
  `∇(φ)ₙ₊₁`. The value of `sphMap φ n` at `𝟏` is `∇(φ)ₙ` (through `𝟏 ∧ Y ≅ Y`), so
  `PositiveLevelStableEquivalence.weak_of_weak_one` makes `sphMap φ n` objectwise weak, and `∇(φ)ₙ₊₁` is the diagonal of its values on
  the circle;
* **`nabla_pos_weak_of_one`**, **`nabla_stable_weak_of_one`**: weakness of `∇(φ)₁` gives weakness in every level
  `n ≥ 1` and a stable weak equivalence (`PositiveLevelStableEquivalence.isStableWeak_of_levelWeak_pos`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Levels

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.SegalDeloop StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.PathFib

/-! ### The right shift `B(- ∧ Y)` -/

/-- `Z ↦ Z ∧ Y`. -/
@[simps]
def smashRightFun (Y : FinPt) : FinPt ⥤ FinPt where
  obj Z := FinPt.smashObj Z Y
  map g := FinPt.smashHom g (𝟙 Y)
  map_id Z := FinPt.smash_hom_ext fun i j => by simp
  map_comp f g := FinPt.smash_hom_ext fun i j => by simp

/-- **The right shift** `B(- ∧ Y)`. -/
def rshift (B : GammaSpace.{u}) (Y : FinPt) : GammaSpace.{u} :=
  ⟨smashRightFun Y ⋙ B.obj, fun K => by
    change Subsingleton ((B.obj.obj (FinPt.smashObj (FinPt.of 0) Y)).obj K)
    rw [show FinPt.smashObj (FinPt.of 0) Y = FinPt.of 0 from
      FinPt.eq_of_n_eq_zero (by change 0 * Y.n = 0; exact Nat.zero_mul _)]
    exact B.property K⟩

/-- The reindexing `Fin m × Fin (1·n) ≃ Fin (m·n)`, `(i, (0, j)) ↦ (i, j)`. -/
def idxL (m n : ℕ) : Fin m × Fin (1 * n) ≃ Fin (m * n) :=
  (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv.symm.trans (Equiv.uniqueProd _ _))).trans
    finProdFinEquiv

@[simp] lemma idxL_apply (m n : ℕ) (i : Fin m) (z : Fin 1) (j : Fin n) :
    idxL m n (i, finProdFinEquiv (z, j)) = finProdFinEquiv (i, j) := by
  simp [idxL]

lemma proj_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (FinPt.proj n i).toFun j = if j = i.succ then 1 else 0 := rfl

/-- `(pᵢ ∧ Y) ≫ p_{(0,j)} = p_{(i,j)}`. -/
lemma smash_projL (m : ℕ) (Y : FinPt) (i : Fin m) (k : Fin (1 * Y.n)) :
    FinPt.smashHom (FinPt.proj m i) (𝟙 Y) ≫ FinPt.proj (1 * Y.n) k =
      FinPt.proj (m * Y.n) (idxL m Y.n (i, k)) := by
  obtain ⟨⟨z, j⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain rfl : z = 0 := Subsingleton.elim _ _
  refine FinPt.smash_hom_ext fun s t => ?_
  rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashHom_smashPair, idxL_apply]
  change (FinPt.proj (1 * Y.n) _).toFun (FinPt.smashPair (m := 1) (n := Y.n) _ t) =
    (FinPt.proj (m * Y.n) _).toFun (FinPt.smashPair (m := m) (n := Y.n) s t)
  rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
  · simp [proj_apply]
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
  · rw [proj_apply i 0, ite_eq_right (Fin.succ_ne_zero i).symm]
    simp [proj_apply]
  rw [proj_apply i s.succ]
  by_cases hs : s = i
  · subst hs
    rw [ite_eq_left rfl, show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl,
      FinPt.smashPair_succ_succ, FinPt.smashPair_succ_succ, proj_apply, proj_apply]
    by_cases ht : t = j
    · subst ht; simp
    · have h1 : ¬ (finProdFinEquiv ((0 : Fin 1), t)).succ = (finProdFinEquiv ((0 : Fin 1), j)).succ := by
        rw [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]; exact fun h => ht h.2
      have h2 : ¬ (finProdFinEquiv (s, t)).succ = (finProdFinEquiv (s, j)).succ := by
        rw [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]; exact fun h => ht h.2
      rw [ite_eq_right h1, ite_eq_right h2]
  · have h1 : ¬ s.succ = i.succ := fun h => hs (Fin.succ_injective _ h)
    have h2 : ¬ (finProdFinEquiv (s, t)).succ = (finProdFinEquiv (i, j)).succ := by
      rw [Fin.succ_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]; exact fun h => hs h.1
    rw [ite_eq_right h1, FinPt.smashPair_zero_left, FinPt.smashPair_succ_succ, proj_apply, proj_apply,
      ite_eq_right (Fin.succ_ne_zero _).symm, ite_eq_right h2]

/-- The reindexing `Xᵐⁿ → (X¹ⁿ)ᵐ` along `idxL`. -/
def reidxL (X : SSet.{u}) (m n : ℕ) : SSetPow X (m * n) ⟶ SSetPow (SSetPow X (1 * n)) m where
  app _ := TypeCat.ofHom fun x i k => x (idxL m n (i, k))
  naturality _ _ _ := rfl

instance isIso_reidxL (X : SSet.{u}) (m n : ℕ) : IsIso (reidxL X m n) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun K => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y h => funext fun j => ?_, fun y => ⟨fun j => y ((idxL m n).symm j).1
    ((idxL m n).symm j).2, ?_⟩⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := (idxL m n).surjective j
    exact congrFun (congrFun h i) k
  · funext i k
    change y ((idxL m n).symm (idxL m n (i, k))).1 ((idxL m n).symm (idxL m n (i, k))).2 = y i k
    rw [Equiv.symm_apply_apply]

lemma rshift_segal_comp (B : GammaSpace.{u}) (Y : FinPt) (m : ℕ) :
    (rshift B Y).segalMap m ≫ powMap (B.segalMap (1 * Y.n)) m =
      B.segalMap (m * Y.n) ≫ reidxL _ m Y.n := by
  apply NatTrans.ext
  funext K
  apply ConcreteCategory.hom_ext
  intro x
  funext i k
  change B.act (FinPt.proj (1 * Y.n) k) K (B.act (FinPt.smashHom (FinPt.proj m i) (𝟙 Y)) K x) =
    B.act (FinPt.proj (m * Y.n) (idxL m Y.n (i, k))) K x
  exact (B.act_comp _ _ K x).symm.trans (congrArg (fun f => B.act f K x) (smash_projL m Y i k))

/-- **The right shift of a special Γ-space is special.** -/
theorem rshift_isSpecial (B : GammaSpace.{u}) (hB : B.IsSpecial) (Y : FinPt) : (rshift B Y).IsSpecial := by
  intro m
  have h : SSetW.IsWeakEquivalence ((rshift B Y).segalMap m ≫ powMap (B.segalMap (1 * Y.n)) m) := by
    rw [rshift_segal_comp]
    exact (hB _).comp (SSetW.isWeakEquivalence_of_isIso _)
  exact SSetW.IsWeakEquivalence.of_comp_left (isWeakEquivalence_powMap (hB _) m) h

/-! ### The sphere-shifted Γ-space `B ∧ Sⁿ` -/

/-- The power functor `X ↦ Xᵐ`. -/
def powF (m : ℕ) : SSet.{u} ⥤ SSet.{u} where
  obj X := SSetPow X m
  map f := powMap f m
  map_id _ := rfl
  map_comp _ _ := rfl

variable (B : GammaSpace.{u}) (n : ℕ)

/-- **`B ∧ Sⁿ`**: `X ↦ diag_k B(X ∧ Sⁿ_k)`. -/
def sphB : GammaSpace.{u} :=
  ⟨Dfun B n, fun K => subsingleton_Dt_of_n_eq_zero B n (FinPt.of 0) rfl K⟩

/-- The rows of the Segal map of `B ∧ Sⁿ`: the Segal maps of the right shifts `B(- ∧ Sⁿ_k)`. -/
def segRows (m : ℕ) : GA B n (FinPt.of m) ⟶ GA B n (FinPt.of 1) ⋙ powF m where
  app k := (rshift B ((sphere n).obj k)).segalMap m
  naturality k k' θ := by
    apply NatTrans.ext
    funext K
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    have eq : FinPt.smashHom (𝟙 (FinPt.of m)) ((sphere n).map θ) ≫ FinPt.smashHom (FinPt.proj m i) (𝟙 _) =
        FinPt.smashHom (FinPt.proj m i) (𝟙 _) ≫ FinPt.smashHom (𝟙 (FinPt.of 1)) ((sphere n).map θ) :=
      FinPt.smash_hom_ext fun s t => by simp
    exact (B.act_comp _ _ K x).symm.trans ((congrArg (fun f => B.act f K x) eq).trans (B.act_comp _ _ K x))

/-- The diagonal of the power rows is the power of the diagonal. -/
def diagPowIso (m : ℕ) :
    diag.obj (GA B n (FinPt.of 1) ⋙ powF m) ≅ SSetPow ((Dt B n).obj (FinPt.of 1)) m :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

lemma sphB_segalMap (m : ℕ) :
    (sphB B n).segalMap m = diag.map (segRows B n m) ≫ (diagPowIso B n m).hom := rfl

variable {B} in
/-- **`B ∧ Sⁿ` is special** for special `B`. -/
theorem sphB_isSpecial (hB : B.IsSpecial) : (sphB B n).IsSpecial := by
  intro m
  rw [sphB_segalMap]
  exact (Diagonal.diag_weakEquivalence_of_levelwise _ fun k =>
    rshift_isSpecial B hB ((sphere n).obj k) m).comp
    (@SSetW.isWeakEquivalence_of_isIso _ _ _ (diagPowIso B n m).isIso_hom)

variable {B}

/-- `B ∧ Sⁿ` on Γ-maps (pointed form of `PathFib.DtMap`). -/
def DfunMap {A : GammaSpace.{u}} (φ : A ⟶ B) : Dfun A n ⟶ Dfun B n :=
  Functor.whiskerRight (Functor.whiskerLeft (Functor.curry.obj FinPt.smash ⋙
    (Functor.whiskeringLeft _ _ _).obj (sphere n)) ((Functor.whiskeringRight _ _ _).map φ.hom))
    (diagonalFunctor Pointed)

lemma DtMap_eq {A : GammaSpace.{u}} (φ : A ⟶ B) : DtMap φ n = Functor.whiskerRight (DfunMap n φ) PtSSet.toSSet :=
  rfl

/-! ### `𝟏 ∧ Y ≅ Y` -/

/-- The collapse `𝟏 ∧ Y → Y`. -/
def oneSmashRet (Y : FinPt) : FinPt.smashObj (FinPt.of 1) Y ⟶ Y :=
  ⟨fun k => if h : k = 0 then 0 else ((finProdFinEquiv.symm (k.pred h)).2).succ, by simp⟩

lemma oneSmashRet_zero (Y : FinPt) : (oneSmashRet Y).toFun 0 = 0 := by
  simp [oneSmashRet]

lemma oneSmashRet_succ (Y : FinPt) (t : Fin Y.n) :
    (oneSmashRet Y).toFun (FinPt.smashPair (m := 1) (n := Y.n) 1 t.succ) = t.succ := by
  rw [show (1 : Fin (1 + 1)) = (0 : Fin 1).succ from rfl, FinPt.smashPair_succ_succ]
  unfold oneSmashRet
  dsimp only
  rw [dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ, Equiv.symm_apply_apply]

/-- **`Y ≅ 𝟏 ∧ Y`**, `s ↦ 1 ∧ s`. -/
def oneSmashIso (Y : FinPt) : Y ≅ FinPt.smashObj (FinPt.of 1) Y where
  hom := FinPt.smashLeft (FinPt.of 1) 1 Y
  inv := oneSmashRet Y
  hom_inv_id := FinPt.hom_ext fun y => by
    rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashLeft_toFun]
    simp only [FinPt.id_toFun, id]
    rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨t, rfl⟩
    · rw [FinPt.smashPair_zero_right, oneSmashRet_zero]
    · exact oneSmashRet_succ Y t
  inv_hom_id := FinPt.smash_hom_ext fun s t => by
    rw [FinPt.comp_toFun, Function.comp_apply, FinPt.smashLeft_toFun]
    simp only [FinPt.id_toFun, id]
    rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s, rfl⟩
    · rw [FinPt.smashPair_zero_left, oneSmashRet_zero, FinPt.smashPair_zero_right]
    obtain rfl : s = 0 := Subsingleton.elim _ _
    rcases Fin.eq_zero_or_eq_succ t with rfl | ⟨t, rfl⟩
    · rw [FinPt.smashPair_zero_right, oneSmashRet_zero, FinPt.smashPair_zero_right]
    · rw [show ((0 : Fin 1).succ : Fin (1 + 1)) = 1 from rfl, oneSmashRet_succ]

/-- The natural isomorphism `𝟭 ≅ 𝟏 ∧ -`. -/
def oneSmashNat : 𝟭 FinPt ≅ (Functor.curry.obj FinPt.smash).obj (FinPt.of 1) :=
  NatIso.ofComponents (fun Y => oneSmashIso Y) (fun {Y Y'} g => FinPt.hom_ext fun y => by
    change FinPt.smashPair 1 (g.toFun y) = (FinPt.smashHom (𝟙 (FinPt.of 1)) g).toFun (FinPt.smashPair 1 y)
    rw [FinPt.smashHom_smashPair]; rfl)

variable (B) in
/-- **`∇(B)ₙ ≅ (B ∧ Sⁿ)(𝟏)`.** -/
def nablaOneIso : B.nablaLevel n ≅ (Dfun B n).obj (FinPt.of 1) :=
  (diagonalFunctor Pointed).mapIso (Functor.isoWhiskerLeft (sphere n) (Functor.isoWhiskerRight oneSmashNat B.obj))

lemma nablaOneIso_nat {A : GammaSpace.{u}} (φ : A ⟶ B) :
    (nablaOneIso A n).hom ≫ (DfunMap n φ).app (FinPt.of 1) =
      GammaSpace.nablaLevelMap φ n ≫ (nablaOneIso B n).hom := by
  ext K x
  exact congrFun (congrArg Pointed.Hom.toFun (congrArg (fun t => NatTrans.app t K)
    (φ.hom.naturality ((oneSmashNat).hom.app ((sphere n).obj K))))) x

/-! ### The level induction -/

theorem diag_Gmap_circle' {A : GammaSpace.{u}} (φ : A ⟶ B) :
    diag.map (Gmap circle φ n) ≫ (diagCircleIso B n).hom =
      (diagCircleIso A n).hom ≫ PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f (n + 1)) := by
  ext K x
  rfl

/-- **Level induction**: for a map `φ` of special Γ-spaces, if `∇(φ)ₙ` is weak so is `∇(φ)ₙ₊₁`. -/
theorem nablaLevel_succ_weak {A : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
    (h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f n))) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f (n + 1))) := by
  have iso_w : ∀ {X Y : PtSSet.{u}} (e : X ≅ Y), SSetW.IsWeakEquivalence (PtSSet.toSSet.map e.hom) :=
    fun e => SSetW.isWeakEquivalence_of_isIso _
  have h1 : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((DfunMap n φ).app (FinPt.of 1))) := by
    have h0 : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ n)) := h
    have hR : SSetW.IsWeakEquivalence
        (PtSSet.toSSet.map (GammaSpace.nablaLevelMap φ n ≫ (nablaOneIso B n).hom)) := by
      rw [Functor.map_comp]; exact h0.comp (iso_w _)
    rw [← nablaOneIso_nat, Functor.map_comp] at hR
    exact SSetW.IsWeakEquivalence.of_comp_right (iso_w (nablaOneIso A n)) hR
  have hall : ∀ S : FinPt, SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((DfunMap n φ).app S)) :=
    PositiveLevelStableEquivalence.weak_of_weak_one (sphB_isSpecial n hA) (sphB_isSpecial n hB) (DfunMap n φ) h1
  have hd : SSetW.IsWeakEquivalence (diag.map (Gmap circle φ n)) :=
    Diagonal.diag_weakEquivalence_of_levelwise _ fun q => hall (circle.obj q)
  have iA : SSetW.IsWeakEquivalence (diagCircleIso A n).hom :=
    @SSetW.isWeakEquivalence_of_isIso _ _ _ (diagCircleIso A n).isIso_hom
  have iB : SSetW.IsWeakEquivalence (diagCircleIso B n).hom :=
    @SSetW.isWeakEquivalence_of_isIso _ _ _ (diagCircleIso B n).isIso_hom
  have h' : SSetW.IsWeakEquivalence ((diagCircleIso A n).hom ≫
      PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f (n + 1))) := diag_Gmap_circle' n φ ▸ hd.comp iB
  exact SSetW.IsWeakEquivalence.of_comp_right iA h'

/-- **Level one suffices**: weak in every level `n ≥ 1`. -/
theorem nabla_pos_weak_of_one {A : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
    (h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f 1))) :
    ∀ n, 1 ≤ n → SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f n)) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact nablaLevel_succ_weak m hA hB φ ih

/-- **Level one gives a stable weak equivalence.** -/
theorem nabla_stable_weak_of_one {A : GammaSpace.{u}} (hA : A.IsSpecial) (hB : B.IsSpecial) (φ : A ⟶ B)
    (h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((GammaSpace.nablaMap φ).f 1))) :
    Spectrum.IsStableWeakEquivalence (GammaSpace.nablaMap φ) :=
  PositiveLevelStableEquivalence.isStableWeak_of_levelWeak_pos _ (nabla_pos_weak_of_one hA hB φ h)

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv.Levels
