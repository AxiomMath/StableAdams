module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.FirstLevelHomology
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shifts of discrete Γ-spaces

* **`gpIso_compLeft`**: group-completion isomorphisms are stable under finite powers;
* `shiftVec`, `shiftVecInv`: `(C ∧ X → M)₀ ≃ (X → (C → M))₀`, natural in `X` (`shiftVec_push`) and in `M`;
* **`gammaShiftMonoidIso M a : (H M)⟨a⟩ ≅ H(Mᵃ)`**, the shifted discrete Γ-space is the discrete Γ-space of the
  power `Mᵃ = Fin a → M`, naturally in `M` (`gammaShiftHom_monoidMap`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Finset

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.GammaConnectivity StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Group completion isomorphisms are stable under finite powers.** -/
theorem gpIso_compLeft {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] (f : M →+ M') (hf : GpIso f) (c : ℕ) :
    GpIso (AddMonoidHom.compLeft f (Fin c)) := by
  intro A _
  have hsing : ∀ (N : Type) [AddCommMonoid N] (k k' : (Fin c → N) →+ A),
      (∀ i, k.comp (AddMonoidHom.single (fun _ : Fin c => N) i) = k'.comp (AddMonoidHom.single _ i)) → k = k' :=
    fun N _ k k' h => AddMonoidHom.functions_ext _ _ _ fun i m => DFunLike.congr_fun (h i) m
  have hcs : ∀ (i : Fin c), (AddMonoidHom.compLeft f (Fin c)).comp (AddMonoidHom.single (fun _ : Fin c => M) i) =
      (AddMonoidHom.single (fun _ : Fin c => M') i).comp f := fun i => by
    ext m j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.single_apply, hj]
  refine ⟨fun k k' e => hsing M' k k' fun i => (hf A).1 ?_, fun k => ?_⟩
  · have := congrArg (fun t => t.comp (AddMonoidHom.single (fun _ : Fin c => M) i)) e
    simp only [AddMonoidHom.comp_assoc, hcs] at this
    exact this
  · choose g hg using fun i => (hf A).2 (k.comp (AddMonoidHom.single (fun _ : Fin c => M) i))
    refine ⟨∑ i, (g i).comp (Pi.evalAddMonoidHom (fun _ => M') i), hsing M _ _ fun i => ?_⟩
    refine AddMonoidHom.ext fun m => ?_
    have := DFunLike.congr_fun (hg i) m
    simp only [AddMonoidHom.comp_apply] at this ⊢
    rw [← this, AddMonoidHom.finsetSum_apply]
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.compLeft_apply, Pi.evalAddMonoidHom_apply,
      AddMonoidHom.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp

section Shift

variable {M : Type} [AddCommMonoid M] (C : FinPt) (X : FinPt)

/-- `(C ∧ X → M)₀ → (X → (C → M))₀`. -/
def shiftVec (v : Vec M (smashObj C X)) : Vec (Fin C.n → M) X :=
  ⟨fun j i => v.1 (smashPair i.succ j), by funext i; simp [v.2]⟩

/-- The inverse. -/
def shiftVecInv (w : Vec (Fin C.n → M) X) : Vec M (smashObj C X) :=
  ⟨fun k => if hk : k = 0 then 0 else
    w.1 (finProdFinEquiv.symm (k.pred hk)).2.succ (finProdFinEquiv.symm (k.pred hk)).1, by simp⟩

theorem shiftVecInv_shiftVec (v : Vec M (smashObj C X)) : shiftVecInv C X (shiftVec C X v) = v := by
  refine Subtype.ext (funext fun k => ?_)
  rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
  · simp [shiftVecInv, v.2]
  · obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective k'
    simp only [shiftVecInv, shiftVec, Fin.succ_ne_zero, dite_false, Fin.pred_succ, Equiv.symm_apply_apply]
    rw [smashPair_succ_succ]

theorem shiftVec_shiftVecInv (w : Vec (Fin C.n → M) X) : shiftVec C X (shiftVecInv C X w) = w := by
  refine Subtype.ext (funext fun j => funext fun i => ?_)
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩
  · simp [shiftVec, shiftVecInv, w.2]
  · simp only [shiftVec, shiftVecInv]
    rw [smashPair_succ_succ, dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ, Equiv.symm_apply_apply]

variable {C X}

theorem smashHom_toFun {X' Y' X'' Y'' : FinPt} (f : X' ⟶ X'') (g : Y' ⟶ Y'') :
    (smashHom f g).toFun = smashMap f.toFun g.toFun := rfl

theorem smashPair_succ_injective {m n : ℕ} (i : Fin m) :
    Function.Injective (fun j : Fin (n + 1) => smashPair i.succ j) := by
  intro j j' h
  simp only at h
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨b, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨b', rfl⟩
  · rfl
  · rw [smashPair_zero_right, eq_comm, smashPair_eq_zero_iff] at h
    simp [Fin.succ_ne_zero] at h
  · rw [smashPair_zero_right, smashPair_eq_zero_iff] at h
    simp [Fin.succ_ne_zero] at h
  · rw [(smashPair_inj h).2]

theorem filter_smashMap_id {Y : FinPt} (g : X ⟶ Y) (i : Fin C.n) {j : Y.Elt} (hj : j ≠ 0) :
    univ.filter (fun k => (smashHom (𝟙 C) g).toFun k = smashPair i.succ j) =
      (univ.filter (fun j' => g.toFun j' = j)).map ⟨fun j' => smashPair i.succ j', smashPair_succ_injective i⟩ := by
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
  obtain ⟨a, j'', rfl⟩ := exists_smashPair (m := C.n) (n := X.n) k
  rw [smashHom_toFun, smashMap_smashPair _ _ (FinPt.Hom.map_zero (𝟙 C)) g.map_zero]
  change smashPair a (g.toFun j'') = smashPair i.succ j ↔ _
  constructor
  · intro h
    have hne : smashPair i.succ j ≠ 0 := by
      rw [Ne, smashPair_eq_zero_iff]; simp [Fin.succ_ne_zero, hj]
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
    · exact absurd (h.symm.trans (smashPair_zero_left _)) hne
    rcases Fin.eq_zero_or_eq_succ (g.toFun j'') with h0 | ⟨c, hc⟩
    · rw [h0, smashPair_zero_right] at h; exact absurd h.symm hne
    rcases Fin.eq_zero_or_eq_succ j with h0 | ⟨j0, rfl⟩
    · exact absurd h0 hj
    rw [hc] at h
    obtain ⟨rfl, rfl⟩ := smashPair_inj h
    exact ⟨j'', hc, rfl⟩
  · rintro ⟨j', hj', hk⟩
    obtain ⟨rfl, rfl⟩ : i.succ = a ∧ j' = j'' := by
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
      · exfalso
        have : smashPair i.succ j' ≠ 0 := by
          rw [Ne, smashPair_eq_zero_iff]
          simp only [Fin.succ_ne_zero, false_or]
          rintro rfl
          rw [g.map_zero] at hj'
          exact hj hj'.symm
        rw [hk, smashPair_zero_left] at this
        exact this rfl
      rcases Fin.eq_zero_or_eq_succ j' with rfl | ⟨b, rfl⟩
      · rw [g.map_zero] at hj'; exact absurd hj'.symm hj
      rcases Fin.eq_zero_or_eq_succ j'' with rfl | ⟨b', rfl⟩
      · rw [smashPair_zero_right, smashPair_eq_zero_iff] at hk
        simp [Fin.succ_ne_zero] at hk
      obtain ⟨h1, h2⟩ := smashPair_inj hk
      exact ⟨by rw [h1], by rw [h2]⟩
    rw [hj']

theorem shiftVec_push {Y : FinPt} (g : X ⟶ Y) (v : Vec M (smashObj C X)) :
    shiftVec C Y (push (smashHom (𝟙 C) g) v) = push g (shiftVec C X v) := by
  refine Subtype.ext (funext fun j => funext fun i => ?_)
  by_cases hj : j = 0
  · subst hj; simp [shiftVec, push]
  have hj' : smashPair i.succ j ≠ 0 := by
    rw [Ne, smashPair_eq_zero_iff]; simp [Fin.succ_ne_zero, hj]
  change (push (smashHom (𝟙 C) g) v).1 (smashPair i.succ j) = (push g (shiftVec C X v)).1 j i
  rw [push_apply_ne _ _ hj', push_apply_ne _ _ hj, Finset.sum_apply, filter_smashMap_id g i hj, Finset.sum_map]
  rfl

end Shift

section Iso

variable (M : Type) [AddCommMonoid M] (C : FinPt)

/-- `(C ∧ -) ⋙ Mᐧ ≅ (C → M)ᐧ` as functors to pointed sets. -/
def shiftPointedIso : smashLeftFun C ⋙ pointedFunctor M ≅ pointedFunctor (Fin C.n → M) :=
  NatIso.ofComponents (fun X =>
    { hom := ⟨shiftVec C X, Subtype.ext (funext fun _ => funext fun _ => rfl)⟩
      inv := ⟨shiftVecInv C X, by
        refine Subtype.ext (funext fun k => ?_)
        change (if hk : k = 0 then 0 else (0 : M)) = 0
        split_ifs <;> rfl⟩
      hom_inv_id := Pointed.Hom.ext (funext (shiftVecInv_shiftVec C X))
      inv_hom_id := Pointed.Hom.ext (funext (shiftVec_shiftVecInv C X)) })
    (fun g => Pointed.Hom.ext (funext fun v => shiftVec_push g v))

/-- **`(H M)⟨a⟩ ≅ H(Mᵃ)`.** -/
def gammaShiftMonoidIso (a : SimplexCategoryᵒᵖ) :
    gammaShift (gammaSpace M) a ≅ gammaSpace (Fin (circle.obj a).n → M) :=
  ObjectProperty.isoMk _ (Functor.isoWhiskerRight (shiftPointedIso M (circle.obj a)) (Functor.const _))

variable {M}

theorem gammaShiftHom_monoidMap {M' : Type} [AddCommMonoid M'] (f : M →+ M') (a : SimplexCategoryᵒᵖ) :
    gammaShiftHom (gammaMonoidMap f) a ≫ (gammaShiftMonoidIso M' a).hom =
      (gammaShiftMonoidIso M a).hom ≫ gammaMonoidMap (AddMonoidHom.compLeft f (Fin (circle.obj a).n)) := by
  apply ObjectProperty.hom_ext
  exact NatTrans.ext (funext fun X => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun v => rfl)))

end Iso

section Functoriality

theorem gammaShiftHom_comp {B B' B'' : GammaSpace.{0}} (φ : B ⟶ B') (ψ : B' ⟶ B'') (a : SimplexCategoryᵒᵖ) :
    gammaShiftHom (φ ≫ ψ) a = gammaShiftHom φ a ≫ gammaShiftHom ψ a := by
  apply ObjectProperty.hom_ext; rfl

theorem gammaShiftHom_id (B : GammaSpace.{0}) (a : SimplexCategoryᵒᵖ) :
    gammaShiftHom (𝟙 B) a = 𝟙 _ := by
  apply ObjectProperty.hom_ext; rfl

/-- `B ≅ B'` induces `B⟨a⟩ ≅ B'⟨a⟩`. -/
def gammaShiftIso {B B' : GammaSpace.{0}} (e : B ≅ B') (a : SimplexCategoryᵒᵖ) : gammaShift B a ≅ gammaShift B' a where
  hom := gammaShiftHom e.hom a
  inv := gammaShiftHom e.inv a
  hom_inv_id := by rw [← gammaShiftHom_comp, e.hom_inv_id, gammaShiftHom_id]
  inv_hom_id := by rw [← gammaShiftHom_comp, e.inv_hom_id, gammaShiftHom_id]

theorem nablaLevelMap_comp {B B' B'' : GammaSpace.{0}} (φ : B ⟶ B') (ψ : B' ⟶ B'') (n : ℕ) :
    GammaSpace.nablaLevelMap (φ ≫ ψ) n = GammaSpace.nablaLevelMap φ n ≫ GammaSpace.nablaLevelMap ψ n := rfl

theorem nablaLevelMap_id (B : GammaSpace.{0}) (n : ℕ) : GammaSpace.nablaLevelMap (𝟙 B) n = 𝟙 _ := rfl

/-- `∇(e)ₙ` for an isomorphism `e`. -/
def nablaLevelIso {B B' : GammaSpace.{0}} (e : B ≅ B') (n : ℕ) : B.nablaLevel n ≅ B'.nablaLevel n where
  hom := GammaSpace.nablaLevelMap e.hom n
  inv := GammaSpace.nablaLevelMap e.inv n
  hom_inv_id := by rw [← nablaLevelMap_comp, e.hom_inv_id, nablaLevelMap_id]
  inv_hom_id := by rw [← nablaLevelMap_comp, e.inv_hom_id, nablaLevelMap_id]

theorem redChainsMap_comp (R : ModuleCat.{0} ℤ) {X Y Z : PtSSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    redChainsMap R (f ≫ g) = redChainsMap R f ≫ redChainsMap R g := by
  rw [redChainsMap, Functor.whiskerRight_comp, Functor.map_comp]

theorem redChainsMap_id (R : ModuleCat.{0} ℤ) (X : PtSSet.{0}) : redChainsMap R (𝟙 X) = 𝟙 _ := by
  rw [redChainsMap, Functor.whiskerRight_id', CategoryTheory.Functor.map_id]

instance isIso_redChainsMap_iso (R : ModuleCat.{0} ℤ) {X Y : PtSSet.{0}} (e : X ≅ Y) : IsIso (redChainsMap R e.hom) :=
  ⟨redChainsMap R e.inv, by rw [← redChainsMap_comp, e.hom_inv_id, redChainsMap_id],
    by rw [← redChainsMap_comp, e.inv_hom_id, redChainsMap_id]⟩

theorem isIso_redHom_iff_of_square (R : ModuleCat.{0} ℤ) (n : ℕ) {B B' C C' : GammaSpace.{0}} (φ : B ⟶ B')
    (ψ : C ⟶ C') (e : B ≅ C) (e' : B' ≅ C') (h : e.hom ≫ ψ = φ ≫ e'.hom) :
    IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ n)) n) ↔
      IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap ψ n)) n) := by
  have sq := congrArg (fun χ => HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap χ n)) n) h
  simp only [nablaLevelMap_comp, redChainsMap_comp, HomologicalComplex.homologyMap_comp] at sq
  have he : IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e.hom n)) n) := by
    change IsIso (HomologicalComplex.homologyMap (redChainsMap R (nablaLevelIso e n).hom) n); infer_instance
  have he' : IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e'.hom n)) n) := by
    change IsIso (HomologicalComplex.homologyMap (redChainsMap R (nablaLevelIso e' n).hom) n); infer_instance
  constructor
  · intro hφ
    have : IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e.hom n)) n ≫
        HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap ψ n)) n) := by
      rw [sq]; infer_instance
    exact IsIso.of_isIso_comp_left (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e.hom n)) n) _
  · intro hψ
    have : IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ n)) n ≫
        HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e'.hom n)) n) := by
      rw [← sq]; infer_instance
    exact IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap e'.hom n)) n)

end Functoriality

/-- Γ-maps isomorphic to the map of discrete Γ-spaces of a group-completion isomorphism. -/
def IsGpIsoMonoidMap {B B' : GammaSpace.{0}} (φ : B ⟶ B') : Prop :=
  ∃ (M M' : Type) (_ : AddCommMonoid M) (_ : AddCommMonoid M') (f : M →+ M'), GpIso f ∧
    ∃ (e : B ≅ gammaSpace M) (e' : B' ≅ gammaSpace M'), e.hom ≫ gammaMonoidMap f = φ ≫ e'.hom

theorem IsGpIsoMonoidMap.shift {B B' : GammaSpace.{0}} (φ : B ⟶ B') (a : SimplexCategoryᵒᵖ)
    (h : IsGpIsoMonoidMap φ) : IsGpIsoMonoidMap (gammaShiftHom φ a) := by
  obtain ⟨M, M', _, _, f, hf, e, e', he⟩ := h
  refine ⟨_, _, inferInstance, inferInstance, AddMonoidHom.compLeft f (Fin (circle.obj a).n),
    gpIso_compLeft f hf _, gammaShiftIso e a ≪≫ gammaShiftMonoidIso M a,
    gammaShiftIso e' a ≪≫ gammaShiftMonoidIso M' a, ?_⟩
  simp only [Iso.trans_hom, gammaShiftIso, Category.assoc]
  rw [← gammaShiftHom_monoidMap, ← Category.assoc, ← gammaShiftHom_comp, he, gammaShiftHom_comp, Category.assoc]

theorem IsGpIsoMonoidMap.isIso_one (R : ModuleCat.{0} ℤ) {B B' : GammaSpace.{0}} (φ : B ⟶ B')
    (h : IsGpIsoMonoidMap φ) :
    IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ 1)) 1) := by
  obtain ⟨M, M', _, _, f, hf, e, e', he⟩ := h
  exact (isIso_redHom_iff_of_square R 1 φ (gammaMonoidMap f) e e' he).2 (isIso_redHomology_one_monoidGamma R f hf)

/-- **Group-completion maps of discrete Γ-spaces induce isomorphisms `H̃ₙ(∇(B)ₙ) ≅ H̃ₙ(∇(B')ₙ)`**, `n ≥ 1`. -/
theorem isIso_redHomology_of_isGpIsoMonoidMap (R : ModuleCat.{0} ℤ) (n : ℕ) {B B' : GammaSpace.{0}} (φ : B ⟶ B')
    (h : IsGpIsoMonoidMap φ) :
    IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap φ (n + 1))) (n + 1)) :=
  isIso_redHomology_nablaLevelMap R (fun φ => IsGpIsoMonoidMap φ) (fun φ a h => h.shift φ a)
    (fun φ h => h.isIso_one R φ) n φ h

/-- **`ℕ → ℤ` induces isomorphisms `H̃ₙ(∇(HN)ₙ; R) ≅ H̃ₙ(∇(Hℤ)ₙ; R)` for every `n ≥ 1`.** -/
theorem isIso_redHomology_natToInt (R : ModuleCat.{0} ℤ) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (redChainsMap R (GammaSpace.nablaLevelMap natToInt (n + 1))) (n + 1)) :=
  isIso_redHomology_of_isGpIsoMonoidMap R n natToInt
    ⟨ℕ, ℤ, inferInstance, inferInstance, Nat.castAddMonoidHom ℤ, gpIso_natCast, Iso.refl _, Iso.refl _, by
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]; rfl⟩

end StableAdams.ConnectiveComplexKTheory.HZ
