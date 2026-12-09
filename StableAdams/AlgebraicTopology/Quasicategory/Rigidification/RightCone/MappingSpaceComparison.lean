module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomIsoNaturality
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Right mapping spaces as maps out of right cones, and the comparison `Map^R_E → R_{S₊} 𝔖E`

For `E : SSet.{u}` and vertices `x, y`:

* `extT_eq_ext`: `θ ⊕ tip` is the extension `MappingSpace.ext θ` used by `Map^R`;
* `hatR σ : Rⁿ ⟶ E` for `σ ∈ Map^R_E(x, y)_n` (`MappingSpace.RMap`), and **`rmEquiv`**:
  `Map^R_E(x, y)_n ≃ {f : Rⁿ ⟶ E // f(r0) = x ∧ f(r1) = y}` (the right cone represents `Map^R`);
  `hatR_map`: `hat (θ^* σ) = rcF θ ≫ hat σ`;
* **`cmpR E x y : Map^R_E(x, y) ⟶ R_{S₊}(𝔖E(x, y))`**: `σ ↦ Sⁿ₊ ≅ 𝔖Rⁿ(r0, r1) → 𝔖E(x, y)`
  (`𝔖(hat σ)` on homs), a simplicial map by `rconeIso_natural`.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.SectionedFibrationClassification.Pinched StableAdams.SectionedFibrationClassification.CoherentMapRes
open StableAdams.SectionedFibrationClassification.MappingSpace (RMap cst map_cst ini fin ext_apply_last ext_apply_castSucc)

variable {n : ℕ}

lemma extT_eq_ext {n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) : extT θ = StableAdams.SectionedFibrationClassification.MappingSpace.ext θ := by
  ext t : 3
  induction t using Fin.lastCases with
  | last => rw [extT_last, ext_apply_last]
  | cast t => rw [extT_castSucc, ext_apply_castSucc]

/-- A map missing the tip factors through the initial face. -/
lemma factor_ini {k : ℕ} (g : ⦋k⦌ ⟶ ⦋n + 1⦌) (hg : g.toOrderHom (Fin.last k) ≠ Fin.last (n + 1)) :
    ∃ h : ⦋k⦌ ⟶ ⦋n⦌, g = h ≫ ini n := by
  have hne : ∀ t, g.toOrderHom t ≠ Fin.last (n + 1) := fun t e =>
    hg (le_antisymm (Fin.le_last _) (e ▸ g.toOrderHom.monotone (Fin.le_last t)))
  refine ⟨SimplexCategory.mkHom ⟨fun t => (g.toOrderHom t).castPred (hne t), fun s t hst =>
    Fin.castPred_le_castPred_iff.2 (g.toOrderHom.monotone hst)⟩, ?_⟩
  ext t : 3
  change _ = (Fin.last _).succAbove ((g.toOrderHom t).castPred (hne t))
  rw [Fin.succAbove_last, Fin.castSucc_castPred]

section Hat

variable {E : SSet.{u}} {x y : E _⦋0⦌}

/-- The map `Rⁿ ⟶ E` of an `n`-simplex of `Map^R_E(x, y)`. -/
def hatApp (σ : (RMap x y).obj (op ⦋n⦌)) (U : SimplexCategoryᵒᵖ) : (RC.{u} n).obj U → E.obj U :=
  fun z => match z.down with
    | none => cst U.unop.len x
    | some g => E.map g.1.op σ.1

lemma hatApp_bp (σ : (RMap x y).obj (op ⦋n⦌)) (m : ℕ) : hatApp σ _ (bp n m) = cst m x := rfl

lemma hatApp_ts (σ : (RMap x y).obj (op ⦋n⦌)) {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) :
    hatApp σ _ (ts g hg) = E.map g.op σ.1 := rfl

lemma map_eq_cst (σ : (RMap x y).obj (op ⦋n⦌)) {k : ℕ} (g : ⦋k⦌ ⟶ ⦋n + 1⦌)
    (hg : g.toOrderHom (Fin.last k) ≠ Fin.last (n + 1)) : E.map g.op σ.1 = cst k x := by
  obtain ⟨h, rfl⟩ := factor_ini g hg
  rw [op_comp, Functor.map_comp_apply, σ.2.1, map_cst]

/-- **`hat σ : Rⁿ ⟶ E`.** -/
def hatR (σ : (RMap x y).obj (op ⦋n⦌)) : RC.{u} n ⟶ E where
  app U := ↾(hatApp σ U)
  naturality U V θ := by
    ext z
    obtain ⟨_ | ⟨g, hg⟩⟩ := z
    · exact (map_cst θ.unop x).symm
    · change hatApp σ V (RCS.mk (rcMap θ.unop (some ⟨g, hg⟩))) = E.map θ (E.map g.op σ.1)
      by_cases h : (θ.unop ≫ g).toOrderHom (Fin.last _) = Fin.last (n + 1)
      · rw [rcMap_some_pos _ _ h]
        change E.map (θ.unop ≫ g).op σ.1 = _
        rw [op_comp, Functor.map_comp_apply]; rfl
      · rw [rcMap_some_neg _ _ h, ← Functor.map_comp_apply]
        exact (map_eq_cst σ (θ.unop ≫ g) h).symm

lemma hatR_app_bp (σ : (RMap x y).obj (op ⦋n⦌)) (m : ℕ) : (hatR σ).app _ (bp n m) = cst m x := rfl

lemma hatR_app_ts (σ : (RMap x y).obj (op ⦋n⦌)) {m : ℕ} (g : ⦋m⦌ ⟶ ⦋n + 1⦌) (hg) :
    (hatR σ).app _ (ts g hg) = E.map g.op σ.1 := rfl

lemma hatR_r0 (σ : (RMap x y).obj (op ⦋n⦌)) : (hatR σ).app _ (r0 n) = x := by
  change cst 0 x = x
  unfold cst
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

lemma hatR_r1 (σ : (RMap x y).obj (op ⦋n⦌)) : (hatR σ).app _ (r1 n) = y := σ.2.2

lemma hatR_top (σ : (RMap x y).obj (op ⦋n⦌)) : (hatR σ).app _ (topR n) = σ.1 := by
  change E.map (𝟙 _).op σ.1 = σ.1
  rw [op_id, Functor.map_id_apply]

/-- Every map `Rⁿ ⟶ E` is determined by the top simplex. -/
lemma rc_hom_ext {f f' : RC.{u} n ⟶ E} (h0 : f.app _ (r0 n) = f'.app _ (r0 n))
    (ht : f.app _ (topR n) = f'.app _ (topR n)) : f = f' := by
  ext U z
  obtain ⟨_ | ⟨g, hg⟩⟩ := z
  · have e : (RCS.mk none : (RC.{u} n).obj U) = (RC.{u} n).map
        (SimplexCategory.const U.unop ⦋0⦌ 0).op (r0 n) := rfl
    rw [e]
    exact (NatTrans.naturality_apply f _ _).trans ((congrArg _ h0).trans
      (NatTrans.naturality_apply f' _ _).symm)
  · have e : (RCS.mk (some ⟨g, hg⟩) : (RC.{u} n).obj U) = (RC.{u} n).map g.op (topR n) := by
      change _ = RCS.mk (rcMap g (some ⟨𝟙 _, rfl⟩))
      rw [rcMap_some_pos _ _ (by simpa using hg)]
      exact congrArg (fun t => RCS.mk (some t)) (TipMap.ext (Category.comp_id g).symm)
    rw [e]
    exact (NatTrans.naturality_apply f _ _).trans ((congrArg _ ht).trans
      (NatTrans.naturality_apply f' _ _).symm)

/-- The top simplex of a pointed map `Rⁿ ⟶ E` lies in `Map^R_E(x, y)`. -/
lemma top_mem (f : RC.{u} n ⟶ E) (h0 : f.app _ (r0 n) = x) (h1 : f.app _ (r1 n) = y) :
    E.map (ini n).op (f.app _ (topR n)) = cst n x ∧ E.map (fin n).op (f.app _ (topR n)) = y := by
  constructor
  · have hne : (ini n ≫ 𝟙 ⦋n + 1⦌).toOrderHom (Fin.last n) ≠ Fin.last (n + 1) := by
      change (Fin.last _).succAbove (Fin.last n) ≠ _
      rw [Fin.succAbove_last]
      exact Fin.castSucc_ne_last _
    have e : (RC.{u} n).map (ini n).op (topR n) =
        (RC.{u} n).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op (r0 n) := map_ts_neg _ _ _ hne
    refine (NatTrans.naturality_apply f _ _).symm.trans ?_
    rw [e]
    refine (NatTrans.naturality_apply f _ _).trans ?_
    rw [h0]
    rfl
  · have e : (RC.{u} n).map (fin n).op (topR n) = r1 n :=
      (map_ts_pos _ _ _ rfl).trans (ts_eq (Category.comp_id _) _ _)
    refine (NatTrans.naturality_apply f _ _).symm.trans ?_
    rw [e]
    exact h1

/-- **The right cone represents `Map^R`**: `Map^R_E(x, y)_n ≃ {f : Rⁿ ⟶ E | f(r0) = x, f(r1) = y}`. -/
def rmEquiv : (RMap x y).obj (op ⦋n⦌) ≃
    {f : RC.{u} n ⟶ E // f.app _ (r0 n) = x ∧ f.app _ (r1 n) = y} where
  toFun σ := ⟨hatR σ, hatR_r0 σ, hatR_r1 σ⟩
  invFun f := ⟨f.1.app _ (topR n), top_mem f.1 f.2.1 f.2.2⟩
  left_inv σ := Subtype.ext (hatR_top σ)
  right_inv f := Subtype.ext (rc_hom_ext ((hatR_r0 _).trans f.2.1.symm) (hatR_top _))

/-- **`hat` is natural**: `hat (θ^* σ) = rcF θ ≫ hat σ`. -/
lemma hatR_map {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RMap x y).obj (op ⦋n⦌)) :
    hatR ((RMap x y).map θ.op σ) = rcF θ ≫ hatR σ := by
  refine rc_hom_ext ((hatR_r0 _).trans (hatR_r0 σ).symm) ?_
  rw [hatR_top]
  change E.map (StableAdams.SectionedFibrationClassification.MappingSpace.ext θ).op σ.1 = (hatR σ).app _ ((rcF θ).app _ (topR m))
  rw [show (rcF.{u} θ).app _ (topR m) = ts (𝟙 _ ≫ extT θ) (by
      change (extT θ).toOrderHom _ = _; exact extT_last θ) from rfl, hatR_app_ts,
    Category.id_comp, extT_eq_ext]

end Hat

/-! ### The comparison `Map^R_E(x, y) ⟶ R_{S₊} 𝔖E(x, y)` -/

section Cmp

variable (E : SSet.{u}) (x y : E _⦋0⦌)

/-- The hom simplicial set `𝔖E(x, y)`. -/
abbrev RE : SSet.{u} := EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig E) (Rig.mk y)

lemma hom_transport2 {a b a' b' : E _⦋0⦌} (ha : a = a') (hb : b = b') :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a : Rig E) (Rig.mk b) : SSet.{u}) =
      EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk a' : Rig E) (Rig.mk b') := by
  rw [ha, hb]

variable {E x y}

/-- `𝔖(hat σ) : 𝔖Rⁿ(r0, r1) ⟶ 𝔖E(x, y)`. -/
noncomputable def rigHat (σ : (RMap x y).obj (op ⦋n⦌)) : RH.{u} n ⟶ RE E x y :=
  (rigMap (hatR σ)).map (Rig.mk (r0 n)) (Rig.mk (r1 n)) ≫
    eqToHom (hom_transport2 E (hatR_r0 σ) (hatR_r1 σ))

/-- **The comparison on `n`-simplices**: `Sⁿ₊ ≅ 𝔖Rⁿ(r0, r1) → 𝔖E(x, y)`. -/
noncomputable def cmpS (σ : (RMap x y).obj (op ⦋n⦌)) : SpU.{u} n ⟶ RE E x y :=
  (rconeIso.{u} n).inv ≫ rigHat σ

/-- Transport of enriched-functor hom maps along equal endpoints. -/
lemma map_eqToHom {A B : Type*} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (G : EnrichedFunctor SSet.{u} A B) {a b a' b' : A} (ha : a = a') (hb : b = b') (p q) :
    G.map a b ≫ eqToHom p = eqToHom q ≫ G.map a' b' := by
  subst ha hb; simp

lemma rigMap_transport {K : SSet.{u}} {f f' : K ⟶ E} (h : f = f') (a b : K _⦋0⦌) {Z : SSet.{u}}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) ((rigMap f).obj (Rig.mk a)) ((rigMap f).obj (Rig.mk b))
      : SSet.{u}) = Z)
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) ((rigMap f').obj (Rig.mk a))
      ((rigMap f').obj (Rig.mk b)) : SSet.{u}) = Z) :
    (rigMap f).map (Rig.mk a) (Rig.mk b) ≫ eqToHom p =
      (rigMap f').map (Rig.mk a) (Rig.mk b) ≫ eqToHom p' := by
  subst h; rfl

lemma efun_transport {A B : Type*} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    {G G' : EnrichedFunctor SSet.{u} A B} (h : G = G') (a b : A) {Z : SSet.{u}}
    (p : (EnrichedCategory.Hom (V := SSet.{u}) (G.obj a) (G.obj b) : SSet.{u}) = Z)
    (p' : (EnrichedCategory.Hom (V := SSet.{u}) (G'.obj a) (G'.obj b) : SSet.{u}) = Z) :
    G.map a b ≫ eqToHom p = G'.map a b ≫ eqToHom p' := by
  subst h; rfl

/-- **`𝔖(hat)` is natural**: `𝔖(hat (θ^* σ)) = rhMap θ ≫ 𝔖(hat σ)`. -/
lemma rigHat_map {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : (RMap x y).obj (op ⦋n⦌)) :
    rigHat ((RMap x y).map θ.op σ) = rhMap θ ≫ rigHat σ := by
  unfold rigHat rhMap
  have p' := hom_transport2 E (a := (rcF θ ≫ hatR σ).app _ (r0 m)) (b := (rcF θ ≫ hatR σ).app _ (r1 m))
      (hatR_r0 σ) ((congrArg ((hatR σ).app _) (rcF_r1 θ)).trans (hatR_r1 σ))
  refine (rigMap_transport (hatR_map θ σ) (r0 m) (r1 m) _ p').trans ?_
  refine (efun_transport (rigMap_comp (rcF θ) (hatR σ)) (Rig.mk (r0 m)) (Rig.mk (r1 m)) _ p').trans ?_
  change (rigMap (rcF θ)).map _ _ ≫ (rigMap (hatR σ)).map _ _ ≫ eqToHom _ = _
  simp only [Category.assoc]
  congr 1
  have P : (EnrichedCategory.Hom (V := SSet.{u}) ((rigMap (hatR σ)).obj (Rig.mk (r0 n)))
      ((rigMap (hatR σ)).obj (Rig.mk ((rcF θ).app _ (r1 m)))) : SSet.{u}) =
      EnrichedCategory.Hom (V := SSet.{u}) ((rigMap (hatR σ)).obj (Rig.mk (r0 n)))
        ((rigMap (hatR σ)).obj (Rig.mk (r1 n))) := by rw [rcF_r1]
  have key := map_eqToHom (rigMap (hatR σ)) (a := Rig.mk (r0 n))
    (b := Rig.mk ((rcF θ).app _ (r1 m))) (a' := Rig.mk (r0 n)) (b' := Rig.mk (r1 n)) rfl
    (congrArg Rig.mk (rcF_r1 θ)) P (hom_transport (rcF_r1 θ))
  refine Eq.trans ?_ ((congrArg (· ≫ _) key).trans (Category.assoc _ _ _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact congrArg (fun z => _ ≫ z) (eqToHom_trans P _).symm

/-- **The comparison `Map^R_E(x, y) ⟶ R_{S₊} 𝔖E(x, y)`**:
`σ ↦ Sⁿ₊ ≅ 𝔖Rⁿ(r0, r1) →𝔖(hat σ) 𝔖E(x, y)`. -/
noncomputable def cmpR (E : SSet.{u}) (x y : E _⦋0⦌) : RMap x y ⟶ RS.{u, u} (RE E x y) where
  app U := ↾fun σ => ULift.up (cmpS (n := U.unop.len) σ)
  naturality U V θ := by
    ext σ
    apply ULift.ext
    change cmpS ((RMap x y).map θ σ) = flagMap θ.unop.toOrderHom.uliftMap ≫ cmpS σ
    change (rconeIso _).inv ≫ rigHat ((RMap x y).map θ.unop.op σ) = _ ≫ (rconeIso _).inv ≫ rigHat σ
    rw [rigHat_map, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← Category.assoc, ← rconeIso_natural, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]

lemma cmpR_app {n : ℕ} (σ : (RMap x y).obj (op ⦋n⦌)) :
    ((cmpR E x y).app _ σ).down = (rconeIso.{u} n).inv ≫ rigHat σ := rfl

end Cmp

end StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
