module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.HomExt
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Flankification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into and out of necklaces

* `app_g_apply`: for a map `φ` into a necklace, the `t`-th vertex of `φ(a)` is `φ` of the `t`-th
  vertex of `a`;
* `vf`, `vf_mono`: the vertex function of a map of necklaces; for a map out of a list necklace it
  is monotone;
* `factorTail`: a map into `Δ[m + 1] ∨ T` whose vertices avoid the head bead factors through the
  tail inclusion (which is a monomorphism, `tailIn_mono`);
* `bdOf`, `consMap`: the beads of a map out of a list necklace, and the map with a prescribed head
  bead and tail map (`consMap_headB`, `tailIn_consMap`, `neck_ext_cons`);
* `inj_of_nonDeg`: a nondegenerate simplex of a necklace is an injective ordinal map.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

/-! ### Simplices of necklaces are determined by their vertices -/

section Vertices

variable {Z : SSet.{u}} {S : NShape}

/-- The `t`-th vertex of `φ(a)` is the `0`-th vertex of `φ` of the `t`-th vertex of `a`. -/
lemma app_g_apply (φ : Z ⟶ neck.{u} S) {U : SimplexCategoryᵒᵖ} (a : Z.obj U)
    (t : Fin (U.unop.len + 1)) :
    (φ.app U a).g.toOrderHom t =
      (φ.app _ (Z.map (SimplexCategory.const ⦋0⦌ U.unop t).op a)).g.toOrderHom 0 := by
  rw [NatTrans.naturality_apply φ, neck_map_g]
  rfl

lemma neck_vtx_eq (z : (neck.{u} S) _⦋0⦌) : z = nv S (z.g.toOrderHom 0) := nv_ext rfl

lemma map_const_nv {U : SimplexCategoryᵒᵖ} (a : (neck.{u} S).obj U) (t : Fin (U.unop.len + 1)) :
    (neck.{u} S).map (SimplexCategory.const ⦋0⦌ U.unop t).op a = nv S (a.g.toOrderHom t) :=
  nv_ext rfl

/-- The vertex function of a map of necklaces. -/
def vf {S' : NShape} (φ : neck.{u} S ⟶ neck.{u} S') (i : Fin (S.N + 1)) : Fin (S'.N + 1) :=
  (φ.app _ (nv S i)).g.toOrderHom 0

lemma app_g_vf {S' : NShape} (φ : neck.{u} S ⟶ neck.{u} S') {U : SimplexCategoryᵒᵖ}
    (a : (neck.{u} S).obj U) (t : Fin (U.unop.len + 1)) :
    (φ.app U a).g.toOrderHom t = vf φ (a.g.toOrderHom t) := by
  rw [app_g_apply, map_const_nv]
  rfl

end Vertices

/-! ### The point necklace -/

lemma neck_nil_subsingleton (U : SimplexCategoryᵒᵖ) : Subsingleton ((neck.{u} (shL [])).obj U) := by
  constructor
  intro a b
  refine NSx.ext ?_
  ext t : 3
  apply Fin.ext
  have h1 : (a.g.toOrderHom t).val < 0 + 1 := (a.g.toOrderHom t).isLt
  have h2 : (b.g.toOrderHom t).val < 0 + 1 := (b.g.toOrderHom t).isLt
  omega

lemma neck_nil_hom_ext {Z : SSet.{u}} (φ ψ : Z ⟶ neck.{u} (shL [])) : φ = ψ := by
  ext U a
  exact (neck_nil_subsingleton U).elim _ _

/-! ### The tail inclusion is a monomorphism -/

section TailMono

variable {m : ℕ} {l : List ℕ}

lemma tailIn_app_inj (U : SimplexCategoryᵒᵖ) : Function.Injective ((tailIn.{u} m l).app U) := by
  intro a b h
  refine NSx.ext ?_
  ext t : 3
  apply Fin.ext
  have := congrArg (fun c : (neck.{u} (shL (m :: l))).obj U => (c.g.toOrderHom t).val) h
  change (a.g.toOrderHom t).val + (m + 1) = (b.g.toOrderHom t).val + (m + 1) at this
  omega

instance tailIn_mono : Mono (tailIn.{u} m l) := by
  have : ∀ U, Mono ((tailIn.{u} m l).app U) := fun U => (mono_iff_injective _).2 (tailIn_app_inj U)
  exact NatTrans.mono_of_mono_app _

end TailMono

/-! ### Monotonicity along the spine -/

section Spine

variable {l : List ℕ} {S' : NShape}

/-- The edge `[i, i + 1]` of the spine. -/
def edge (l : List ℕ) (i : Fin (tot l)) : (neck.{u} (shL l)) _⦋1⦌ :=
  ⟨SimplexCategory.mkHom ⟨fun t => ⟨i.val + t.val, by
      have := i.isLt; have := t.isLt; change _ < tot l + 1; omega⟩,
    fun s t hst => Fin.le_def.2 (by have : s.val ≤ t.val := hst; simp only; omega)⟩, by
    intro j _ ⟨h1, h2⟩
    have h1' : i.val + 0 < j.val := h1
    have h2' : j.val < i.val + 1 := h2
    omega⟩

/-- **The vertex function of a map out of a list necklace is monotone.** -/
lemma vf_mono (φ : neck.{u} (shL l) ⟶ neck.{u} S') : Monotone (vf φ) := by
  refine Fin.monotone_iff_le_succ.2 fun i => ?_
  have hmono := (φ.app _ (edge.{u} l i)).g.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  rw [app_g_vf, app_g_vf] at hmono
  convert hmono using 2
  · exact Fin.ext (Nat.add_zero _).symm
  · exact Fin.ext rfl

end Spine

/-! ### Factoring through the tail -/

section Factor

variable {Z : SSet.{u}} {m : ℕ} {l : List ℕ}

lemma shift_congr {U : SimplexCategory} {g g' : U ⟶ ⦋tot (m :: l)⦌} (e : g = g') (ha : m + 1 ≤ gF g)
    (ha' : m + 1 ≤ gF g') : shift g ha = shift g' ha' := by
  subst e; rfl

lemma gF_ge (φ : Z ⟶ neck.{u} (shL (m :: l)))
    (h : ∀ z : Z _⦋0⦌, m + 1 ≤ ((φ.app _ z).g.toOrderHom 0).val) {U : SimplexCategoryᵒᵖ}
    (a : Z.obj U) : m + 1 ≤ gF (φ.app U a).g := by
  change m + 1 ≤ ((φ.app U a).g.toOrderHom 0).val
  rw [app_g_apply]; exact h _

/-- A map into `Δ[m + 1] ∨ T` whose vertices lie in the tail factors through the tail. -/
def factorTail (φ : Z ⟶ neck.{u} (shL (m :: l)))
    (h : ∀ z : Z _⦋0⦌, m + 1 ≤ ((φ.app _ z).g.toOrderHom 0).val) : Z ⟶ neck.{u} (shL l) where
  app U := ↾fun a => ⟨shift (φ.app U a).g (gF_ge φ h a), nok_shift (φ.app U a).ok _⟩
  naturality U V θ := by
    ext a
    refine NSx.ext ?_
    change shift (φ.app V (Z.map θ a)).g (gF_ge φ h _) = θ.unop ≫ shift (φ.app U a).g (gF_ge φ h a)
    have e : (φ.app V (Z.map θ a)).g = θ.unop ≫ (φ.app U a).g := by
      rw [NatTrans.naturality_apply φ, neck_map_g]
    exact (shift_congr e _ (e ▸ gF_ge φ h _)).trans
      (shift_comp θ.unop (φ.app U a).g _ (e ▸ gF_ge φ h _))

lemma factorTail_comp (φ : Z ⟶ neck.{u} (shL (m :: l)))
    (h : ∀ z : Z _⦋0⦌, m + 1 ≤ ((φ.app _ z).g.toOrderHom 0).val) :
    factorTail φ h ≫ tailIn.{u} m l = φ := by
  ext U a
  exact (eq_tailIn (φ.app U a) _).symm

end Factor

/-! ### Beads of a map and maps with prescribed beads -/

section Beads

variable {Z : SSet.{u}}

lemma chS_congr {l : List ℕ} {bs : BD Z l} {x y x' y' : Z _⦋0⦌} (hx : x = x') (hy : y = y')
    (h : ChS x y bs) : ChS x' y' bs := by
  subst hx hy; exact h

lemma glue_congr {l : List ℕ} (bs : BD Z l) {x y x' y' : Z _⦋0⦌} (hx : x = x') (hy : y = y')
    (h : ChS x y bs) (h' : ChS x' y' bs) : glue bs x y h = glue bs x' y' h' := by
  subst hx hy; rfl

/-- The beads of a map out of a list necklace. -/
def bdOf (l : List ℕ) (f : neck.{u} (shL l) ⟶ Z) : BD Z l := match l, f with
  | [], _ => BD.nil
  | m :: l, f => BD.cons (f.app _ (headB m l)) (bdOf l (tailIn m l ≫ f))

lemma v0_app {m : ℕ} {Z' : SSet.{u}} (f : Z' ⟶ Z) (σ : Z' _⦋m + 1⦌) : v0 (f.app _ σ) = f.app _ (v0 σ) :=
  (NatTrans.naturality_apply f _ σ).symm

lemma v1_app {m : ℕ} {Z' : SSet.{u}} (f : Z' ⟶ Z) (σ : Z' _⦋m + 1⦌) : v1 (f.app _ σ) = f.app _ (v1 σ) :=
  (NatTrans.naturality_apply f _ σ).symm

lemma v0_headB (m : ℕ) (l : List ℕ) : v0 (headB.{u} m l) = nα (shL (m :: l)) := nv_ext rfl

lemma v1_headB (m : ℕ) (l : List ℕ) : v1 (headB.{u} m l) = (tailIn.{u} m l).app _ (nα (shL l)) :=
  nv_ext (Fin.ext (by change m + 1 = 0 + (m + 1); omega))

lemma chS_bdOf (l : List ℕ) (f : neck.{u} (shL l) ⟶ Z) :
    ChS (f.app _ (nα _)) (f.app _ (nω _)) (bdOf l f) := match l, f with
  | [], f => by
    change f.app _ _ = f.app _ _
    exact congrArg _ ((neck_nil_subsingleton _).elim _ _)
  | m :: l, f => by
    refine ⟨by rw [v0_app, v0_headB], ?_⟩
    refine chS_congr ?_ ?_ (chS_bdOf l (tailIn m l ≫ f))
    · change f.app _ ((tailIn m l).app _ _) = v1 (f.app _ _)
      rw [v1_app, v1_headB]
    · change f.app _ ((tailIn m l).app _ _) = _
      rw [tailIn_ω]

lemma agreeG_bdOf (l : List ℕ) (f : neck.{u} (shL l) ⟶ Z) : AgreeG l f (bdOf l f) :=
  match l, f with
  | [], _ => trivial
  | m :: l, f => ⟨rfl, agreeG_bdOf l (tailIn m l ≫ f)⟩

lemma glue_bdOf (l : List ℕ) (f : neck.{u} (shL l) ⟶ Z) {x y : Z _⦋0⦌} (hc : ChS x y (bdOf l f))
    (hx : f.app _ (nα _) = x) : glue (bdOf l f) x y hc = f :=
  (glue_unique l f (bdOf l f) x y hc hx (agreeG_bdOf l f)).symm

/-- **The map with a prescribed head bead and tail.** -/
def consMap {m : ℕ} {l : List ℕ} (σ : Z _⦋m + 1⦌) (f : neck.{u} (shL l) ⟶ Z)
    (h : v1 σ = f.app _ (nα _)) : neck.{u} (shL (m :: l)) ⟶ Z :=
  glue (BD.cons σ (bdOf l f)) (v0 σ) (f.app _ (nω _)) ⟨rfl, h ▸ chS_bdOf l f⟩

variable {m : ℕ} {l : List ℕ} (σ : Z _⦋m + 1⦌) (f : neck.{u} (shL l) ⟶ Z)
  (h : v1 σ = f.app _ (nα _))

lemma consMap_headB : (consMap σ f h).app _ (headB m l) = σ := glue_headB _ _ _ _ _

lemma tailIn_consMap : tailIn.{u} m l ≫ consMap σ f h = f := by
  unfold consMap
  exact (glue_tailIn σ (bdOf l f) (v0 σ) _ _).trans (glue_bdOf l f _ h.symm)

lemma consMap_α : (consMap σ f h).app _ (nα _) = v0 σ := glue_α _ _ _ _

lemma consMap_ω : (consMap σ f h).app _ (nω _) = f.app _ (nω _) := glue_ω _ _ _ _

/-- Maps out of `Δ[m + 1] ∨ T` agreeing on the head bead and on the tail are equal. -/
lemma neck_ext_cons (f f' : neck.{u} (shL (m :: l)) ⟶ Z) (h1 : f.app _ (headB m l) = f'.app _ (headB m l))
    (h2 : tailIn.{u} m l ≫ f = tailIn m l ≫ f') : f = f' :=
  neck_ext (m :: l) f f' ⟨h1, by rw [h2]; exact agreeB_refl l _⟩

end Beads

/-! ### Nondegenerate simplices of necklaces -/

/-- **A nondegenerate simplex of a necklace is an injective ordinal map.** -/
lemma inj_of_nonDeg {S : NShape} {k : ℕ} (a : (neck.{u} S) _⦋k⦌)
    (h : a ∈ (neck.{u} S).nonDegenerate k) : Function.Injective a.g.toOrderHom := by
  obtain ⟨r, p, i, hp, hi, hfac⟩ := exists_epi_mono a.g
  have hok : NOk S i := by
    intro j hj ⟨h1, h2⟩
    refine a.ok j hj ⟨?_, ?_⟩
    · rw [← hfac, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        epi_zero p]; exact h1
    · rw [← hfac, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe, Function.comp_apply,
        epi_last p]; exact h2
  have ha : a = (neck.{u} S).map p.op ⟨i, hok⟩ := NSx.ext hfac.symm
  have hr : r = k := by
    by_contra hne
    have hlt : r < k := lt_of_le_of_ne (by
      have := SimplexCategory.len_le_of_epi p; simpa using this) hne
    exact (SSet.mem_nonDegenerate_iff_notMem_degenerate _ _).1 h ⟨r, hlt, p, ⟨i, hok⟩, ha.symm⟩
  subst hr
  have : IsIso p := (SimplexCategory.isIso_iff_of_epi p).2 rfl
  intro s t hst
  rw [← hfac] at hst
  have hinj : Function.Injective p.toOrderHom := by
    have := SimplexCategory.mono_iff_injective.1 (inferInstance : Mono p)
    exact this
  exact hinj (inj_of_mono i hst)

lemma headB_nonDeg (m : ℕ) (l : List ℕ) :
    headB.{u} m l ∈ (neck.{u} (shL (m :: l))).nonDegenerate (m + 1) :=
  nonDeg_of_inj _ (headB_inj m l)

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
