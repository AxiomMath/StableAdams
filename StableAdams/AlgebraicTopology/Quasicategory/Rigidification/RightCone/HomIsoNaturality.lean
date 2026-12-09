module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomIso
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.NormalForm.DegeneracyInvariance

@[expose] public section

/-!
# Naturality of `𝔖Rⁿ(r0, r1) ≅ Sⁿ₊` in `n`

For `θ : ⦋n'⦌ ⟶ ⦋n⦌`, `rcF θ : Rⁿ' ⟶ Rⁿ` (`θ ⊕ tip`) induces `rhMap θ : 𝔖Rⁿ'(r0, r1) ⟶ 𝔖Rⁿ(r0, r1)`
(`𝔖(rcF θ)` on homs, transported along `rcF θ (r1) = r1`). On the flag side the cosimplicial
structure of `Sⁿ₊` is the direct image `flagMap θ` (`CoherentMapRes.RS`). We prove

* `nfF_rigMap`: `𝔖 g` acts on normal forms beadwise (any `g : K ⟶ K'`);
* `nfF_rz_any`: the normal form of an arbitrary word is the concatenation of the bead normal forms;
* `normB_push`: the normal form of `θ_*` of the bead of `B` is the bead of `B.image θ`
  (epi–mono factorization of `θ ⊕ tip` restricted to `B_q ∪ {tip}`);
* **`rconeHom_natural`**: `rconeHom n' ≫ rhMap θ = flagMap θ ≫ rconeHom n`, and the same for the
  inverse isomorphisms `rconeIso` (`rconeIso_natural`).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.SectionedFibrationClassification.Pinched StableAdams.SectionedFibrationClassification.CoherentMapRes

/-! ### `𝔖 g` on words -/

section Push

variable {K K' : SSet.{u}} (g : K ⟶ K') {q : ℕ}

lemma chn_src {K : SSet.{u}} {q : ℕ} {x x' y : K _⦋0⦌} (e : x = x') {l : List (NB K q)}
    (h : Chn x y l) : Chn x' y l := e ▸ h

lemma rz_src {K : SSet.{u}} {q : ℕ} {x x' y : K _⦋0⦌} (e : x' = x) (l : List (NB K q))
    (h : Chn x y l) (h' : Chn x' y l) :
    rz l x' y h' = eqToHom (congrArg (mkO K q) e) ≫ rz l x y h := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

/-- The pushforward of a bead. -/
def NB.push (b : NB K q) : NB K' q := ⟨b.m, g.app _ b.τ, b.F⟩

lemma chn_push : ∀ (l : List (NB K q)) {x y : K _⦋0⦌}, Chn x y l →
    Chn (g.app _ x) (g.app _ y) (l.map (NB.push g))
  | [], _, _, h => congrArg _ h
  | b :: l, _, _, h => ⟨(vtx_push g b.τ _).trans (congrArg _ h.1),
      chn_src (vtx_push g b.τ _).symm (chn_push l h.2)⟩

/-- **`𝔖 g` acts on normal forms beadwise.** -/
theorem nfF_rigMap : ∀ (l : List (NB K q)) (x y : K _⦋0⦌) (h : Chn x y l),
    (nfF q).map (X := mkO K' q (g.app _ x)) (Y := mkO K' q (g.app _ y))
        (((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz l x y h)) =
      l.flatMap fun b => normB (b.m + 1) (g.app _ b.τ) b.F
  | [], x, y, h => by
    subst h
    exact (congrArg (nfF q).map (((rigData g).lev q).map_id (mkO K q x))).trans
      ((nfF q).map_id _)
  | b :: l, x, y, h => by
    have hc : ((rigMap g).map (Rig.mk x) (Rig.mk y)).app (op ⦋q⦌) (rz (b :: l) x y h) =
        (gen (pushE g (⟨b.lt, h.1, rfl⟩ : @Quiver.Hom (Q K q) _ x b.tgt)) :
          mkO K' q (g.app _ x) ⟶ mkO K' q (g.app _ b.tgt)) ≫
          ((rigMap g).map (Rig.mk b.tgt) (Rig.mk y)).app (op ⦋q⦌) (rz l b.tgt y h.2) :=
      (((rigData g).lev q).map_comp _ _).trans
        (congrArg₂ (fun a c => a ≫ c) ((rigData g).lev_gen q _) rfl)
    rw [hc]
    refine (((nfF q).map_comp _ _).trans (congrArg₂ (fun a c => a ≫ c) (nfF_gen' _)
      (nfF_rigMap l b.tgt y h.2))).trans ?_
    rw [List.flatMap_cons]
    change normL (Letter.push g b.lt) ++ _ = _
    unfold NB.lt Letter.push
    rw [normL_full, toFl_ofFl]

/-- **The normal form of an arbitrary word.** -/
theorem nfF_rz_any : ∀ (l : List (NB K q)) (x y : K _⦋0⦌) (h : Chn x y l),
    (nfF q).map (rz l x y h) = l.flatMap fun b => normB (b.m + 1) b.τ b.F
  | [], x, y, h => by
    subst h
    change (nfF q).map (𝟙 _) = []
    rw [CategoryTheory.Functor.map_id]
    rfl
  | b :: l, x, y, h => by
    change (nfF q).map (_ ≫ _) = _
    rw [CategoryTheory.Functor.map_comp, nfF_gen', List.flatMap_cons, nfF_rz_any l _ y h.2]
    change normL b.lt ++ _ = _
    unfold NB.lt
    rw [normL_full, toFl_ofFl]

end Push

/-! ### The cosimplicial structure on `𝔖Rⁿ(r0, r1)` -/

variable {n n' q : ℕ}

lemma hom_transport {x y y' : RC.{u} n _⦋0⦌} (e : y = y') :
    (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig (RC.{u} n)) (Rig.mk y) : SSet.{u}) =
      EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig (RC.{u} n)) (Rig.mk y') := by
  rw [e]

lemma nfF_transport {x y y' : RC.{u} n _⦋0⦌} (e : y = y')
    (f : (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig (RC.{u} n)) (Rig.mk y)).obj (op ⦋q⦌)) :
    (nfF q).map (X := mkO _ q x) (Y := mkO _ q y') ((eqToHom (hom_transport e)).app (op ⦋q⦌) f) =
      (nfF q).map (X := mkO _ q x) (Y := mkO _ q y) f := by
  subst e; rfl

/-- **`𝔖(rcF θ)` on `𝔖Rⁿ'(r0, r1)`**, transported along `rcF θ (r1) = r1`. -/
noncomputable def rhMap (θ : ⦋n'⦌ ⟶ ⦋n⦌) : RH.{u} n' ⟶ RH.{u} n :=
  (rigMap (rcF.{u} θ)).map (Rig.mk (r0 n')) (Rig.mk (r1 n')) ≫ eqToHom (hom_transport (rcF_r1 θ))

lemma nfF_rhMap (θ : ⦋n'⦌ ⟶ ⦋n⦌) (l : List (NB (RC.{u} n') q)) (h : Chn (r0 n') (r1 n') l) :
    (nfF q).map (X := mkO _ q (r0 n)) (Y := mkO _ q (r1 n)) ((rhMap θ).app (op ⦋q⦌) (rz l _ _ h)) =
      l.flatMap fun b => normB (b.m + 1) ((rcF θ).app _ b.τ) b.F :=
  (nfF_transport (rcF_r1 θ) _).trans (nfF_rigMap (rcF θ) l _ _ h)

/-! ### Direct images of positive flags -/

/-- `θ` on the labels. -/
abbrev lθ (θ : ⦋n'⦌ ⟶ ⦋n⦌) : Lb.{u} n' →o Lb.{u} n := θ.toOrderHom.uliftMap

lemma cs_lθ (θ : ⦋n'⦌ ⟶ ⦋n⦌) (x : Lb.{u} n') : cs (lθ θ x) = extF θ (cs x) :=
  (extF_castSucc θ x.down).symm

lemma mem_Vt_image (θ : ⦋n'⦌ ⟶ ⦋n⦌) (B : Flag (Lb.{u} n') q) (t : Fin (q + 1)) (y : Fin (n + 2)) :
    y ∈ Vt (B.image (lθ θ)) t ↔ ∃ z ∈ Vt B t, extF θ z = y := by
  rw [mem_Vt]
  constructor
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨_, last_mem_Vt B t, extF_last θ⟩
    · simp only [Flag.image_B, Finset.mem_image] at hx
      obtain ⟨x', hx', rfl⟩ := hx
      exact ⟨cs x', (cs_mem_Vt _ _ _).2 hx', (cs_lθ θ x').symm⟩
  · rintro ⟨z, hz, rfl⟩
    rcases (mem_Vt B t z).1 hz with rfl | ⟨x, hx, rfl⟩
    · exact Or.inl (extF_last θ)
    · refine Or.inr ⟨lθ θ x, ?_, cs_lθ θ x⟩
      simp only [Flag.image_B, Finset.mem_image]
      exact ⟨x, hx, rfl⟩

/-- **The normal form of a pushed right-cone bead** is the bead of the direct image. -/
theorem normB_push (θ : ⦋n'⦌ ⟶ ⦋n⦌) (B : Flag (Lb.{u} n') q) (m : ℕ)
    (hm : (B.B (Fin.last q)).card = m + 1) (m'' : ℕ)
    (hm'' : ((B.image (lθ θ)).B (Fin.last q)).card = m'' + 1) :
    normB (m + 1) (ts.{u} (gB B m hm ≫ extT θ) (by
        change (extT θ).toOrderHom ((gB B m hm).toOrderHom _) = _
        rw [gB_last, extT_last])) (flD B m hm) =
      [beadD (B.image (lθ θ)) m'' hm''] := by
  classical
  set B'' := B.image (lθ θ) with hB''
  let W := Vt B'' (Fin.last q)
  have hW : W.card = m'' + 1 + 1 := card_VtL B'' m'' hm''
  have hmem : ∀ s, extF θ ((gB B m hm).toOrderHom s) ∈ W := fun s =>
    (mem_Vt_image θ B _ _).2 ⟨_, gB_mem B m hm s, rfl⟩
  -- the epi part
  let pF : Fin (m + 2) →o Fin (m'' + 2) :=
    ⟨fun s => (W.orderIsoOfFin hW).symm ⟨_, hmem s⟩, fun s t hst =>
      (W.orderIsoOfFin hW).symm.monotone (Subtype.mk_le_mk.2
        (extF_mono θ ((gB B m hm).toOrderHom.monotone hst)))⟩
  let p : ⦋m + 1⦌ ⟶ ⦋m'' + 1⦌ := SimplexCategory.mkHom pF
  have hp : ∀ s, (gB B'' m'' hm'').toOrderHom (p.toOrderHom s) =
      extF θ ((gB B m hm).toOrderHom s) := fun s => by
    change (W.orderEmbOfFin hW) ((W.orderIsoOfFin hW).symm ⟨_, hmem s⟩) = _
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hpsurj : Function.Surjective p.toOrderHom := by
    intro s''
    obtain ⟨z, hz, hz'⟩ := (mem_Vt_image θ B _ _).1 (gB_mem B'' m'' hm'' s'')
    obtain ⟨s, rfl⟩ := gB_surj B m hm hz
    exact ⟨s, gB_inj B'' m'' hm'' ((hp s).trans hz')⟩
  have : Epi p := SimplexCategory.epi_iff_surjective.2 hpsurj
  have hfac : gB B m hm ≫ extT θ = p ≫ gB B'' m'' hm'' := by
    ext s : 3
    exact (hp s).symm
  have hl1 : (gB B m hm ≫ extT θ).toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
    change (extT θ).toOrderHom ((gB B m hm).toOrderHom _) = _
    rw [gB_last, extT_last]
  have hl2 : (p ≫ gB B'' m'' hm'').toOrderHom (Fin.last (m + 1)) = Fin.last (n + 1) := by
    rw [← hfac]; exact hl1
  have hτ : ts.{u} (gB B m hm ≫ extT θ) hl1 =
      (RC.{u} n).map p.op (ts (gB B'' m'' hm'') (gB_last B'' m'' hm'')) := by
    rw [map_ts_pos _ _ _ hl2]
    exact ts_eq hfac _ _
  rw [hτ, normB_ep p (epi_zero p) (epi_last p)]
  have hF : (flD B m hm).push p (epi_zero p) (epi_last p) = flD B'' m'' hm'' := by
    refine Fl.ext' (funext fun t => Finset.ext fun s'' => ?_)
    rw [Fl.push_S, Finset.mem_image, mem_flD, mem_Vt_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rw [mem_flD] at hs
      exact ⟨_, hs, (hp s).symm⟩
    · rintro ⟨z, hz, hz'⟩
      obtain ⟨s, rfl⟩ := gB_surj B m hm (Vt_mono B (Fin.le_last t) hz)
      exact ⟨s, (mem_flD B m hm t s).2 hz, gB_inj B'' m'' hm'' ((hp s).trans hz')⟩
  rw [hF]
  exact normB_normal (beadD B'' m'' hm'') (beadD_normal B'' m'' hm'')

/-- **`𝔖Rⁿ(r0, r1) ≅ Sⁿ₊` is natural in `n`.** -/
theorem rconeHom_natural (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    rconeHom.{u} n' ≫ rhMap θ = flagMap (lθ θ) ≫ rconeHom.{u} n := by
  ext U B
  change (rhMap θ).app U (Φ (q := U.unop.len) B) = Φ (q := U.unop.len) (B.image (lθ θ))
  apply rh_ext_nf
  rw [nfF_Φ]
  refine (nfF_rhMap θ [beadD B (mB B) (hmB B)] (wD B (mB B) (hmB B)).2.2).trans ?_
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact normB_push θ B _ _ _ _

/-- The inverse comparison is natural as well. -/
theorem rconeIso_natural (θ : ⦋n'⦌ ⟶ ⦋n⦌) :
    rhMap θ ≫ (rconeIso.{u} n).hom = (rconeIso.{u} n').hom ≫ flagMap (lθ θ) := by
  change rhMap θ ≫ inv (rconeHom n) = inv (rconeHom n') ≫ flagMap (lθ θ)
  rw [IsIso.eq_inv_comp, ← Category.assoc, rconeHom_natural, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
