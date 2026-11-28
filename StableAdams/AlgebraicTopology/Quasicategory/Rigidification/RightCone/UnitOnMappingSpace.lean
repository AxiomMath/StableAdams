module

public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.Naturality
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.MappingSpaceComparison
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.LetterCalculus

@[expose] public section

/-!
# `cmpR` is the unit on right mapping spaces

For `E : SSet.{u}` and vertices `x, y`, the comparison `RigidifiedRightCone.cmpR E x y : Map^R_E(x, y) ⟶
R_{S₊}(𝔖E(x, y))` (through the rigidified right cone) equals the composite

  `Map^R_E(x, y) →(η_E)_* Map^R_{N_hc 𝔖E}(ηx, ηy) ≅ R_{S₊}(𝔖E(ηx, ηy)) = R_{S₊}(𝔖E(x, y))`

of the unit `η_E = RigidificationAdjunction.eta E`, the coherent identification `CoherentMapRes.rightMapIso` and
the transport `hKH : 𝔖E(ηx, ηy) = 𝔖E(x, y)` (`vtx_zero`).

* `mem_sv_chZ`: the chain of a cube point `z ∈ Qⁿ` (through `eCube` and `cubeIso`) has the vertex
  sets `{n + 1} ∪ ([n] ⊇ A_t(z) ∪ {0})`;
* `gen_unit`: the letter `(σ, 0, n + 1, chain z)` equals the bead letter of the normal flag
  `nf z` reindexed along `gB` (split at `cs r`, the left part lies in the constant initial face);
* **`cmpR_eq_unit`**.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

open StableAdams.SectionedFibrationClassification.Binerve (T lid lcomp)
open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
open StableAdams.SectionedFibrationClassification.CoherentMapRes (Lb lab Ps p0 pL pos idx eCube p0_le_pL p0_lt_pos pos_lt_pL
  pos_idx idx_pos eCube_val)
open StableAdams.SectionedFibrationClassification.Pinched (Flag nf rnf Aset mem_Aset mem_nf ival)
open StableAdams.SectionedFibrationClassification.CubeNerve (cubeIso cubePath)
open StableAdams.SectionedFibrationClassification.MappingSpace (RMap)

variable {n q : ℕ}

/-! ### The chain of a cube point -/

/-- The `q`-simplex of `T[n + 1](0, n + 1)` of a cube point `z ∈ Qⁿ_q`. -/
noncomputable abbrev chZ (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌)) :
    (EnrichedCategory.Hom (V := SSet.{u}) (⟨p0⟩ : T.{u} (n + 1)) ⟨pL⟩).obj (op ⦋q⦌) :=
  (cubeIso (p0_le_pL (n := n))).inv.app _ ((eCube.{u}).app _ z)

/-- `Finset.mem_insert` for an arbitrary decidability instance. -/
lemma mem_insert' {α : Type*} (inst : DecidableEq α) {s : Finset α} {a b : α} :
    a ∈ @insert _ _ (@Finset.instInsert α inst) b s ↔ a = b ∨ a ∈ s :=
  @Finset.mem_insert α inst s a b

lemma cs_bot : cs (⊥ : Lb.{u} n) = 0 := rfl

lemma cs_lab (i : Fin n) : cs (lab.{u} i) = (pos.{u} i).down := rfl

/-- **The vertex sets of the chain of a cube point.** -/
lemma mem_sv_chZ (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌)) (i : Fin (q + 1))
    (t : Fin (n + 2)) :
    t ∈ sv (chZ z) i ↔ t = Fin.last (n + 1) ∨ ∃ a, (a = ⊥ ∨ a ∈ Aset lab.{u} z i) ∧ cs a = t := by
  rw [mem_sv]
  change ULift.up t ∈ (cubePath (p0_le_pL (n := n)) {w | (SSet.stdSimplex.objEquiv
    (StableAdams.SectionedFibrationClassification.CubeNerve.cv ((eCube.{u}).app _ z) w)).toOrderHom i = 1}).I ↔ _
  constructor
  · rintro ((h | h) | ⟨w, hw, e⟩)
    · right
      refine ⟨⊥, Or.inl rfl, ?_⟩
      rw [cs_bot]; exact (congrArg ULift.down h).symm
    · left; exact congrArg ULift.down h
    · right
      refine ⟨lab (idx w), Or.inr ((mem_Aset _ _ _ _).2 ⟨idx w, hw, rfl⟩), ?_⟩
      rw [cs_lab, pos_idx]
      exact congrArg ULift.down e
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact Or.inl (Or.inr rfl)
    rcases ha with rfl | ha
    · exact Or.inl (Or.inl rfl)
    obtain ⟨k, hk, rfl⟩ := (mem_Aset _ _ _ _).1 ha
    refine Or.inr ⟨⟨pos k, p0_lt_pos.{u} k, pos_lt_pL.{u} k⟩, ?_, rfl⟩
    change ival (z (idx _)) i = 1
    rw [idx_pos]; exact hk

/-- The normal flag of a cube point. -/
noncomputable abbrev nfz (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌)) : Flag (Lb.{u} n) q :=
  nf lab.{u} z

lemma rnf_mem_chZ (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌)) :
    cs (nfz z).r ∈ sv (chZ z) 0 :=
  (mem_sv_chZ z 0 _).2 (Or.inr ⟨(nfz z).r, (mem_insert' _).1 ((mem_nf _ _ _ _).1 ((nfz z).r_mem 0)).1, rfl⟩)

lemma mem_Vt_nfz (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌)) (i : Fin (q + 1))
    (t : Fin (n + 2)) : t ∈ Vt (nfz z) i ↔ t ∈ sv (chZ z) i ∧ cs (nfz z).r ≤ t := by
  rw [mem_Vt, mem_sv_chZ]
  constructor
  · rintro (rfl | ⟨a, ha, rfl⟩)
    · exact ⟨Or.inl rfl, Fin.le_last _⟩
    · obtain ⟨ha, hr⟩ := (mem_nf _ _ _ _).1 ha
      exact ⟨Or.inr ⟨a, (mem_insert' _).1 ha, rfl⟩, cs_le_cs.2 hr⟩
  · rintro ⟨rfl | ⟨a, ha, rfl⟩, hr⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, (mem_nf _ _ _ _).2 ⟨(mem_insert' _).2 ha, cs_le_cs.1 hr⟩, rfl⟩

/-- The vertex sets of the image of a bead chain along `gB` are the sets `B_t ∪ {tip}`. -/
lemma sv_tf_flD (B : Flag (Lb.{u} n) q) (m : ℕ) (hm : (B.B (Fin.last q)).card = m + 1)
    (i : Fin (q + 1)) :
    sv (((tf (gB B m hm)).map _ _).app _ (ofFl.{u} (flD B m hm))) i = Vt B i := by
  rw [sv_tf, sv_ofFl]
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (mem_flD B m hm i s).1 hs
  · intro hy
    obtain ⟨s, hs⟩ := gB_surj B m hm (Vt_mono B (Fin.le_last i) hy)
    exact ⟨s, (mem_flD B m hm i s).2 (hs ▸ hy), hs⟩

/-! ### The letter of the unit -/

variable {E : SSet.{u}} {x y : E _⦋0⦌}

/-- **The letter of `η σ` on the chain of `z` is the bead letter of `nf z` reindexed along `gB`.** -/
theorem gen_unit (σ : (RMap x y).obj (op ⦋n⦌)) (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌))
    {x₁ y₁ : E _⦋0⦌}
    (h : vtx E σ.1 (⟨p0⟩ : T.{u} (n + 1)) = x₁ ∧ vtx E σ.1 (⟨pL⟩ : T.{u} (n + 1)) = y₁)
    (h' : vtx E (E.map (gB (nfz z) (mB (nfz z)) (hmB (nfz z))).op σ.1) (tO.{u} _ 0) = x₁ ∧
      vtx E (E.map (gB (nfz z) (mB (nfz z)) (hmB (nfz z))).op σ.1) (tO.{u} _ (Fin.last _)) = y₁) :
    gen (⟨⟨n + 1, σ.1, ⟨p0⟩, ⟨pL⟩, chZ z⟩, h⟩ : @Quiver.Hom (Q E q) _ x₁ y₁) =
      gen (⟨⟨mB (nfz z) + 1, E.map (gB (nfz z) (mB (nfz z)) (hmB (nfz z))).op σ.1, tO _ 0,
        tO _ (Fin.last _), ofFl (flD (nfz z) (mB (nfz z)) (hmB (nfz z)))⟩, h'⟩ :
          @Quiver.Hom (Q E q) _ x₁ y₁) := by
  set B := nfz z
  set g := gB B (mB B) (hmB B)
  rw [gen_split σ.1 (chZ z) (cs B.r) (rnf_mem_chZ z) h]
  obtain ⟨hxy, e⟩ := gen_initial σ (tO _ (⟨p0⟩ : T.{u} (n + 1)).as.down) (tO _ (cs B.r))
    (cs_ne_last _) (chL (chZ z) (cs B.r) (rnf_mem_chZ z)) ⟨h.1, rfl⟩
  rw [e, eqToHom_gen _ _ hxy]
  have h2 : vtx E σ.1 ((tf g).obj (tO _ 0)) = x₁ ∧ vtx E σ.1 ((tf g).obj (tO _ (Fin.last _))) = y₁ := by
    rw [← vtx_map, ← vtx_map]; exact h'
  rw [gen_reidx g σ.1 _ _ _ h' h2]
  have ha : tO.{u} (n + 1) (cs B.r) = (tf g).obj (tO _ 0) := by
    rw [tf_obj, gB_zero]
  have hb : tO.{u} (n + 1) (⟨pL⟩ : T.{u} (n + 1)).as.down = (tf g).obj (tO _ (Fin.last _)) := by
    rw [tf_obj, gB_last]
  refine gen_eq_of_sv ha hb (fun i => ?_) _ _
  rw [sv_tf_flD, sv_chR]
  ext t
  rw [Finset.mem_filter, mem_Vt_nfz]

/-! ### The two sides on a cube point -/

lemma vtx_T0 (z : E _⦋0⦌) (a : T.{u} 0) : vtx E z a = z := by
  obtain ⟨⟨a⟩⟩ := a
  obtain rfl : a = 0 := Fin.fin_one_eq_zero a
  exact vtx_zero z

/-- The vertices of a right-mapping simplex away from the tip are `x`. -/
lemma vtx_initial (σ : (RMap x y).obj (op ⦋n⦌)) (t : Fin (n + 2)) (ht : t ≠ Fin.last (n + 1)) :
    vtx E σ.1 (tO.{u} (n + 1) t) = x := by
  obtain ⟨t', rfl⟩ := Fin.exists_castSucc_eq.2 ht
  have e1 := vtx_map (StableAdams.SectionedFibrationClassification.MappingSpace.ini n) σ.1 (tO.{u} n t')
  rw [tf_obj, ini_apply] at e1
  rw [← e1, show E.map (StableAdams.SectionedFibrationClassification.MappingSpace.ini n).op σ.1 =
    E.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op x from σ.2.1, vtx_map]
  exact vtx_T0 x _

lemma vtx_ini0 (σ : (RMap x y).obj (op ⦋n⦌)) : vtx E σ.1 (tO.{u} (n + 1) 0) = x :=
  vtx_initial σ 0 (by simp)

lemma vtx_last (σ : (RMap x y).obj (op ⦋n⦌)) : vtx E σ.1 (tO.{u} (n + 1) (Fin.last _)) = y := σ.2.2

lemma rz_single {K : SSet.{u}} (b : NB K q) {x' y' : K _⦋0⦌} (h : Chn x' y' [b]) :
    rz [b] x' y' h = gen (⟨b.lt, h.1, h.2⟩ : @Quiver.Hom (Q K q) _ x' y') :=
  gen_eqToHom b.lt ⟨h.1, rfl⟩ h.2

/-- **The comparison through the right cone on the simplex of a flag.** -/
lemma rigHat_Φ (σ : (RMap x y).obj (op ⦋n⦌)) (B : Flag (Lb.{u} n) q)
    (h : vtx E (E.map (gB B (mB B) (hmB B)).op σ.1) (tO.{u} _ 0) = x ∧
      vtx E (E.map (gB B (mB B) (hmB B)).op σ.1) (tO.{u} _ (Fin.last _)) = y) :
    ((rigHat σ).app (op ⦋q⦌) (Φ B) : mkO E q x ⟶ mkO E q y) =
      gen (⟨⟨mB B + 1, E.map (gB B (mB B) (hmB B)).op σ.1, tO _ 0, tO _ (Fin.last _),
        ofFl (flD B (mB B) (hmB B))⟩, h⟩ : @Quiver.Hom (Q E q) _ x y) := by
  refine (homS_eqToHom_app (hatR_r0 σ) (hatR_r1 σ) _ q _).trans ?_
  have hc := (wD B (mB B) (hmB B)).2.2
  have e1 : (Φ B : mkO (RC.{u} n) q (r0 n) ⟶ mkO _ q (r1 n)) =
      gen (⟨(beadD B (mB B) (hmB B)).lt, hc.1, hc.2⟩ : @Quiver.Hom (Q (RC.{u} n) q) _ (r0 n) (r1 n)) :=
    rz_single _ hc
  have e2 : (((rigMap (hatR σ)).map (Rig.mk (r0 n)) (Rig.mk (r1 n))).app (op ⦋q⦌) (Φ B) :
      mkO E q ((hatR σ).app _ (r0 n)) ⟶ mkO E q ((hatR σ).app _ (r1 n))) =
      gen (pushE (hatR σ) (⟨(beadD B (mB B) (hmB B)).lt, hc.1, hc.2⟩ :
        @Quiver.Hom (Q (RC.{u} n) q) _ (r0 n) (r1 n))) := by
    rw [e1]; exact (rigData (hatR σ)).toFun_gen q _ _ _
  refine (congrArg (fun f => eqToHom _ ≫ f ≫ eqToHom _) e2).trans ?_
  exact eqToHom_gen_eqToHom _ _ (hatR_r0 σ).symm (hatR_r1 σ) _

/-- **The unit side on a cube point.** -/
lemma unit_cube (σ : (RMap x y).obj (op ⦋n⦌)) (z : (StableAdams.SectionedFibrationClassification.Pinched.cube.{u} n).obj (op ⦋q⦌))
    (h : vtx E σ.1 (⟨p0⟩ : T.{u} (n + 1)) = x ∧ vtx E σ.1 (⟨pL⟩ : T.{u} (n + 1)) = y)
    (hK : StableAdams.SectionedFibrationClassification.CoherentMapRes.KH ((eta E).app (op ⦋0⦌) x) ((eta E).app (op ⦋0⦌) y) =
      RE E x y) :
    ((eqToHom hK).app (op ⦋q⦌) ((StableAdams.SectionedFibrationClassification.CoherentMapRes.topK
        ((StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y).app (op ⦋n⦌) σ)).app (op ⦋q⦌)
        ((eCube.{u}).app (op ⦋q⦌) z)) : mkO E q x ⟶ mkO E q y) =
      gen (⟨⟨n + 1, σ.1, ⟨p0⟩, ⟨pL⟩, chZ z⟩, h⟩ : @Quiver.Hom (Q E q) _ x y) := by
  have e : StableAdams.SectionedFibrationClassification.CoherentMapRes.topK
      ((StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y).app (op ⦋n⦌) σ) ≫ eqToHom hK =
      (cubeIso (p0_le_pL (n := n))).inv ≫ (iota σ.1).map ⟨p0⟩ ⟨pL⟩ ≫
        eqToHom (hom_transport2 E h.1 h.2) := by
    change (((cubeIso (p0_le_pL (n := n))).inv ≫ (iota σ.1).map ⟨p0⟩ ⟨pL⟩ ≫ eqToHom _) ≫
      eqToHom _) ≫ eqToHom hK = _
    simp only [Category.assoc]
    exact congrArg _ (congrArg _ ((congrArg _ (eqToHom_trans _ _)).trans (eqToHom_trans _ _)))
  have e' := congrArg (fun f => f.app (op ⦋q⦌) ((eCube.{u}).app (op ⦋q⦌) z)) e
  refine Eq.trans (e' : _) ?_
  refine (homS_eqToHom_app h.1 h.2 _ q _).trans ?_
  change eqToHom _ ≫ gen _ ≫ eqToHom _ = _
  exact eqToHom_gen_eqToHom _ _ h.1.symm h.2 _

/-! ### The theorem -/

/-- The hom simplicial sets of `𝔖E` at `η x, η y` and at `x, y` agree. -/
lemma hKH (E : SSet.{u}) (x y : E _⦋0⦌) :
    StableAdams.SectionedFibrationClassification.CoherentMapRes.KH ((eta E).app (op ⦋0⦌) x) ((eta E).app (op ⦋0⦌) y) = RE E x y :=
  hom_transport2 E (vtx_zero x) (vtx_zero y)

/-- **`cmpR` is the unit on right mapping spaces**: the comparison through right cones is
`(η_E)_*` followed by the coherent identification `Map^R_{N_hc 𝔖E} ≅ R_{S₊} 𝔖E(ηx, ηy)` and the
transport `𝔖E(ηx, ηy) = 𝔖E(x, y)`. -/
theorem cmpR_eq_unit (E : SSet.{u}) (x y : E _⦋0⦌) :
    cmpR E x y = StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y ≫
      (StableAdams.SectionedFibrationClassification.CoherentMapRes.rightMapIso (x := (eta E).app (op ⦋0⦌) x)
        (y := (eta E).app (op ⦋0⦌) y)).hom ≫
      StableAdams.SectionedFibrationClassification.CoherentMapRes.RSpost.{u, u} (eqToHom (hKH E x y)) := by
  refine NatTrans.ext (funext fun U => ?_)
  ext σ
  apply ULift.ext
  obtain ⟨⟨n⟩⟩ := U
  change (rconeIso n).inv ≫ rigHat σ = StableAdams.SectionedFibrationClassification.CoherentMapRes.Phi
    ((StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y).app (op ⦋n⦌) σ) ≫ eqToHom (hKH E x y)
  apply StableAdams.SectionedFibrationClassification.CoherentMapRes.nfU_ext
  have hP := StableAdams.SectionedFibrationClassification.CoherentMapRes.nfU_Phi (O := Rig E)
    ((StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y).app (op ⦋n⦌) σ)
  refine NatTrans.ext (funext fun V => ConcreteCategory.hom_ext _ _ fun z => ?_)
  obtain ⟨⟨q⟩⟩ := V
  have hz := congrArg (fun f => f.app (op ⦋q⦌) z) hP
  change (rigHat σ).app _ (Φ (nfz z)) = (eqToHom (hKH E x y)).app _
    ((StableAdams.SectionedFibrationClassification.CoherentMapRes.Phi
      ((StableAdams.SectionedFibrationClassification.CoherentMapRes.rmapPost (eta E) x y).app (op ⦋n⦌) σ)).app _
        ((StableAdams.SectionedFibrationClassification.CoherentMapRes.nfU n).app _ z))
  refine Eq.trans ?_ (congrArg (fun w => (eqToHom (hKH E x y)).app (op ⦋q⦌) w) hz.symm)
  have h : vtx E σ.1 (⟨p0⟩ : T.{u} (n + 1)) = x ∧ vtx E σ.1 (⟨pL⟩ : T.{u} (n + 1)) = y :=
    ⟨vtx_ini0 σ, vtx_last σ⟩
  have h' : vtx E (E.map (gB (nfz z) (mB (nfz z)) (hmB (nfz z))).op σ.1) (tO.{u} _ 0) = x ∧
      vtx E (E.map (gB (nfz z) (mB (nfz z)) (hmB (nfz z))).op σ.1) (tO.{u} _ (Fin.last _)) = y := by
    rw [vtx_map, vtx_map, tf_obj, tf_obj, gB_zero, gB_last]
    refine ⟨?_, vtx_last σ⟩
    exact vtx_initial σ (cs (nfz z).r) (cs_ne_last _)
  exact (rigHat_Φ σ (nfz z) h').trans ((gen_unit σ z h h').symm.trans (unit_cube σ z h _).symm)

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
