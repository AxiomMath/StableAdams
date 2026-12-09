module

public import StableAdams.Topology.FiberBundle.Join.FiniteProduct
public import StableAdams.Topology.FiberBundle.Join.PrincipalCharts
import Mathlib.CategoryTheory.Countable
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.Compactness.CompactlyGenerated.KProductQuotientMap
import StableAdams.Topology.Compactness.CompactlyGenerated.OpenSubspace
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The semidirect product principal total space

Models.
* `Σ_n = Equiv.Perm (Fin n)` with the library's discrete topology, and
  its join bundle `EJ Σ_n → BJ Σ_n`.
* `ES G n = E_N ×ₖ E_Σ` (`kProd`), `S = BorelGroups.Wreath n G = N ⋊ Σ_n` (with its induced product
  topology), acting by `actS p (h, σ) = (ρ_{σ⁻¹}(e h), z σ)`, packaged as `MulAction Sᵐᵒᵖ (ES G n)`.
* `BS G n = ES G n / S`, the ordinary orbit quotient, with projection `projS` and the map
  `betaS : B_S → B_Σ`.
* Base charts: over `WS i = betaS ⁻¹' U_i`, `thetaHomeo i : WS i ≃ₜ U_i ×ₖ B_N`,
  `[e, z] ↦ ([z], [ρ_σ e])` with `z = s_i([z]) σ`.
* Principal charts: on the invariant open `TS i ι ⊆ E_S` (the inverse image of the open set
  `projS '' TS i ι`), `phiS i ι : TS i ι ≃ₜ (U_i ×ₖ U_ι) × S`, `(e, z) ↦ ((u, b), (h, σ))` with
  `z = s_i(u) σ`, `ρ_σ e = s_ι(b) h`.
* Naturality: `ESmap φ` applies `E_N φ` and fixes `E_Σ`; `wreathMap φ = φ^n ⋊ id`; `BSmap φ`.

Universe note: `Σ_n` and `E_Σ` live in `Type`; the `k`-product is formed with `u`-small compact
tests, and `E_Σ`, `B_Σ` are shown to be `tests.{u}`-generated from sequentiality of the pieces.
-/

open Set Topology StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite StableAdams.ArithmeticFractureSquare.TopJoin
  StableAdams.ArithmeticFractureSquare.SuspensionSmash StableAdams.ArithmeticFractureSquare.BorelGroups

set_option linter.unusedSectionVars false

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.ProductJoin

/-! ### Generic `k`-product facts -/

section KProdGeneric

variable {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- The point `(a, b)` of `X ×ₖ Y`. -/
def kmk (a : X) (b : Y) : kProd.{u} X Y := WithGeneratedByTopology.equiv.symm (a, b)

theorem kmk_equiv (p : kProd.{u} X Y) :
    kmk (WithGeneratedByTopology.equiv p).1 (WithGeneratedByTopology.equiv p).2 = p :=
  Equiv.symm_apply_apply _ _

instance t2Space_kProd [T2Space X] [T2Space Y] : T2Space (kProd.{u} X Y) :=
  T2Space.of_injective_continuous WithGeneratedByTopology.equiv.injective
    WithGeneratedByTopology.continuous_equiv

/-- Maps into a `k`-product from a `k`-space are continuous when both coordinates are. -/
theorem continuous_kmk {W : Type*} [TopologicalSpace W] [IsGeneratedBy tests.{u} W] {f : W → X}
    {g : W → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun w => (kmk (f w) (g w) : kProd.{u} X Y) :=
  continuous_symm_comp (hf.prodMk hg)

end KProdGeneric

/-! ### The join bundle of `Σ_n` in the test universe `u` -/

section Sigma

variable {n : ℕ}

instance uCompactlyGeneratedSpace_EJ_perm :
    UCompactlyGeneratedSpace.{u} (EJ (Equiv.Perm (Fin n))) := by
  have : UCompactlyGeneratedSpace.{u} (Rep (univ : Set ℕ) (Equiv.Perm (Fin n))) := inferInstance
  exact uCompactlyGeneratedSpace_of_coinduced continuous_mk rfl

instance isGeneratedBy_EJ_perm : IsGeneratedBy tests.{u} (EJ (Equiv.Perm (Fin n))) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace _

instance isGeneratedBy_BJ_perm : IsGeneratedBy tests.{u} (BJ (Equiv.Perm (Fin n))) :=
  isGeneratedBy_of_isQuotientMap isQuotientMap_projBJ

instance isGeneratedBy_UB_perm (i : ℕ) :
    IsGeneratedBy tests.{u} (UB (G := Equiv.Perm (Fin n)) i) :=
  isGeneratedBy_of_isOpen (isOpen_UB i)

instance t2Space_BJ_perm : T2Space (BJ (Equiv.Perm (Fin n))) := t2Space_BJ

instance t2Space_UB_perm (i : ℕ) : T2Space (UB (G := Equiv.Perm (Fin n)) i) := inferInstance

end Sigma

/-! ### The total space and the action -/

variable (G : Type u) [TopologicalSpace G] [Group G] (n : ℕ)

/-- `E_S = E_N ×ₖ E_Σ`. -/
abbrev ES : Type u := kProd.{u} (EN G n) (EJ (Equiv.Perm (Fin n)))

variable {G n}

/-- The point `(e, z)` of `E_S`. -/
def mkS (e : EN G n) (z : EJ (Equiv.Perm (Fin n))) : ES G n := kmk e z

/-- The `E_N` coordinate. -/
def fstS (p : ES G n) : EN G n := (WithGeneratedByTopology.equiv p).1

/-- The `E_Σ` coordinate. -/
def sndS (p : ES G n) : EJ (Equiv.Perm (Fin n)) := (WithGeneratedByTopology.equiv p).2

@[simp] theorem fstS_mkS (e : EN G n) (z : EJ (Equiv.Perm (Fin n))) : fstS (mkS e z) = e := rfl

@[simp] theorem sndS_mkS (e : EN G n) (z : EJ (Equiv.Perm (Fin n))) : sndS (mkS e z) = z := rfl

theorem mkS_fstS_sndS (p : ES G n) : mkS (fstS p) (sndS p) = p := kmk_equiv p

theorem continuous_fstS : Continuous (fstS : ES G n → EN G n) := continuous_kProd_fst

theorem continuous_sndS : Continuous (sndS : ES G n → EJ (Equiv.Perm (Fin n))) :=
  continuous_kProd_snd

theorem kPiPerm_kPiPerm_inv {Y : Type u} [TopologicalSpace Y] (σ : Equiv.Perm (Fin n))
    (x : KPi Y n) : kPiPerm n σ (kPiPerm n σ⁻¹ x) = x := by
  change kPiPerm n (σ * σ⁻¹) x = x
  rw [mul_inv_cancel]; rfl

theorem kPiPerm_inv_kPiPerm {Y : Type u} [TopologicalSpace Y] (σ : Equiv.Perm (Fin n))
    (x : KPi Y n) : kPiPerm n σ⁻¹ (kPiPerm n σ x) = x := by
  change kPiPerm n (σ⁻¹ * σ) x = x
  rw [inv_mul_cancel]; rfl

/-- The right action `(e, z) · (h, σ) = (ρ_{σ⁻¹}(e h), z σ)`. -/
def actS (p : ES G n) (x : Wreath n G) : ES G n :=
  mkS (kPiPerm n x.right⁻¹ (actN (fstS p) x.left)) (rightAct (sndS p) x.right)

theorem actS_mul (p : ES G n) (x y : Wreath n G) : actS (actS p x) y = actS p (x * y) := by
  unfold actS
  simp only [fstS_mkS, sndS_mkS]
  congr 1
  · funext i
    change rightAct (rightAct (KPi.toPi _ n (fstS p) (x.right (y.right i)))
        (x.left (x.right (y.right i)))) (y.left (y.right i)) =
      rightAct (KPi.toPi _ n (fstS p) (x.right (y.right i)))
        (x.left (x.right (y.right i)) * y.left (x.right.symm (x.right (y.right i))))
    rw [Equiv.symm_apply_apply, rightAct_mul]
  · exact (rightAct_mul _ _ _).symm

theorem actS_one (p : ES G n) : actS p 1 = p := by
  unfold actS
  change mkS (kPiPerm n 1 (actN (fstS p) 1)) (rightAct (sndS p) 1) = p
  rw [actN_one, rightAct, op_one, one_smul]
  exact mkS_fstS_sndS p

/-- The right action of `S` as a `MulAction` of `Sᵐᵒᵖ`. -/
instance : MulAction (Wreath n G)ᵐᵒᵖ (ES G n) where
  smul x p := actS p x.unop
  one_smul p := actS_one p
  mul_smul a b p := (actS_mul p b.unop a.unop).symm

theorem op_smul_eq_actS (x : Wreath n G) (p : ES G n) : op x • p = actS p x := rfl

theorem actS_inl (e : EN G n) (z : EJ (Equiv.Perm (Fin n))) (h : Fin n → G) :
    actS (mkS e z) (SemidirectProduct.inl h) = mkS (actN e h) z := by
  unfold actS
  change mkS (kPiPerm n 1 (actN e h)) (rightAct z 1) = mkS (actN e h) z
  rw [rightAct, op_one, one_smul]; rfl

section Topology

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

theorem continuous_wreath_left : Continuous fun x : Wreath n G => x.left :=
  continuous_fst.comp wreathHomeomorphProd.continuous

theorem continuous_wreath_right : Continuous fun x : Wreath n G => x.right :=
  continuous_snd.comp wreathHomeomorphProd.continuous

theorem continuous_kPiPerm_uncurry {Y : Type u} [TopologicalSpace Y] :
    Continuous fun q : Equiv.Perm (Fin n) × KPi Y n => kPiPerm n q.1 q.2 :=
  continuous_prod_of_discrete_left.2 fun σ => continuous_kPiPerm n σ

/-- **Joint continuity of the action** `E_S × S → E_S`. -/
theorem continuous_actS : Continuous fun q : ES G n × Wreath n G => actS q.1 q.2 := by
  have : IsGeneratedBy tests.{u} (ES G n × Wreath n G) := isGeneratedBy_prod _
  have hg : Continuous fun q : ES G n × Wreath n G =>
      (kPiPerm n q.2.right⁻¹ (actN (fstS q.1) q.2.left), rightAct (sndS q.1) q.2.right) := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_kPiPerm_uncurry.comp (Continuous.prodMk
        ((continuous_of_discreteTopology (f := fun s : Equiv.Perm (Fin n) => s⁻¹)).comp
          (continuous_wreath_right.comp continuous_snd))
        (continuous_actN.comp (Continuous.prodMk (continuous_fstS.comp continuous_fst)
          (continuous_wreath_left.comp continuous_snd))))
    · exact continuous_rightAct.comp (Continuous.prodMk (continuous_sndS.comp continuous_fst)
        (continuous_wreath_right.comp continuous_snd))
  exact continuous_symm_comp hg

instance : ContinuousConstSMul (Wreath n G)ᵐᵒᵖ (ES G n) :=
  ⟨fun _ => continuous_actS.comp (continuous_id.prodMk continuous_const)⟩

end Topology

/-! ### The orbit quotient `B_S` -/

variable (G n) in
/-- `B_S = E_S / S`, the ordinary orbit quotient. -/
abbrev BS : Type u := Quotient (MulAction.orbitRel (Wreath n G)ᵐᵒᵖ (ES G n))

variable (G n) in
/-- The projection `E_S → B_S`. -/
def projS : ES G n → BS G n := Quotient.mk _

theorem isQuotientMap_projS : IsQuotientMap (projS G n) := isQuotientMap_quotient_mk'

theorem continuous_projS : Continuous (projS G n) := isQuotientMap_projS.continuous

theorem projS_actS (p : ES G n) (x : Wreath n G) : projS G n (actS p x) = projS G n p :=
  Quotient.sound ⟨op x, rfl⟩

theorem projS_eq_projS_iff {p p' : ES G n} :
    projS G n p = projS G n p' ↔ ∃ x : Wreath n G, actS p' x = p := by
  refine ⟨fun h => ?_, fun ⟨x, hx⟩ => hx ▸ projS_actS p' x⟩
  obtain ⟨x, hx⟩ := Quotient.exact h
  exact ⟨x.unop, hx⟩

/-- The map `B_S → B_Σ`, `[e, z] ↦ [z]`. -/
def betaS : BS G n → BJ (Equiv.Perm (Fin n)) :=
  Quotient.lift (fun p => projBJ (sndS p)) fun a b ⟨x, hx⟩ => by
    rw [← hx]; exact projBJ_rightAct _ _

theorem betaS_projS (p : ES G n) : betaS (projS G n p) = projBJ (sndS p) := rfl

theorem continuous_betaS : Continuous (betaS : BS G n → BJ (Equiv.Perm (Fin n))) :=
  continuous_quot_lift _ (continuous_projBJ.comp continuous_sndS)

/-- The base chart domain `W_i = β⁻¹ U_i ⊆ B_S`. -/
def WS (i : ℕ) : Set (BS G n) := betaS ⁻¹' UB (G := Equiv.Perm (Fin n)) i

theorem isOpen_WS (i : ℕ) : IsOpen (WS (G := G) (n := n) i) :=
  (isOpen_UB i).preimage continuous_betaS

/-! ### The normalized coordinates -/

/-- The permutation coordinate `σ` with `z = s_i([z]) σ` (and `1` off `{t_i > 0}`). -/
def sigS (i : ℕ) (p : ES G n) : Equiv.Perm (Fin n) :=
  if h : 0 < wtJ (sndS p) i then (labJ i ⟨sndS p, h⟩)⁻¹ else 1

theorem sigS_of_pos (i : ℕ) (p : ES G n) (h : 0 < wtJ (sndS p) i) :
    sigS i p = (labJ i ⟨sndS p, h⟩)⁻¹ := by simp [sigS, h]

theorem sndS_eq (i : ℕ) (p : ES G n) (h : 0 < wtJ (sndS p) i) :
    sndS p = rightAct (secB i ⟨projBJ (sndS p), h⟩) (sigS i p) := by
  rw [sigS_of_pos i p h, secB_projBJ i _ h, ← rightAct_mul, mul_inv_cancel, rightAct, op_one,
    one_smul]

theorem wtJ_sndS_actS (p : ES G n) (x : Wreath n G) : wtJ (sndS (actS p x)) = wtJ (sndS p) :=
  wtJ_rightAct _ _

theorem sigS_actS (i : ℕ) (p : ES G n) (h : 0 < wtJ (sndS p) i) (x : Wreath n G) :
    sigS i (actS p x) = sigS i p * x.right := by
  have h' : 0 < wtJ (sndS (actS p x)) i := by rw [wtJ_sndS_actS]; exact h
  rw [sigS_of_pos i _ h', sigS_of_pos i p h]
  change (labJ i ⟨rightAct (sndS p) x.right, _⟩)⁻¹ = _
  rw [labJ_rightAct i _ h, mul_inv_rev, inv_inv]

theorem sigS_secB_one (i : ℕ) (e : EN G n) (u : UB (G := Equiv.Perm (Fin n)) i) :
    sigS i (mkS e (secB i u)) = 1 := by
  have h : 0 < wtJ (sndS (mkS e (secB i u))) i := secB_pos i u
  rw [sigS_of_pos i _ h]
  change (labJ i ⟨secB i u, _⟩)⁻¹ = 1
  rw [labJ_secB, inv_one]

/-- The normalized product coordinate `[ρ_σ e] ∈ B_N`. -/
def thetaFun (i : ℕ) (p : ES G n) : BN G n := projN G n (kPiPerm n (sigS i p) (fstS p))

theorem thetaFun_actS (i : ℕ) (p : ES G n) (h : 0 < wtJ (sndS p) i) (x : Wreath n G) :
    thetaFun i (actS p x) = thetaFun i p := by
  unfold thetaFun
  rw [sigS_actS i p h x, kPiPerm_mul]
  change projN G n (kPiPerm n (sigS i p) (kPiPerm n x.right (kPiPerm n x.right⁻¹
    (actN (fstS p) x.left)))) = _
  rw [kPiPerm_kPiPerm_inv, kPiPerm_actN, projN_actN]

/-- A chosen lift `B_N → E_N`. -/
def liftN (b : BN G n) : EN G n := KPi.ofPi _ n fun k => (KPi.toPi _ n b k).out

theorem projN_liftN (b : BN G n) : projN G n (liftN b) = b := funext fun _ => projBJ_out _

section Charts

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

theorem continuous_sigS_restrict (i : ℕ) :
    Continuous fun p : {p : ES G n // 0 < wtJ (sndS p) i} => sigS i p.1 := by
  have : (fun p : {p : ES G n // 0 < wtJ (sndS p) i} => sigS i p.1) =
      fun p => (labJ i ⟨sndS p.1, p.2⟩)⁻¹ := funext fun p => sigS_of_pos i p.1 p.2
  rw [this]
  exact (continuous_of_discreteTopology (f := fun s : Equiv.Perm (Fin n) => s⁻¹)).comp
    ((continuous_labJ i).comp ((continuous_sndS.comp continuous_subtype_val).subtype_mk _))

theorem continuous_thetaFun_restrict (i : ℕ) :
    Continuous fun p : {p : ES G n // 0 < wtJ (sndS p) i} => thetaFun i p.1 :=
  continuous_projN.comp (continuous_kPiPerm_uncurry.comp ((continuous_sigS_restrict i).prodMk
    (continuous_fstS.comp continuous_subtype_val)))

/-! ### The base charts `W_i ≃ₜ U_i ×ₖ B_N` -/

/-- `[e, z] ↦ [ρ_σ e]` on `B_S` (through a chosen representative). -/
def thetaB (i : ℕ) (w : BS G n) : BN G n := thetaFun i w.out

theorem thetaB_projS (i : ℕ) (p : ES G n) (h : 0 < wtJ (sndS p) i) :
    thetaB i (projS G n p) = thetaFun i p := by
  obtain ⟨x, hx⟩ := projS_eq_projS_iff.1 (Quotient.out_eq (projS G n p))
  unfold thetaB
  rw [← hx, thetaFun_actS i p h]

/-- The base chart `W_i → U_i ×ₖ B_N`, `[e, z] ↦ ([z], [ρ_σ e])`. -/
def thetaBar (i : ℕ) (w : WS (G := G) (n := n) i) :
    kProd.{u} (UB (G := Equiv.Perm (Fin n)) i) (BN G n) :=
  kmk ⟨betaS w.1, w.2⟩ (thetaB i w.1)

/-- Its inverse `(u, b) ↦ [e, s_i(u)]` for any `e` over `b`. -/
def psiFun (i : ℕ) (q : kProd.{u} (UB (G := Equiv.Perm (Fin n)) i) (BN G n)) :
    WS (G := G) (n := n) i :=
  ⟨projS G n (mkS (liftN (WithGeneratedByTopology.equiv q).2)
      (secB i (WithGeneratedByTopology.equiv q).1)), by
    show projBJ (secB i _) ∈ UB i
    rw [projBJ_secB]; exact (WithGeneratedByTopology.equiv q).1.2⟩

theorem projS_mkS_liftN (i : ℕ) (e : EN G n) (u : UB (G := Equiv.Perm (Fin n)) i) :
    projS G n (mkS (liftN (projN G n e)) (secB i u)) = projS G n (mkS e (secB i u)) := by
  obtain ⟨h, hh⟩ := projN_eq_projN_iff.1 (projN_liftN (projN G n e))
  rw [← hh, ← actS_inl, projS_actS]

theorem continuous_thetaBar (i : ℕ) : Continuous (thetaBar (G := G) (n := n) i) := by
  refine ((isQuotientMap_projS (G := G) (n := n)).restrictPreimage_isOpen
    (isOpen_WS i)).continuous_iff.2 ?_
  have : IsGeneratedBy tests.{u} (projS G n ⁻¹' WS (G := G) (n := n) i) :=
    isGeneratedBy_of_isOpen ((isOpen_WS i).preimage continuous_projS)
  have e : thetaBar i ∘ (WS (G := G) (n := n) i).restrictPreimage (projS G n) =
      fun p => kmk (⟨projBJ (sndS p.1), p.2⟩ : UB (G := Equiv.Perm (Fin n)) i)
        (thetaFun i p.1) := by
    funext p
    show kmk _ (thetaB i (projS G n p.1)) = _
    rw [thetaB_projS i p.1 p.2]; rfl
  rw [e]
  exact continuous_kmk (((continuous_projBJ.comp continuous_sndS).comp
    continuous_subtype_val).subtype_mk _)
      ((continuous_thetaFun_restrict i).comp (f := fun p : projS G n ⁻¹' WS i =>
        (⟨p.1, p.2⟩ : {p : ES G n // 0 < wtJ (sndS p) i})) (continuous_subtype_val.subtype_mk _))

theorem continuous_psiFun (i : ℕ) : Continuous (psiFun (G := G) (n := n) i) := by
  have hq := isQuotientMap_kProdMap_id_left.{u} (T := UB (G := Equiv.Perm (Fin n)) i)
    (q := (⟨projN G n, continuous_projN⟩ : C(EN G n, BN G n))) isQuotientMap_projN
  refine hq.continuous_iff.2 ?_
  have e : psiFun i ∘ kProdMap.{u} (ContinuousMap.id _)
      (⟨projN G n, continuous_projN⟩ : C(EN G n, BN G n)) =
      fun r => ⟨projS G n (mkS (WithGeneratedByTopology.equiv r).2
        (secB i (WithGeneratedByTopology.equiv r).1)), by
          show projBJ (secB i _) ∈ UB i
          rw [projBJ_secB]; exact (WithGeneratedByTopology.equiv r).1.2⟩ := by
    funext r
    exact Subtype.ext (projS_mkS_liftN i _ _)
  rw [e]
  refine Continuous.subtype_mk (continuous_projS.comp ?_) _
  exact continuous_kmk continuous_kProd_snd ((continuous_secB i).comp continuous_kProd_fst)

theorem thetaBar_psiFun (i : ℕ) (q : kProd.{u} (UB (G := Equiv.Perm (Fin n)) i) (BN G n)) :
    thetaBar i (psiFun (G := G) i q) = q := by
  obtain ⟨⟨u, b⟩, rfl⟩ := WithGeneratedByTopology.equiv.symm.surjective q
  have hpos : 0 < wtJ (sndS (mkS (liftN b) (secB i u) : ES G n)) i := secB_pos i u
  have h1 : thetaB i (projS G n (mkS (liftN b) (secB i u))) = b := by
    rw [thetaB_projS i _ hpos]
    unfold thetaFun
    rw [sigS_secB_one]
    exact projN_liftN b
  change kmk (⟨projBJ (secB i u), _⟩ : UB (G := Equiv.Perm (Fin n)) i)
    (thetaB i (projS G n (mkS (liftN b) (secB i u)))) = kmk u b
  rw [h1]
  congr 1
  exact Subtype.ext (projBJ_secB i u)

theorem psiFun_thetaBar (i : ℕ) (w : WS (G := G) (n := n) i) : psiFun i (thetaBar i w) = w := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨p, rfl⟩ := Quotient.mk_surjective w
  have hp : 0 < wtJ (sndS p) i := hw
  refine Subtype.ext ?_
  change projS G n (mkS (liftN (thetaB i (projS G n p))) (secB i ⟨projBJ (sndS p), hp⟩)) =
    projS G n p
  rw [thetaB_projS i p hp]
  unfold thetaFun
  rw [projS_mkS_liftN, ← projS_actS _ (SemidirectProduct.inr (sigS i p))]
  congr 1
  unfold actS
  change mkS (kPiPerm n (sigS i p)⁻¹ (actN (kPiPerm n (sigS i p) (fstS p)) 1))
    (rightAct (secB i ⟨projBJ (sndS p), hp⟩) (sigS i p)) = p
  rw [actN_one, kPiPerm_inv_kPiPerm, ← sndS_eq i p hp]
  exact mkS_fstS_sndS p

/-- **The base chart** `W_i ≃ₜ U_i ×ₖ B_N`. -/
def thetaHomeo (i : ℕ) : WS (G := G) (n := n) i ≃ₜ
    kProd.{u} (UB (G := Equiv.Perm (Fin n)) i) (BN G n) where
  toFun := thetaBar i
  invFun := psiFun i
  left_inv := psiFun_thetaBar i
  right_inv := thetaBar_psiFun i
  continuous_toFun := continuous_thetaBar i
  continuous_invFun := continuous_psiFun i

/-! ### Hausdorff and compactly generated -/

/-- **`B_S` is Hausdorff.** -/
instance t2Space_BS : T2Space (BS G n) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hb : betaS x = betaS y
  · obtain ⟨i, hi⟩ := exists_mem_UB (betaS x)
    have hy : betaS y ∈ UB (G := Equiv.Perm (Fin n)) i := hb ▸ hi
    have : T2Space (WS (G := G) (n := n) i) := (thetaHomeo i).isEmbedding.t2Space
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation
      (x := (⟨x, hi⟩ : WS (G := G) (n := n) i)) (y := ⟨y, hy⟩)
      fun h => hxy (congrArg Subtype.val h)
    exact ⟨Subtype.val '' U, Subtype.val '' V, (isOpen_WS i).isOpenMap_subtype_val _ hU,
      (isOpen_WS i).isOpenMap_subtype_val _ hV, ⟨_, hxU, rfl⟩, ⟨_, hyV, rfl⟩,
      (Set.disjoint_image_iff Subtype.val_injective).2 hUV⟩
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hb
    exact ⟨betaS ⁻¹' U, betaS ⁻¹' V, hU.preimage continuous_betaS,
      hV.preimage continuous_betaS, hxU, hyV, hUV.preimage _⟩

end Charts

instance isGeneratedBy_BS : IsGeneratedBy tests.{u} (BS G n) :=
  isGeneratedBy_of_isQuotientMap isQuotientMap_projS

/-! ### The principal charts -/

/-! ### Hausdorff, generated, contractible total space -/

theorem t2Space_ES [T2Space G] : T2Space (ES G n) := inferInstance

theorem isGeneratedBy_ES : IsGeneratedBy tests.{u} (ES G n) := inferInstance

/-! ### Naturality for `φ^n ⋊ id` -/

end StableAdams.ArithmeticFractureSquare.ProductJoin
