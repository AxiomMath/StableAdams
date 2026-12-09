module

public import StableAdams.Topology.Homotopy.MappingCylinder.EndpointSlide
public import StableAdams.Topology.Homotopy.Telescope.ObjectwiseHomotopyEquiv
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Double mapping cylinders under a change of the left attaching map
-/

open unitInterval StableAdams.ArithmeticFractureSquare.Telescope

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels

open PathFamily PathFamilyHomotopy

variable {A X X' B W : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace B]

/-! ### Endpoint-fixed homotopies constant after a map on a parameter locus -/

section QCalc

variable {P Z : Type*} [TopologicalSpace P] [TopologicalSpace Z] {q : Z → W} {L : Set P}
  {c : P → W}

/-- `q ∘ α` is constantly `c p` at parameters `p ∈ L`. -/
def PathFamily.QConst (q : Z → W) (L : Set P) (c : P → W) {y₀ y₁ : P → Z}
    (α : PathFamily P Z y₀ y₁) : Prop :=
  ∀ p ∈ L, ∀ t, q (α.ev (p, t)) = c p

/-- An endpoint-fixed homotopy `α ≃ β` which, after `q`, is constantly `c p` at `p ∈ L`. -/
def QHtpc (q : Z → W) (L : Set P) (c : P → W) {y₀ y₁ : P → Z} (α β : PathFamily P Z y₀ y₁) :
    Prop :=
  ∃ Φ : PathFamilyHomotopy α β, ∀ p ∈ L, ∀ t s, q (Φ.ev (p, t, s)) = c p

variable {y₀ y₁ y₂ y₃ : P → Z}

theorem PathFamily.QConst.trans {α : PathFamily P Z y₀ y₁} {β : PathFamily P Z y₁ y₂}
    (hα : α.QConst q L c) (hβ : β.QConst q L c) : (α.trans β).QConst q L c := by
  intro p hp t
  by_cases h : (t : ℝ) ≤ 1 / 2
  · rw [trans_ev_of_le _ _ _ h]; exact hα p hp _
  · rw [trans_ev_of_ge _ _ _ (by linarith)]; exact hβ p hp _

theorem PathFamily.QConst.symm {α : PathFamily P Z y₀ y₁} (hα : α.QConst q L c) :
    α.symm.QConst q L c :=
  fun p hp _ => hα p hp _

theorem PathFamily.QConst.empty (α : PathFamily P Z y₀ y₁) : α.QConst q ∅ c :=
  fun _ h => absurd h (Set.notMem_empty _)

namespace QHtpc

theorem refl {α : PathFamily P Z y₀ y₁} (hα : α.QConst q L c) : QHtpc q L c α α :=
  ⟨PathFamilyHomotopy.refl α, fun p hp t _ => hα p hp t⟩

theorem symm {α β : PathFamily P Z y₀ y₁} (h : QHtpc q L c α β) : QHtpc q L c β α := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨Φ.symm, fun p hp t s => hΦ p hp t _⟩

theorem trans {α β γ : PathFamily P Z y₀ y₁} (h : QHtpc q L c α β) (h' : QHtpc q L c β γ) :
    QHtpc q L c α γ := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := h'
  refine ⟨Φ.trans Ψ, fun p hp t s => ?_⟩
  simp only [PathFamilyHomotopy.trans, ContinuousMap.coe_mk]
  split_ifs
  · exact hΦ p hp _ _
  · exact hΨ p hp _ _

theorem congr {α α' : PathFamily P Z y₀ y₁} {β β' : PathFamily P Z y₁ y₂}
    (h : QHtpc q L c α α') (h' : QHtpc q L c β β') :
    QHtpc q L c (α.trans β) (α'.trans β') := by
  obtain ⟨Φ, hΦ⟩ := h
  obtain ⟨Ψ, hΨ⟩ := h'
  refine ⟨Φ.transCongr Ψ, fun p hp t s => ?_⟩
  simp only [PathFamilyHomotopy.transCongr, ContinuousMap.coe_mk]
  split_ifs
  · exact hΦ p hp _ _
  · exact hΨ p hp _ _

theorem congrLeft {α α' : PathFamily P Z y₀ y₁} (h : QHtpc q L c α α')
    {β : PathFamily P Z y₁ y₂} (hβ : β.QConst q L c) : QHtpc q L c (α.trans β) (α'.trans β) :=
  h.congr (refl hβ)

theorem congrRight {α : PathFamily P Z y₀ y₁} (hα : α.QConst q L c)
    {β β' : PathFamily P Z y₁ y₂} (h : QHtpc q L c β β') :
    QHtpc q L c (α.trans β) (α.trans β') :=
  (refl hα).congr h

theorem assoc {α : PathFamily P Z y₀ y₁} {β : PathFamily P Z y₁ y₂} {γ : PathFamily P Z y₂ y₃}
    (hα : α.QConst q L c) (hβ : β.QConst q L c) (hγ : γ.QConst q L c) :
    QHtpc q L c ((α.trans β).trans γ) (α.trans (β.trans γ)) :=
  ⟨PathFamilyHomotopy.assoc α β γ, fun p hp _ _ => ((hα.trans hβ).trans hγ) p hp _⟩

theorem ofEv {w₀ w₁ : P → Z} {α β : PathFamily P Z y₀ y₁} {α' β' : PathFamily P Z w₀ w₁}
    (h : QHtpc q L c α β) (hα : ∀ z t, α'.ev (z, t) = α.ev (z, t))
    (hβ : ∀ z t, β'.ev (z, t) = β.ev (z, t)) : QHtpc q L c α' β' := by
  obtain ⟨Φ, hΦ⟩ := h
  exact ⟨PathFamilyHomotopy.ofEv Φ hα hβ, hΦ⟩

/-- `ᾱ * (α * β) ≃ β`. -/
theorem symm_cancel {α : PathFamily P Z y₀ y₁} {β : PathFamily P Z y₁ y₂}
    (hα : α.QConst q L c) (hβ : β.QConst q L c) :
    QHtpc q L c (α.symm.trans (α.trans β)) β :=
  (assoc hα.symm hα hβ).symm.trans <|
    (congrLeft ⟨symmTrans α, fun p hp _ _ => hα.symm p hp _⟩ hβ).trans
      ⟨leftUnitor β, fun p hp _ _ => hβ p hp _⟩

/-- `α * (ᾱ * β) ≃ β`. -/
theorem cancel_symm {α : PathFamily P Z y₁ y₀} {β : PathFamily P Z y₁ y₂}
    (hα : α.QConst q L c) (hβ : β.QConst q L c) :
    QHtpc q L c (α.trans (α.symm.trans β)) β :=
  (assoc hα hα.symm hβ).symm.trans <|
    (congrLeft ⟨transSymm α, fun p hp _ _ => hα p hp _⟩ hβ).trans
      ⟨leftUnitor β, fun p hp _ _ => hβ p hp _⟩

end QHtpc

end QCalc

/-! ### Homotopies of cylinder maps from homotopies of cylinder path families -/

section Glue

variable {Z : Type*} [TopologicalSpace Z] {a : C(A, X)} {i : C(A, B)} {u : C(X, Z)}
  {v : C(B, Z)} {y₀ y₁ : A → Z} {α β : PathFamily A Z y₀ y₁}

/-- The glued map `M(a, i) × I → Z`: `u` on `X`, `v` on `B`, and the path homotopy on the
cylinder, all constant in the homotopy parameter off the cylinder. -/
def cylGlue (Φ : PathFamilyHomotopy α β) (h0 : ∀ z, y₀ z = u (a z))
    (h1 : ∀ z, y₁ z = v (i z)) : C(Cyl a i × I, Z) :=
  Cyl.descHomotopy (T := I) (u.comp ContinuousMap.fst) (v.comp ContinuousMap.fst)
    ⟨fun q => Φ.ev (q.1.1, q.1.2, q.2), by fun_prop⟩
    (fun z t => (Φ.source z t).trans (h0 z)) (fun z t => (Φ.target z t).trans (h1 z))

variable {f g : C(Cyl a i, Z)}

/-- An endpoint-fixed homotopy of cylinder path families, with fixed vertex maps, is a homotopy
of the cylinder maps. -/
def Cyl.pathHomotopy (Φ : PathFamilyHomotopy α β) (h0 : ∀ z, y₀ z = u (a z))
    (h1 : ∀ z, y₁ z = v (i z)) (hfX : ∀ x, f (jX a i x) = u x)
    (hfA : ∀ p, f (cyl a i p) = α.ev p) (hfB : ∀ b, f (jB a i b) = v b)
    (hgX : ∀ x, g (jX a i x) = u x) (hgA : ∀ p, g (cyl a i p) = β.ev p)
    (hgB : ∀ b, g (jB a i b) = v b) : ContinuousMap.Homotopy f g :=
  homotopyOfProd (cylGlue Φ h0 h1)
    (fun m => by
      induction m using Quot.ind with
      | mk e =>
        rcases e with x | ⟨z, s⟩ | b
        · exact (hfX x).symm
        · exact (Φ.start z s).trans (hfA (z, s)).symm
        · exact (hfB b).symm)
    (fun m => by
      induction m using Quot.ind with
      | mk e =>
        rcases e with x | ⟨z, s⟩ | b
        · exact (hgX x).symm
        · exact (Φ.finish z s).trans (hgA (z, s)).symm
        · exact (hgB b).symm)

theorem Cyl.pathHomotopy_jX (Φ : PathFamilyHomotopy α β) (h0 h1 hfX hfA hfB hgX hgA hgB)
    (t : I) (x : X) :
    Cyl.pathHomotopy (f := f) (g := g) (u := u) (v := v) Φ h0 h1 hfX hfA hfB hgX hgA hgB (t, jX a i x) = u x :=
  rfl

theorem Cyl.pathHomotopy_jB (Φ : PathFamilyHomotopy α β) (h0 h1 hfX hfA hfB hgX hgA hgB)
    (t : I) (b : B) :
    Cyl.pathHomotopy (f := f) (g := g) (u := u) (v := v) Φ h0 h1 hfX hfA hfB hgX hgA hgB (t, jB a i b) = v b :=
  rfl

theorem Cyl.pathHomotopy_cyl (Φ : PathFamilyHomotopy α β) (h0 h1 hfX hfA hfB hgX hgA hgB)
    (t : I) (z : A) (s : I) :
    Cyl.pathHomotopy (f := f) (g := g) (u := u) (v := v) Φ h0 h1 hfX hfA hfB hgX hgA hgB (t, cyl a i (z, s)) =
      Φ.ev (z, s, t) :=
  rfl

/-- Maps out of the reduced cylinder from maps out of the unreduced one constant on the
collapsed locus. -/
def RedCyl.lift (z₀ : A) (f : C(Cyl a i, Z)) (hA : ∀ s, f (cyl a i (z₀, s)) = f (jX a i (a z₀)))
    (hB : f (jB a i (i z₀)) = f (jX a i (a z₀))) : C(RedCyl a i z₀, Z) where
  toFun := Quot.lift (fun e => f (Quot.mk (CylRel a i) e)) fun _ _ h => by
    cases h with
    | cyl h => exact congrArg f (Quot.sound h)
    | track s => exact hA s
    | far => exact hB
  continuous_toFun := continuous_quot_lift _ (f.continuous.comp continuous_quot_mk)

theorem RedCyl.lift_toRed (z₀ : A) (f : C(Cyl a i, Z)) (hA hB) (m : Cyl a i) :
    RedCyl.lift z₀ f hA hB (Cyl.toRed a i z₀ m) = f m := by
  induction m using Quot.ind; rfl

/-- The reduced version of `Cyl.pathHomotopy`: if the path homotopy sits at the common basepoint
value over `z₀`, the glued homotopy of reduced cylinder maps fixes the reduced basepoint. -/
def RedCyl.pathHomotopy (z₀ : A) {f g : C(RedCyl a i z₀, Z)} (Φ : PathFamilyHomotopy α β)
    (h0 : ∀ z, y₀ z = u (a z)) (h1 : ∀ z, y₁ z = v (i z)) (hv : v (i z₀) = u (a z₀))
    (hw : ∀ s t, Φ.ev (z₀, s, t) = u (a z₀))
    (hfX : ∀ x, f (Cyl.toRed a i z₀ (jX a i x)) = u x)
    (hfA : ∀ p, f (Cyl.toRed a i z₀ (cyl a i p)) = α.ev p)
    (hfB : ∀ b, f (Cyl.toRed a i z₀ (jB a i b)) = v b)
    (hgX : ∀ x, g (Cyl.toRed a i z₀ (jX a i x)) = u x)
    (hgA : ∀ p, g (Cyl.toRed a i z₀ (cyl a i p)) = β.ev p)
    (hgB : ∀ b, g (Cyl.toRed a i z₀ (jB a i b)) = v b) :
    ContinuousMap.HomotopyRel f g {RedCyl.base a i z₀} where
  toFun p := RedCyl.descHomotopy (T := I) z₀ (u.comp ContinuousMap.fst)
    (v.comp ContinuousMap.fst) ⟨fun q => Φ.ev (q.1.1, q.1.2, q.2), by fun_prop⟩
    (fun z t => (Φ.source z t).trans (h0 z)) (fun z t => (Φ.target z t).trans (h1 z))
    (fun _ => hv) (fun s t => hw s t) (p.2, p.1)
  continuous_toFun := (ContinuousMap.continuous _).comp continuous_swap
  map_zero_left y := by
    induction y using Quot.ind with
    | mk e =>
      rcases e with x | ⟨z, s⟩ | b
      · exact (hfX x).symm
      · exact (Φ.start z s).trans (hfA (z, s)).symm
      · exact (hfB b).symm
  map_one_left y := by
    induction y using Quot.ind with
    | mk e =>
      rcases e with x | ⟨z, s⟩ | b
      · exact (hgX x).symm
      · exact (Φ.finish z s).trans (hgA (z, s)).symm
      · exact (hgB b).symm
  prop' t y hy := by
    rw [Set.mem_singleton_iff.mp hy]
    exact (hfX (a z₀)).symm

end Glue

/-! ### The forward map -/

variable {a : C(A, X)} {a' : C(A, X')} {i : C(A, B)}

section Forward

variable (e : C(X', X)) (H : ContinuousMap.Homotopy (e.comp a') a)

/-- The specified tracks `H_z`, from `e a' z` to `a z`. -/
def htrack : PathFamily A X (fun z => e (a' z)) (fun z => a z) where
  ev := ⟨fun p => H (p.2, p.1), H.continuous.comp continuous_swap⟩
  source z := H.apply_zero z
  target z := H.apply_one z

/-- The forward cylinder path `H_z * c_z`. -/
def fwdPath : PathFamily A (Cyl a i) (fun z => jX a i (e (a' z))) (fun z => jB a i (i z)) :=
  ((htrack e H).postcomp (jX a i)).trans cylFamily

/-- The forward map `F : M(a', i) → M(a, i)`: `e` on `X'`, the identity on `B`, and the cylinder
coordinate `[z, s]` goes along `H_z` and then along `c_z`. -/
def cylForward : C(Cyl a' i, Cyl a i) :=
  Cyl.desc ((jX a i).comp e) (jB a i) (fwdPath (i := i) e H).ev (fwdPath e H).source
    (fwdPath e H).target

@[simp] theorem cylForward_jX (x : X') : cylForward (i := i) e H (jX a' i x) = jX a i (e x) := rfl

@[simp] theorem cylForward_jB (b : B) : cylForward (i := i) e H (jB a' i b) = jB a i b := rfl

theorem cylForward_cyl (p : A × I) :
    cylForward (i := i) e H (cyl a' i p) = (fwdPath e H).ev p := rfl

/-- The explicit reparameterization along the connecting cylinder. -/
theorem cylForward_cyl_eq (z : A) (s : I) :
    cylForward (i := i) e H (cyl a' i (z, s)) =
      if (s : ℝ) ≤ 1 / 2 then jX a i (H (projI (2 * s), z)) else cyl a i (z, projI (2 * s - 1)) :=
  rfl

theorem cylForward_comp_jX : (cylForward (i := i) e H).comp (jX a' i) = (jX a i).comp e := rfl

theorem cylForward_comp_jB : (cylForward (i := i) e H).comp (jB a' i) = jB a i := rfl

/-- If the old spaces carry points with `e x₀' = x₀`, the forward map preserves them. -/
theorem cylForward_base {x₀' : X'} {x₀ : X} (h : e x₀' = x₀) :
    cylForward (i := i) e H (jX a' i x₀') = jX a i x₀ :=
  congrArg (jX a i) h

end Forward

/-! ### The inverse map and the two composites -/

section Inverse

variable (D : HtpyEquivData X' X) (H : ContinuousMap.Homotopy (D.e.comp a') a)

/-- `x ↦ j_{X'} η_{a' z}`. -/
def unitLeg : PathFamily A (Cyl a' i) (fun z => jX a' i (D.c (D.e (a' z))))
    (fun z => jX a' i (a' z)) :=
  ((unitFam D).precomp a').postcomp (jX a' i)

/-- `z ↦ j_{X'} d H_z`, from `j d e a' z` to `j d a z`. -/
def invBack : PathFamily A (Cyl a' i) (fun z => jX a' i (D.c (D.e (a' z))))
    (fun z => jX a' i (D.c (a z))) :=
  ((htrack D.e H).postcomp D.c).postcomp (jX a' i)

/-- The inverse cylinder path `(d H_z)⁻¹ * (η_{a' z} * c'_z)`. -/
def invPath : PathFamily A (Cyl a' i) (fun z => jX a' i (D.c (a z))) (fun z => jB a' i (i z)) :=
  (invBack (i := i) D H).symm.trans ((unitLeg D).trans cylFamily)

/-- The inverse map `G : M(a, i) → M(a', i)`. -/
def cylInverse : C(Cyl a i, Cyl a' i) :=
  Cyl.desc ((jX a' i).comp D.c) (jB a' i) (invPath (i := i) D H).ev (invPath D H).source
    (invPath D H).target

@[simp] theorem cylInverse_jX (x : X) : cylInverse (i := i) D H (jX a i x) = jX a' i (D.c x) :=
  rfl

@[simp] theorem cylInverse_jB (b : B) : cylInverse (i := i) D H (jB a i b) = jB a' i b := rfl

theorem cylInverse_cyl (p : A × I) :
    cylInverse (i := i) D H (cyl a i p) = (invPath D H).ev p := rfl

/-- The cylinder path of `G F`: `d H_z * ((d H_z)⁻¹ * (η_{a' z} * c'_z))`. -/
def gfPath : PathFamily A (Cyl a' i) (fun z => jX a' i (D.c (D.e (a' z))))
    (fun z => jB a' i (i z)) :=
  (invBack (i := i) D H).trans (invPath D H)

theorem inv_fwd_cyl (p : A × I) :
    cylInverse (i := i) D H (cylForward D.e H (cyl a' i p)) = (gfPath D H).ev p := by
  obtain ⟨z, s⟩ := p
  exact (map_trans_ev (cylInverse D H) _ _ z s).trans
    (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z s)

/-- `z ↦ j_X e c H_z`. -/
def fwdBack : PathFamily A (Cyl a i) (fun z => jX a i (D.e (D.c (D.e (a' z)))))
    (fun z => jX a i (D.e (D.c (a z)))) :=
  ((htrack D.e H).postcomp (D.e.comp D.c)).postcomp (jX a i)

/-- `z ↦ j_X e η_{a' z}`. -/
def eUnitLeg : PathFamily A (Cyl a i) (fun z => jX a i (D.e (D.c (D.e (a' z)))))
    (fun z => jX a i (D.e (a' z))) :=
  ((HtpyEquivData.eUnit D).precomp a').postcomp (jX a i)

/-- `z ↦ j_X ε'_{a z}` (improved counit). -/
def counitLeg : PathFamily A (Cyl a i) (fun z => jX a i (D.e (D.c (a z))))
    (fun z => jX a i (a z)) :=
  ((counitFam D).precomp a).postcomp (jX a i)

/-- `z ↦ j_X ε'_{e a' z}`. -/
def triLeg : PathFamily A (Cyl a i) (fun z => jX a i (D.e (D.c (D.e (a' z)))))
    (fun z => jX a i (D.e (a' z))) :=
  ((counitFam D).precomp (D.e.comp a')).postcomp (jX a i)

/-- The cylinder path of `F G`: `(e d H_z)⁻¹ * (e η_{a' z} * (H_z * c_z))`. -/
def fgPath : PathFamily A (Cyl a i) (fun z => jX a i (D.e (D.c (a z))))
    (fun z => jB a i (i z)) :=
  (fwdBack (i := i) D H).symm.trans ((eUnitLeg D).trans (fwdPath D.e H))

theorem fwd_inv_cyl (p : A × I) :
    cylForward D.e H (cylInverse (i := i) D H (cyl a i p)) = (fgPath D H).ev p := by
  obtain ⟨z, s⟩ := p
  exact (map_trans_ev (cylForward D.e H) _ _ z s).trans
    (trans_ev_congr (fun _ _ => rfl) (fun z t => (map_trans_ev (cylForward D.e H) _ _ z t).trans
      (trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)) z s)

/-! #### The path calculus -/

variable {q : Cyl a' i → W} {q' : Cyl a i → W} {L : Set A} {c : A → W}

/-- Core of `G F ≃ S_η`: `d H_z * ((d H_z)⁻¹ * (η_{a' z} * c'_z)) ≃ η_{a' z} * c'_z`. -/
theorem gf_core (hP : (invBack (i := i) D H).QConst q L c)
    (hQ : ((unitLeg (i := i) D).trans cylFamily).QConst q L c) :
    QHtpc q L c (gfPath D H) ((slideLeg (i := i) D.η).trans cylFamily) :=
  (QHtpc.cancel_symm hP hQ).ofEv (fun _ _ => rfl)
    (fun z t => trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)

/-- Core of `F G ≃ S_{ε'}`: the triangle `e η_{a' z} ≃ ε'_{e a' z}`, naturality of `ε'` along
`H_z`, reassociation and cancellation give `F G`'s path `≃ ε'_{a z} * c_z`. -/
theorem fg_core (hR : (fwdBack (i := i) D H).QConst q' L c)
    (_hN : (eUnitLeg (a' := a') (i := i) D).QConst q' L c)
    (hT : (triLeg (a' := a') (i := i) D).QConst q' L c)
    (hHj : ((htrack D.e H).postcomp (jX a i)).QConst q' L c)
    (hE : (counitLeg (i := i) D).QConst q' L c)
    (hC : (cylFamily (a := a) (i := i)).QConst q' L c)
    (htri : ∀ p ∈ L, ∀ t s, q' (jX a i (D.triangle.ev (a' p, t, s))) = c p)
    (hsq : ∀ p ∈ L, ∀ x y, q' (jX a i (D.improvedCounit (y, H (x, p)))) = c p) :
    QHtpc q' L c (fgPath D H) ((slideLeg (i := i) D.improvedCounit).trans cylFamily) := by
  set R := fwdBack (i := i) D H
  set N := eUnitLeg (a' := a') (i := i) D
  set T := triLeg (a' := a') (i := i) D
  set Hj := (htrack D.e H).postcomp (jX a i)
  set E := counitLeg (i := i) D
  set C := cylFamily (a := a) (i := i)
  have s1 : QHtpc q' L c N T :=
    ⟨PathFamilyHomotopy.ofEv (D.triangle.pullMap a' (jX a i)).symm (fun _ _ => rfl)
      (fun _ _ => rfl), fun p hp t s => htri p hp t _⟩
  have s2 : QHtpc q' L c (R.trans E) (T.trans Hj) :=
    ⟨squareHomotopy (bot := R) (right := E) (left := T) (top := Hj)
      ⟨fun x => jX a i (D.improvedCounit (x.2.2, H (x.2.1, x.1))), by fun_prop⟩
      (fun p x => congrArg (jX a i) (D.improvedCounit.apply_zero _))
      (fun p y => congrArg (fun w => jX a i (D.improvedCounit (y, w))) (H.apply_one p))
      (fun p y => congrArg (fun w => jX a i (D.improvedCounit (y, w))) (H.apply_zero p))
      (fun p x => congrArg (jX a i) (D.improvedCounit.apply_one _)),
      fun p hp _ _ => hsq p hp _ _⟩
  have chain : QHtpc q' L c (R.symm.trans (N.trans (Hj.trans C))) (E.trans C) :=
    (QHtpc.congrRight hR.symm (QHtpc.congrLeft s1 (hHj.trans hC))).trans <|
      (QHtpc.congrRight hR.symm (QHtpc.assoc hT hHj hC).symm).trans <|
      (QHtpc.congrRight hR.symm (QHtpc.congrLeft s2.symm hC)).trans <|
      (QHtpc.congrRight hR.symm (QHtpc.assoc hR hE hC)).trans (QHtpc.symm_cancel hR (hE.trans hC))
  exact chain.ofEv (fun _ _ => rfl)
    (fun z t => trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)

/-! #### The unreduced homotopy equivalence -/

/-- The endpoint-fixed path homotopy for `G F ≃ S_η`. -/
def gfPathHomotopy :
    PathFamilyHomotopy (gfPath (i := i) D H) ((slideLeg (i := i) D.η).trans cylFamily) :=
  Classical.choose (gf_core (q := id) (L := ∅) (c := fun z => jB a' i (i z)) D H
    (QConst.empty _) (QConst.empty _))

/-- The endpoint-fixed path homotopy for `F G ≃ S_{ε'}`. -/
def fgPathHomotopy :
    PathFamilyHomotopy (fgPath (i := i) D H) ((slideLeg (i := i) D.improvedCounit).trans
      cylFamily) :=
  Classical.choose (fg_core (q' := id) (L := ∅) (c := fun z => jB a i (i z)) D H
    (QConst.empty _) (QConst.empty _) (QConst.empty _) (QConst.empty _) (QConst.empty _)
    (QConst.empty _) (fun _ h => absurd h (Set.notMem_empty _))
    (fun _ h => absurd h (Set.notMem_empty _)))

/-- `G F ≃ S_η`, glued from the path homotopy with constant vertex homotopies. -/
def invCompSlide :
    ContinuousMap.Homotopy ((cylInverse (i := i) D H).comp (cylForward D.e H))
      (slideMap (i := i) D.η) :=
  Cyl.pathHomotopy (u := (jX a' i).comp (D.c.comp D.e)) (v := jB a' i) (gfPathHomotopy D H)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (inv_fwd_cyl D H) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `F G ≃ S_{ε'}`. -/
def compInvSlide :
    ContinuousMap.Homotopy ((cylForward D.e H).comp (cylInverse (i := i) D H))
      (slideMap (i := i) D.improvedCounit) :=
  Cyl.pathHomotopy (u := (jX a i).comp (D.e.comp D.c)) (v := jB a i) (fgPathHomotopy D H)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fwd_inv_cyl D H) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- `G F ≃ 1`. -/
def cylInvComp :
    ContinuousMap.Homotopy ((cylInverse (i := i) D H).comp (cylForward D.e H))
      (ContinuousMap.id (Cyl a' i)) :=
  (invCompSlide D H).trans (slideHomotopy D.η)

/-- `F G ≃ 1`. -/
def cylCompInv :
    ContinuousMap.Homotopy ((cylForward D.e H).comp (cylInverse (i := i) D H))
      (ContinuousMap.id (Cyl a i)) :=
  (compInvSlide D H).trans (slideHomotopy D.improvedCounit)

/-- The homotopy equivalence `M(a', i) ≃ M(a, i)`. -/
def cylHomotopyEquiv : ContinuousMap.HomotopyEquiv (Cyl a' i) (Cyl a i) where
  toFun := cylForward D.e H
  invFun := cylInverse D H
  left_inv := ⟨cylInvComp D H⟩
  right_inv := ⟨cylCompInv D H⟩

@[simp] theorem cylHomotopyEquiv_toFun :
    (cylHomotopyEquiv (i := i) D H).toFun = cylForward D.e H := rfl

@[simp] theorem cylHomotopyEquiv_invFun :
    (cylHomotopyEquiv (i := i) D H).invFun = cylInverse D H := rfl

end Inverse

/-! ### The based reduced equivalence -/

section Based

variable (z₀ : A) (D : BasedHtpyEquivData X' X (a' z₀) (a z₀))
  (H : ContinuousMap.Homotopy (D.e.comp a') a) (hH : ∀ t, H (t, z₀) = a z₀)

include hH

theorem fwdPath_red (s : I) :
    Cyl.toRed a i z₀ ((fwdPath (i := i) D.e H).ev (z₀, s)) = RedCyl.base a i z₀ := by
  have h : ((fwdPath (i := i) D.e H)).QConst (Cyl.toRed a i z₀) {z₀}
      (fun _ => RedCyl.base a i z₀) := by
    refine QConst.trans (fun p hp t => ?_) (fun p hp t => ?_)
    · rw [Set.mem_singleton_iff.mp hp]
      change Cyl.toRed a i z₀ (jX a i (H (t, z₀))) = _
      rw [hH]; rfl
    · rw [Set.mem_singleton_iff.mp hp]
      exact RedCyl.track_eq a i z₀ t
  exact h z₀ rfl s

theorem invPath_red (s : I) :
    Cyl.toRed a' i z₀ ((invPath (i := i) D.toHtpyEquivData H).ev (z₀, s)) =
      RedCyl.base a' i z₀ := by
  have h : ((invPath (i := i) D.toHtpyEquivData H)).QConst (Cyl.toRed a' i z₀) {z₀}
      (fun _ => RedCyl.base a' i z₀) := by
    refine QConst.symm (fun p hp t => ?_) |>.trans (QConst.trans (fun p hp t => ?_)
      (fun p hp t => ?_))
    · rw [Set.mem_singleton_iff.mp hp]
      change Cyl.toRed a' i z₀ (jX a' i (D.c (H (t, z₀)))) = _
      rw [hH, D.c_base]; rfl
    · rw [Set.mem_singleton_iff.mp hp]
      change Cyl.toRed a' i z₀ (jX a' i (D.η (t, a' z₀))) = _
      rw [D.η_const _ rfl]; rfl
    · rw [Set.mem_singleton_iff.mp hp]
      exact RedCyl.track_eq a' i z₀ t
  exact h z₀ rfl s

/-- The reduced forward map. -/
def redForward : C(RedCyl a' i z₀, RedCyl a i z₀) :=
  RedCyl.lift z₀ ((Cyl.toRed a i z₀).comp (cylForward D.e H))
    (fun s => by
      change Cyl.toRed a i z₀ ((fwdPath (i := i) D.e H).ev (z₀, s)) =
        Cyl.toRed a i z₀ (jX a i (D.e (a' z₀)))
      rw [fwdPath_red z₀ D H hH, D.e_base]; rfl)
    (by
      change Cyl.toRed a i z₀ (jB a i (i z₀)) = Cyl.toRed a i z₀ (jX a i (D.e (a' z₀)))
      rw [D.e_base]; exact RedCyl.far_eq a i z₀)

/-- The reduced inverse map. -/
def redInverse : C(RedCyl a i z₀, RedCyl a' i z₀) :=
  RedCyl.lift z₀ ((Cyl.toRed a' i z₀).comp (cylInverse D.toHtpyEquivData H))
    (fun s => by
      change Cyl.toRed a' i z₀ ((invPath (i := i) D.toHtpyEquivData H).ev (z₀, s)) =
        Cyl.toRed a' i z₀ (jX a' i (D.c (a z₀)))
      rw [invPath_red z₀ D H hH, D.c_base]; rfl)
    (by
      change Cyl.toRed a' i z₀ (jB a' i (i z₀)) = Cyl.toRed a' i z₀ (jX a' i (D.c (a z₀)))
      rw [D.c_base]; exact RedCyl.far_eq a' i z₀)

theorem redForward_toRed (m : Cyl a' i) :
    redForward z₀ D H hH (Cyl.toRed a' i z₀ m) = Cyl.toRed a i z₀ (cylForward D.e H m) :=
  RedCyl.lift_toRed _ _ _ _ m

theorem redInverse_toRed (m : Cyl a i) :
    redInverse z₀ D H hH (Cyl.toRed a i z₀ m) =
      Cyl.toRed a' i z₀ (cylInverse D.toHtpyEquivData H m) :=
  RedCyl.lift_toRed _ _ _ _ m

theorem redForward_base : redForward (i := i) z₀ D H hH (RedCyl.base a' i z₀) =
    RedCyl.base a i z₀ := by
  change Cyl.toRed a i z₀ (jX a i (D.e (a' z₀))) = _
  rw [D.e_base]; rfl

theorem redInverse_base : redInverse (i := i) z₀ D H hH (RedCyl.base a i z₀) =
    RedCyl.base a' i z₀ := by
  change Cyl.toRed a' i z₀ (jX a' i (D.c (a z₀))) = _
  rw [D.c_base]; rfl

theorem gf_red :
    QHtpc (Cyl.toRed a' i z₀) {z₀} (fun _ => RedCyl.base a' i z₀)
      (gfPath (i := i) D.toHtpyEquivData H) ((slideLeg (i := i) D.η).trans cylFamily) := by
  refine gf_core D.toHtpyEquivData H (fun p hp t => ?_) (QConst.trans (fun p hp t => ?_)
    (fun p hp t => ?_))
  · rw [Set.mem_singleton_iff.mp hp]
    change Cyl.toRed a' i z₀ (jX a' i (D.c (H (t, z₀)))) = _
    rw [hH, D.c_base]; rfl
  · rw [Set.mem_singleton_iff.mp hp]
    change Cyl.toRed a' i z₀ (jX a' i (D.η (t, a' z₀))) = _
    rw [D.η_const _ rfl]; rfl
  · rw [Set.mem_singleton_iff.mp hp]
    exact RedCyl.track_eq a' i z₀ t

theorem fg_red :
    QHtpc (Cyl.toRed a i z₀) {z₀} (fun _ => RedCyl.base a i z₀)
      (fgPath (i := i) D.toHtpyEquivData H)
      ((slideLeg (i := i) D.toHtpyEquivData.improvedCounit).trans cylFamily) := by
  have hε : ∀ t, D.toHtpyEquivData.improvedCounit (t, a z₀) = a z₀ :=
    BasedHtpyEquivData.improvedCounit_base D
  refine fg_core D.toHtpyEquivData H (fun p hp t => ?_) (fun p hp t => ?_) (fun p hp t => ?_)
    (fun p hp t => ?_) (fun p hp t => ?_) (fun p hp t => ?_) (fun p hp t s => ?_)
    (fun p hp x y => ?_) <;> rw [Set.mem_singleton_iff.mp hp]
  · change Cyl.toRed a i z₀ (jX a i (D.e (D.c (H (t, z₀))))) = _
    rw [hH, D.c_base, D.e_base]; rfl
  · change Cyl.toRed a i z₀ (jX a i (D.e (D.η (t, a' z₀)))) = _
    rw [D.η_const _ rfl, D.e_base]; rfl
  · change Cyl.toRed a i z₀ (jX a i (D.toHtpyEquivData.improvedCounit (t, D.e (a' z₀)))) = _
    rw [D.e_base, hε]; rfl
  · change Cyl.toRed a i z₀ (jX a i (H (t, z₀))) = _
    rw [hH]; rfl
  · change Cyl.toRed a i z₀ (jX a i (D.toHtpyEquivData.improvedCounit (t, a z₀))) = _
    rw [hε]; rfl
  · exact RedCyl.track_eq a i z₀ t
  · rw [BasedHtpyEquivData.triangle_based D t s]; rfl
  · rw [hH, hε]; rfl

theorem redInverse_redForward_toRed (m : Cyl a' i) :
    redInverse (i := i) z₀ D H hH (redForward z₀ D H hH (Cyl.toRed a' i z₀ m)) =
      Cyl.toRed a' i z₀ (cylInverse D.toHtpyEquivData H (cylForward D.e H m)) := by
  rw [redForward_toRed, redInverse_toRed]

theorem redForward_redInverse_toRed (m : Cyl a i) :
    redForward (i := i) z₀ D H hH (redInverse z₀ D H hH (Cyl.toRed a i z₀ m)) =
      Cyl.toRed a i z₀ (cylForward D.e H (cylInverse D.toHtpyEquivData H m)) := by
  rw [redInverse_toRed, redForward_toRed]

/-- Reduced `G F ≃ S_η` rel the basepoint. -/
def redInvCompSlide :
    ContinuousMap.HomotopyRel ((redInverse (i := i) z₀ D H hH).comp (redForward z₀ D H hH))
      (redSlideMap D.η z₀ (D.η_const _ rfl)) {RedCyl.base a' i z₀} :=
  RedCyl.pathHomotopy z₀ (u := (Cyl.toRed a' i z₀).comp ((jX a' i).comp (D.c.comp D.e)))
    (v := (Cyl.toRed a' i z₀).comp (jB a' i))
    ((Classical.choose (gf_red z₀ D H hH)).pullMap (ContinuousMap.id A) (Cyl.toRed a' i z₀))
    (fun _ => rfl) (fun _ => rfl)
    (by
      change Cyl.toRed a' i z₀ (jB a' i (i z₀)) = Cyl.toRed a' i z₀ (jX a' i (D.c (D.e (a' z₀))))
      rw [D.e_base, D.c_base]; exact RedCyl.far_eq a' i z₀)
    (fun s t => by
      refine (Classical.choose_spec (gf_red z₀ D H hH) z₀ rfl s t).trans ?_
      change _ = Cyl.toRed a' i z₀ (jX a' i (D.c (D.e (a' z₀))))
      rw [D.e_base, D.c_base]; rfl)
    (fun x => (redInverse_redForward_toRed (i := i) z₀ D H hH (jX a' i x)).trans rfl)
    (fun p => (redInverse_redForward_toRed (i := i) z₀ D H hH _).trans
      (congrArg (Cyl.toRed a' i z₀) (inv_fwd_cyl D.toHtpyEquivData H p)))
    (fun b => (redInverse_redForward_toRed (i := i) z₀ D H hH (jB a' i b)).trans rfl)
    (fun x => (redSlideMap_toRed D.η z₀ _ _).trans rfl)
    (fun p => (redSlideMap_toRed D.η z₀ _ _).trans rfl)
    (fun b => (redSlideMap_toRed D.η z₀ _ _).trans rfl)

/-- Reduced `F G ≃ S_{ε'}` rel the basepoint. -/
def redCompInvSlide :
    ContinuousMap.HomotopyRel ((redForward (i := i) z₀ D H hH).comp (redInverse z₀ D H hH))
      (redSlideMap D.toHtpyEquivData.improvedCounit z₀
        (BasedHtpyEquivData.improvedCounit_base D)) {RedCyl.base a i z₀} :=
  RedCyl.pathHomotopy z₀ (u := (Cyl.toRed a i z₀).comp ((jX a i).comp (D.e.comp D.c)))
    (v := (Cyl.toRed a i z₀).comp (jB a i))
    ((Classical.choose (fg_red z₀ D H hH)).pullMap (ContinuousMap.id A) (Cyl.toRed a i z₀))
    (fun _ => rfl) (fun _ => rfl)
    (by
      change Cyl.toRed a i z₀ (jB a i (i z₀)) = Cyl.toRed a i z₀ (jX a i (D.e (D.c (a z₀))))
      rw [D.c_base, D.e_base]; exact RedCyl.far_eq a i z₀)
    (fun s t => by
      refine (Classical.choose_spec (fg_red z₀ D H hH) z₀ rfl s t).trans ?_
      change _ = Cyl.toRed a i z₀ (jX a i (D.e (D.c (a z₀))))
      rw [D.c_base, D.e_base]; rfl)
    (fun x => (redForward_redInverse_toRed (i := i) z₀ D H hH (jX a i x)).trans rfl)
    (fun p => (redForward_redInverse_toRed (i := i) z₀ D H hH _).trans
      (congrArg (Cyl.toRed a i z₀) (fwd_inv_cyl D.toHtpyEquivData H p)))
    (fun b => (redForward_redInverse_toRed (i := i) z₀ D H hH (jB a i b)).trans rfl)
    (fun x => (redSlideMap_toRed _ z₀ _ _).trans rfl)
    (fun p => (redSlideMap_toRed _ z₀ _ _).trans rfl)
    (fun b => (redSlideMap_toRed _ z₀ _ _).trans rfl)

/-- The based homotopy equivalence of reduced double mapping cylinders. -/
def redCylBasedEquiv :
    BasedHomotopyEquiv (RedCyl a' i z₀) (RedCyl a i z₀) (RedCyl.base a' i z₀)
      (RedCyl.base a i z₀) where
  toFun := redForward z₀ D H hH
  invFun := redInverse z₀ D H hH
  map_base := redForward_base z₀ D H hH
  inv_map_base := redInverse_base z₀ D H hH
  left := (redInvCompSlide z₀ D H hH).trans (redSlideHomotopy D.η z₀ (D.η_const _ rfl))
  right := (redCompInvSlide z₀ D H hH).trans
    (redSlideHomotopy _ z₀ (BasedHtpyEquivData.improvedCounit_base D))

end Based

/-- Based homotopy equivalences give based homotopy-equivalence data. -/
def _root_.StableAdams.ArithmeticFractureSquare.Telescope.BasedHomotopyEquiv.toData {x₀' : X'} {x₀ : X}
    (E : BasedHomotopyEquiv X' X x₀' x₀) : BasedHtpyEquivData X' X x₀' x₀ where
  e := E.toFun
  c := E.invFun
  η := E.left.toHomotopy
  ε := E.right.toHomotopy
  e_mem y hy := by rw [Set.mem_singleton_iff.mp hy]; exact E.map_base
  c_mem y hy := by rw [Set.mem_singleton_iff.mp hy]; exact E.inv_map_base
  η_const y hy t := by
    rw [Set.mem_singleton_iff.mp hy]
    refine (E.left.eq_fst t rfl).trans ?_
    simp [E.map_base, E.inv_map_base]
  ε_const y hy t := by
    rw [Set.mem_singleton_iff.mp hy]
    refine (E.right.eq_fst t rfl).trans ?_
    simp [E.map_base, E.inv_map_base]

/-- `double-cylinder-equivalence-coherence`. Unbased: for any homotopy equivalence
`e : X' → X` and specified homotopy `H : e a' ≃ a`, the map `cylForward e H` — `e` on `X'`, the
identity on `B`, and `[z, s] ↦ H_z * c_z` on the cylinder — is a homotopy equivalence
`M(a', i) ≃ M(a, i)`, and preserves any old points `x₀' ↦ x₀` with `e x₀' = x₀`. Based: for a
based homotopy equivalence `e : (X', a' z₀) → (X, a z₀)` and `H` fixing `z₀`, its reduction is a
based homotopy equivalence of the reduced cylinders. No hypothesis on `i` is used. -/
theorem double_cylinder_equivalence_coherence :
    (∀ (e : ContinuousMap.HomotopyEquiv X' X) (H : ContinuousMap.Homotopy (e.toFun.comp a') a),
      ∃ Φ : ContinuousMap.HomotopyEquiv (Cyl a' i) (Cyl a i), Φ.toFun = cylForward e.toFun H ∧
        (∀ x, Φ.toFun (jX a' i x) = jX a i (e.toFun x)) ∧
        (∀ b, Φ.toFun (jB a' i b) = jB a i b) ∧
        (∀ z s, Φ.toFun (cyl a' i (z, s)) = if (s : ℝ) ≤ 1 / 2 then jX a i (H (projI (2 * s), z))
          else cyl a i (z, projI (2 * s - 1))) ∧
        ∀ x₀' x₀, e.toFun x₀' = x₀ → Φ.toFun (jX a' i x₀') = jX a i x₀) ∧
    ∀ (z₀ : A) (e : BasedHomotopyEquiv X' X (a' z₀) (a z₀))
      (H : ContinuousMap.Homotopy (e.toFun.comp a') a), (∀ t, H (t, z₀) = a z₀) →
      ∃ Ψ : BasedHomotopyEquiv (RedCyl a' i z₀) (RedCyl a i z₀) (RedCyl.base a' i z₀)
          (RedCyl.base a i z₀),
        ∀ m, Ψ.toFun (Cyl.toRed a' i z₀ m) = Cyl.toRed a i z₀ (cylForward e.toFun H m) := by
  refine ⟨fun e H => ?_, fun z₀ e H hH => ?_⟩
  · let D : HtpyEquivData X' X :=
      { e := e.toFun, c := e.invFun, η := e.left_inv.some, ε := e.right_inv.some }
    exact ⟨cylHomotopyEquiv D H, rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ h => cylForward_base _ H h⟩
  · exact ⟨redCylBasedEquiv z₀ e.toData H hH, redForward_toRed z₀ e.toData H hH⟩

end StableAdams.ArithmeticFractureSquare.PathModels

end
