module

public import StableAdams.Topology.Homotopy.Telescope.EdgeMaps
public import StableAdams.Topology.Homotopy.MappingPathSpace.PathFiberSourceTargetEquiv
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Objectwise homotopy equivalences induce telescope equivalences
-/

open unitInterval StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PathModels.PathFamily

variable {P Z A : Type*} [TopologicalSpace P] [TopologicalSpace Z] [TopologicalSpace A]

variable {y₀ y₁ y₂ : P → Z}

/-- Precomposition by a parameter map: `p ↦ α_{a p}`. -/
def precomp {y₀ y₁ : A → Z} (α : PathFamily A Z y₀ y₁) (a : C(P, A)) :
    PathFamily P Z (fun p => y₀ (a p)) (fun p => y₁ (a p)) where
  ev := ⟨fun x => α.ev (a x.1, x.2), by fun_prop⟩
  source p := α.source (a p)
  target p := α.target (a p)

theorem precomp_ev {y₀ y₁ : A → Z} (α : PathFamily A Z y₀ y₁) (a : C(P, A)) (p : P) (t : I) :
    (α.precomp a).ev (p, t) = α.ev (a p, t) := rfl

/-- Reversal of a concatenation is the concatenation of the reversals, pointwise. -/
theorem symm_of_trans_ev (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) (p : P) (t : I) :
    (α.trans β).symm.ev (p, t) = (β.symm.trans α.symm).ev (p, t) := by
  have ht0 := t.2.1; have ht1 := t.2.2
  rw [PathFamily.symm_ev]
  by_cases h : (t : ℝ) ≤ 1 / 2
  · have h' : 1 / 2 ≤ ((σ t : I) : ℝ) := by rw [coe_symm_eq]; linarith
    rw [PathFamily.trans_ev_of_ge _ _ _ h', PathFamily.trans_ev_of_le _ _ _ h,
      PathFamily.symm_ev]
    congr 2
    apply Subtype.ext
    rw [coe_symm_eq, coe_projI (by linarith) (by linarith),
      coe_symm_eq, coe_projI (by linarith) (by linarith)]
    ring
  · have h' : ((σ t : I) : ℝ) ≤ 1 / 2 := by rw [coe_symm_eq]; linarith
    rw [PathFamily.trans_ev_of_le _ _ _ h', PathFamily.trans_ev_of_ge _ _ _ (by linarith),
      PathFamily.symm_ev]
    congr 2
    apply Subtype.ext
    rw [coe_symm_eq, coe_projI (by linarith) (by linarith),
      coe_symm_eq, coe_projI (by linarith) (by linarith)]
    ring

end StableAdams.ArithmeticFractureSquare.PathModels.PathFamily

namespace StableAdams.ArithmeticFractureSquare.Telescope

/-! ### Endpoint-fixed homotopy of path families as a relation -/

section Rel

variable {P P' Z Z' A : Type*} [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Z]
  [TopologicalSpace Z'] [TopologicalSpace A]

/-- `α` and `β` are endpoint-fixed homotopic. -/
def PHtpc {y₀ y₁ : P → Z} (α β : PathFamily P Z y₀ y₁) : Prop :=
  Nonempty (PathFamilyHomotopy α β)

namespace PHtpc

variable {y₀ y₁ y₂ y₃ : P → Z}

theorem refl (α : PathFamily P Z y₀ y₁) : PHtpc α α := ⟨PathFamilyHomotopy.refl α⟩

theorem symm {α β : PathFamily P Z y₀ y₁} (h : PHtpc α β) : PHtpc β α := h.map (·.symm)

theorem trans {α β γ : PathFamily P Z y₀ y₁} (h : PHtpc α β) (h' : PHtpc β γ) : PHtpc α γ :=
  h.elim fun H => h'.elim fun K => ⟨H.trans K⟩

theorem congr {α α' : PathFamily P Z y₀ y₁} {β β' : PathFamily P Z y₁ y₂} (h : PHtpc α α')
    (h' : PHtpc β β') : PHtpc (α.trans β) (α'.trans β') :=
  h.elim fun H => h'.elim fun K => ⟨H.transCongr K⟩

theorem congrLeft {α α' : PathFamily P Z y₀ y₁} (h : PHtpc α α') (β : PathFamily P Z y₁ y₂) :
    PHtpc (α.trans β) (α'.trans β) := h.congr (refl β)

theorem congrRight (α : PathFamily P Z y₀ y₁) {β β' : PathFamily P Z y₁ y₂} (h : PHtpc β β') :
    PHtpc (α.trans β) (α.trans β') := (refl α).congr h

theorem assoc (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) (γ : PathFamily P Z y₂ y₃) :
    PHtpc ((α.trans β).trans γ) (α.trans (β.trans γ)) := ⟨PathFamilyHomotopy.assoc α β γ⟩

theorem symmCongr {α β : PathFamily P Z y₀ y₁} (h : PHtpc α β) : PHtpc α.symm β.symm :=
  h.map (·.symmCongr)

theorem ofEv {w₀ w₁ : P → Z} {α β : PathFamily P Z y₀ y₁} {α' β' : PathFamily P Z w₀ w₁}
    (h : PHtpc α β) (hα : ∀ z t, α'.ev (z, t) = α.ev (z, t))
    (hβ : ∀ z t, β'.ev (z, t) = β.ev (z, t)) : PHtpc α' β' :=
  h.map fun H => PathFamilyHomotopy.ofEv H hα hβ

theorem of_ev_eq {α β : PathFamily P Z y₀ y₁} (h : ∀ z t, α.ev (z, t) = β.ev (z, t)) :
    PHtpc α β :=
  (refl β).ofEv h fun _ _ => rfl

theorem precomp {y₀ y₁ : A → Z} {α β : PathFamily A Z y₀ y₁} (a : C(P, A)) (h : PHtpc α β) :
    PHtpc (α.precomp a) (β.precomp a) :=
  h.map fun H => PathFamilyHomotopy.ofEv (H.pullMap a (ContinuousMap.id Z)) (fun _ _ => rfl)
    (fun _ _ => rfl)

theorem postcomp (g : C(Z, Z')) {α β : PathFamily P Z y₀ y₁} (h : PHtpc α β) :
    PHtpc (α.postcomp g) (β.postcomp g) :=
  h.map fun H => PathFamilyHomotopy.ofEv (H.pullMap (ContinuousMap.id P) g) (fun _ _ => rfl)
    (fun _ _ => rfl)

/-- `ᾱ * (α * β) ≃ β`. -/
theorem symm_cancel (α : PathFamily P Z y₀ y₁) (β : PathFamily P Z y₁ y₂) :
    PHtpc (α.symm.trans (α.trans β)) β :=
  (assoc α.symm α β).symm.trans <|
    (PHtpc.congrLeft ⟨PathFamilyHomotopy.symmTrans α⟩ β).trans
      ⟨PathFamilyHomotopy.leftUnitor β⟩

/-- `α * (ᾱ * β) ≃ β`. -/
theorem cancel_symm (α : PathFamily P Z y₁ y₀) (β : PathFamily P Z y₁ y₂) :
    PHtpc (α.trans (α.symm.trans β)) β :=
  (assoc α α.symm β).symm.trans <|
    (PHtpc.congrLeft ⟨PathFamilyHomotopy.transSymm α⟩ β).trans
      ⟨PathFamilyHomotopy.leftUnitor β⟩

end PHtpc



/-- Naturality of a homotopy family `K : g ≃ h` (parameterized by `A`) along a path family
`ρ : a ⇝ b` in `A`: `g ρ * K_b ≃ K_a * h ρ`. -/
theorem PHtpc.naturality {g h : C(A, Z)} (K : PathFamily A Z g h) {a b : C(P, A)}
    (ρ : PathFamily P A a b) :
    PHtpc ((ρ.postcomp g).trans (K.precomp b)) ((K.precomp a).trans (ρ.postcomp h)) :=
  ⟨PathFamilyHomotopy.squareHomotopy ⟨fun x => K.ev (ρ.ev (x.1, x.2.1), x.2.2), by fun_prop⟩
    (fun p x => K.source _) (fun p y => by simp [ρ.target]; rfl)
    (fun p y => by simp [ρ.source]; rfl) (fun p x => K.target _)⟩

end Rel

/-! ### Strip squares in a telescope -/

section Strip

variable {X : ℕ → Type*} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}
  {P : Type*} [TopologicalSpace P]

/-- The family of vertical strip paths `p ↦ [n, a p, ·]`, from `iₙ (a p)` to `iₙ₊₁ (uₙ (a p))`. -/
def stripFam (n : ℕ) (a : C(P, X n)) :
    PathFamily P (Tel X f) (fun p => incl n (a p)) (fun p => incl (n + 1) (f n (a p))) where
  ev := (strip n).comp (a.prodMap (ContinuousMap.id I))
  source _ := rfl
  target p := strip_one n (a p)

theorem stripFam_ev (n : ℕ) (a : C(P, X n)) (p : P) (s : I) :
    (stripFam (f := f) n a).ev (p, s) = strip n (a p, s) := rfl

/-- The strip square: for `ρ : a ⇝ b` in `Xₙ`, `[n, a, ·] * iₙ₊₁ uₙ ρ ≃ iₙ ρ * [n, b, ·]`, from
`(p, s, t) ↦ [n, ρ_p(t), s]`. -/
theorem strip_square (n : ℕ) {a b : C(P, X n)} (ρ : PathFamily P (X n) a b) :
    PHtpc ((stripFam (f := f) n a).trans ((ρ.postcomp (f n)).postcomp (incl (n + 1))))
      ((ρ.postcomp (incl n)).trans (stripFam n b)) :=
  ⟨PathFamilyHomotopy.squareHomotopy ⟨fun x => strip n (ρ.ev (x.1, x.2.2), x.2.1), by fun_prop⟩
    (fun p x => by simp [ρ.source]; rfl) (fun p y => strip_one n _)
    (fun p y => rfl) (fun p x => by simp [ρ.target]; rfl)⟩

/-- Edge squares from a homotopy downstairs: if `κ ≃ uₙ ρ` in `Xₙ₊₁`, then
`[n, a, ·] * iₙ₊₁ κ ≃ iₙ ρ * [n, b, ·]`. -/
theorem edge_square (n : ℕ) {a b : C(P, X n)} (ρ : PathFamily P (X n) a b)
    (κ : PathFamily P (X (n + 1)) (fun p => f n (a p)) (fun p => f n (b p)))
    (hκ : PHtpc κ (ρ.postcomp (f n))) :
    PHtpc ((stripFam (f := f) n a).trans (κ.postcomp (incl (n + 1))))
      ((ρ.postcomp (incl n)).trans (stripFam n b)) :=
  (PHtpc.congrRight _ (hκ.postcomp (incl (n + 1)))).trans (strip_square n ρ)

end Strip

/-! ### The comparison tracks and the two core homotopies -/

section Core

variable {A A' B B' : Type*} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  [TopologicalSpace B'] (u : C(A, A')) (v : C(B, B')) (D : HtpyEquivData A B)
  (D' : HtpyEquivData A' B') (H : PathFamily A B' (fun x => v (D.e x)) fun x => D'.e (u x))

/-- The unit track `x ↦ η_x`, from `c e x` to `x`. -/
def unitFam (D : HtpyEquivData A B) : PathFamily A A (D.c.comp D.e) (ContinuousMap.id A) where
  ev := ⟨fun w => D.η (w.2, w.1), by fun_prop⟩
  source := D.η.apply_zero
  target := D.η.apply_one

/-- The improved counit track `y ↦ ε'_y`, from `e c y` to `y`. -/
def counitFam (D : HtpyEquivData A B) : PathFamily B B (D.e.comp D.c) (ContinuousMap.id B) where
  ev := ⟨fun w => D.improvedCounit (w.2, w.1), by fun_prop⟩
  source := D.improvedCounit.apply_zero
  target := D.improvedCounit.apply_one

/-- The inverse comparison track
`L(y) = η̄'(u c y) * (c' H̄(c y) * c' v ε(y))`, from `u c y` to `c' v y`. -/
def invTrack : PathFamily B A' (fun y => u (D.c y)) (fun y => D'.c (v y)) :=
  ((unitFam D').precomp (u.comp D.c)).symm.trans
    (((H.precomp D.c).postcomp D'.c).symm.trans ((counitFam D).postcomp (D'.c.comp v)))

/-- Core of `G F ≃ 1` on an edge: `L(e x) * (c' H(x) * η'(u x)) ≃ u η(x)`. -/
theorem invTrack_left :
    PHtpc (((invTrack u v D D' H).precomp D.e).trans
        ((H.postcomp D'.c).trans ((unitFam D').precomp u)))
      ((unitFam D).postcomp u) := by
  set ρ := unitFam D
  set Ae := (unitFam D').precomp (u.comp (D.c.comp D.e))
  set Be := (H.precomp (D.c.comp D.e)).postcomp D'.c
  set Ce := ((counitFam D).postcomp (D'.c.comp v)).precomp D.e
  set C' := ρ.postcomp ((D'.c.comp v).comp D.e)
  set cH := H.postcomp D'.c
  set W := (ρ.postcomp u).postcomp (D'.c.comp D'.e)
  set ηu := (unitFam D').precomp u
  have s1 : PHtpc Ce C' :=
    (PHtpc.postcomp (D'.c.comp v) ⟨D.triangle⟩).ofEv (fun _ _ => rfl) (fun _ _ => rfl)
  have s2 : PHtpc (C'.trans cH) (Be.trans W) :=
    (PHtpc.postcomp D'.c (PHtpc.naturality (g := v.comp D.e) (h := D'.e.comp u) H
        (a := D.c.comp D.e) (b := ContinuousMap.id A) ρ)).ofEv
      (fun z t => (PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t).trans
        (PathFamily.map_trans_ev D'.c (ρ.postcomp (v.comp D.e)) (H.precomp (ContinuousMap.id A))
          z t).symm)
      (fun z t => (PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t).trans
        (PathFamily.map_trans_ev D'.c (H.precomp (D.c.comp D.e)) (ρ.postcomp (D'.e.comp u))
          z t).symm)
  have s3 : PHtpc (W.trans ηu) (Ae.trans (ρ.postcomp u)) :=
    (PHtpc.naturality (g := D'.c.comp D'.e) (h := ContinuousMap.id A') (unitFam D')
        (a := u.comp (D.c.comp D.e)) (b := u) (ρ.postcomp u)).ofEv
      (fun _ _ => rfl) (fun z t => PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)
  have inner : PHtpc (Ce.trans (cH.trans ηu)) (Be.trans (Ae.trans (ρ.postcomp u))) :=
    (PHtpc.assoc Ce cH ηu).symm.trans <|
      (PHtpc.congrLeft ((PHtpc.congrLeft s1 cH).trans s2) ηu).trans <|
      (PHtpc.assoc Be W ηu).trans (PHtpc.congrRight Be s3)
  have e0 : PHtpc (((invTrack u v D D' H).precomp D.e).trans (cH.trans ηu))
      ((Ae.symm.trans (Be.symm.trans Ce)).trans (cH.trans ηu)) :=
    PHtpc.of_ev_eq (PathFamily.trans_ev_congr (fun z t => PathFamily.trans_ev_eq (fun _ => rfl)
      (fun t => PathFamily.trans_ev_eq (fun _ => rfl) (fun _ => rfl) t) t) (fun _ _ => rfl))
  exact e0.trans <| (PHtpc.assoc _ _ _).trans <| (PHtpc.congrRight _ (PHtpc.assoc _ _ _)).trans <|
    (PHtpc.congrRight _ (PHtpc.congrRight _ inner)).trans <|
    (PHtpc.congrRight _ (PHtpc.symm_cancel Be _)).trans (PHtpc.symm_cancel Ae _)

/-- Core of `F G ≃ 1` on an edge: `H(c y) * (e' L(y) * ε'(v y)) ≃ v ε(y)`. -/
theorem invTrack_right :
    PHtpc ((H.precomp D.c).trans (((invTrack u v D D' H).postcomp D'.e).trans
        ((counitFam D').precomp v)))
      ((counitFam D).postcomp v) := by
  set ρ := counitFam D
  set K := counitFam D'
  set Hc := H.precomp D.c
  set X1 := ((unitFam D').precomp (u.comp D.c)).postcomp D'.e
  set N := (Hc.postcomp D'.c).postcomp D'.e
  set eC := ((counitFam D).postcomp (D'.c.comp v)).postcomp D'.e
  set εv := K.precomp v
  set Ev := K.precomp (v.comp (D.e.comp D.c))
  set E1 := K.precomp (D'.e.comp (u.comp D.c))
  have t1 : PHtpc (eC.trans εv) (Ev.trans (ρ.postcomp v)) :=
    (PHtpc.naturality (g := D'.e.comp D'.c) (h := ContinuousMap.id B') K
        (a := v.comp (D.e.comp D.c)) (b := v) (ρ.postcomp v)).ofEv
      (fun _ _ => rfl) (fun z t => PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)
  have t2 : PHtpc (N.trans E1) (Ev.trans Hc) :=
    (PHtpc.naturality (g := D'.e.comp D'.c) (h := ContinuousMap.id B') K
        (a := v.comp (D.e.comp D.c)) (b := D'.e.comp (u.comp D.c)) Hc).ofEv
      (fun _ _ => rfl) (fun z t => PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)
  have t3 : PHtpc (E1.symm.trans N.symm) (Hc.symm.trans Ev.symm) :=
    t2.symmCongr.ofEv (fun z t => (PathFamily.symm_of_trans_ev N E1 z t).symm)
      (fun z t => (PathFamily.symm_of_trans_ev Ev Hc z t).symm)
  have tri : PHtpc X1.symm E1.symm :=
    ((PHtpc.precomp (u.comp D.c) ⟨D'.triangle⟩).symm.ofEv (fun _ _ => rfl)
      (fun _ _ => rfl)).symmCongr
  have f0 : PHtpc (Hc.trans (((invTrack u v D D' H).postcomp D'.e).trans εv))
      (Hc.trans ((X1.symm.trans (N.symm.trans eC)).trans εv)) :=
    PHtpc.of_ev_eq (PathFamily.trans_ev_congr (fun _ _ => rfl)
      (PathFamily.trans_ev_congr (fun z t =>
        (PathFamily.map_trans_ev D'.e _ _ z t).trans (PathFamily.trans_ev_congr (fun _ _ => rfl)
          (fun z t => (PathFamily.map_trans_ev D'.e _ _ z t).trans
            (PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z t)) z t))
        (fun _ _ => rfl)))
  refine f0.trans (PHtpc.congrRight Hc ?_ |>.trans (PHtpc.cancel_symm Hc (ρ.postcomp v)))
  exact (PHtpc.assoc _ _ _).trans <| (PHtpc.congrRight _ (PHtpc.assoc _ _ _)).trans <|
    (PHtpc.congr tri (PHtpc.congrRight _ t1)).trans <| (PHtpc.assoc _ _ _).symm.trans <|
    (PHtpc.congrLeft t3 _).trans <| (PHtpc.assoc _ _ _).trans <|
    PHtpc.congrRight _ (PHtpc.symm_cancel Ev _)

end Core

/-! ### The inverse telescope map and the two homotopies -/

section Induced

variable {X Y : ℕ → Type*} [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]
  {f : ∀ n, C(X n, X (n + 1))} {v : ∀ n, C(Y n, Y (n + 1))}

theorem inducedMap_strip_eq (e : ∀ n, C(X n, Y n))
    (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun x => v n (e n x)) fun x => e (n + 1) (f n x))
    (n : ℕ) (x : X n) (s : I) :
    inducedMap e H (strip n (x, s)) =
      ((stripFam n (e n)).trans ((H n).postcomp (incl (n + 1)))).ev (x, s) :=
  PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) x s

variable (D : ∀ n, HtpyEquivData (X n) (Y n))
  (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun x => v n ((D n).e x)) fun x => (D (n + 1)).e (f n x))

/-- The inverse comparison tracks `Lₙ`. -/
def inverseTracks (n : ℕ) :
    PathFamily (Y n) (X (n + 1)) (fun y => f n ((D n).c y)) fun y => (D (n + 1)).c (v n y) :=
  invTrack (f n) (v n) (D n) (D (n + 1)) (H n)

/-- The inverse telescope map `G : T(Y) → T(X)`. -/
def telescopeInv : C(Tel Y v, Tel X f) :=
  inducedMap (fun n => (D n).c) (inverseTracks D H)

/-- The vertex homotopies `iₙ ηₙ` for `G F ≃ 1`. -/
def invCompVert (n : ℕ) :
    PathFamily (X n) (Tel X f)
      ((EdgeData.ofMap ((telescopeInv D H).comp (inducedMap (fun n => (D n).e) H))).vert n)
      ((EdgeData.ofMap (ContinuousMap.id (Tel X f))).vert n) :=
  ((unitFam (D n)).postcomp (incl n)).recast
    (fun x => ((congrArg (telescopeInv D H) (inducedMap_incl _ H n x)).trans
      (inducedMap_incl _ _ n _)).symm) (fun _ => rfl)

/-- The edge homotopies for `G F ≃ 1`. -/
def invCompEdgeHomotopy :
    EdgeHomotopy (EdgeData.ofMap ((telescopeInv D H).comp (inducedMap (fun n => (D n).e) H)))
      (EdgeData.ofMap (ContinuousMap.id (Tel X f))) where
  vert := invCompVert D H
  edge n := Classical.choice <| by
    have core := invTrack_left (f n) (v n) (D n) (D (n + 1)) (H n)
    have sq := edge_square (f := f) n (a := (D n).c.comp (D n).e) (b := ContinuousMap.id _)
      (unitFam (D n)) _ core
    set Le := (inverseTracks D H n).precomp (D n).e
    set cH := (H n).postcomp (D (n + 1)).c
    set ηu := (unitFam (D (n + 1))).precomp (f n)
    set S := stripFam (f := f) n ((D n).c.comp (D n).e)
    have j1 : PHtpc (((S.trans (Le.postcomp (incl (n + 1)))).trans
        (cH.postcomp (incl (n + 1)))).trans (ηu.postcomp (incl (n + 1))))
        (S.trans ((Le.trans (cH.trans ηu)).postcomp (incl (n + 1)))) :=
      (PHtpc.assoc _ _ _).trans <| (PHtpc.assoc _ _ _).trans <| PHtpc.of_ev_eq <|
        PathFamily.trans_ev_congr (fun _ _ => rfl) fun z t =>
          (PathFamily.trans_ev_congr (fun _ _ => rfl)
            (fun z t => (PathFamily.map_trans_ev (incl (n + 1)) cH ηu z t).symm) z t).trans
            (PathFamily.map_trans_ev (incl (n + 1)) Le _ z t).symm
    refine (j1.trans sq).ofEv (fun z s => ?_) (fun z s => ?_)
    swap
    · exact PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z s
    refine PathFamily.trans_ev_congr (fun z s => ?_) (fun _ _ => ?_) z s
    swap
    · rfl
    change telescopeInv D H (inducedMap _ H (strip n (z, s))) = _
    rw [inducedMap_strip_eq]
    refine (PathFamily.map_trans_ev (telescopeInv D H) _ _ z s).trans
      (PathFamily.trans_ev_congr (fun z t => ?_) (fun z t => inducedMap_incl _ _ (n + 1) _) z s)
    exact (inducedMap_strip_eq _ _ n _ t).trans
      (PathFamily.trans_ev_eq (fun _ => rfl) (fun _ => rfl) t)

/-- The vertex homotopies `iₙ εₙ` (improved counits) for `F G ≃ 1`. -/
def compInvVert (n : ℕ) :
    PathFamily (Y n) (Tel Y v)
      ((EdgeData.ofMap ((inducedMap (fun n => (D n).e) H).comp (telescopeInv D H))).vert n)
      ((EdgeData.ofMap (ContinuousMap.id (Tel Y v))).vert n) :=
  ((counitFam (D n)).postcomp (incl n)).recast
    (fun y => ((congrArg (inducedMap (fun n => (D n).e) H)
      (inducedMap_incl (fun n => (D n).c) (inverseTracks D H) n y)).trans
      (inducedMap_incl _ H n _)).symm) (fun _ => rfl)

/-- The edge homotopies for `F G ≃ 1`. -/
def compInvEdgeHomotopy :
    EdgeHomotopy (EdgeData.ofMap ((inducedMap (fun n => (D n).e) H).comp (telescopeInv D H)))
      (EdgeData.ofMap (ContinuousMap.id (Tel Y v))) where
  vert := compInvVert D H
  edge n := Classical.choice <| by
    have core := invTrack_right (f n) (v n) (D n) (D (n + 1)) (H n)
    have sq := edge_square (f := v) n (a := (D n).e.comp (D n).c) (b := ContinuousMap.id _)
      (counitFam (D n)) _ core
    set Hc := (H n).precomp (D n).c
    set eL := (inverseTracks D H n).postcomp (D (n + 1)).e
    set εv := (counitFam (D (n + 1))).precomp (v n)
    set S := stripFam (f := v) n ((D n).e.comp (D n).c)
    have j1 : PHtpc (((S.trans (Hc.postcomp (incl (n + 1)))).trans
        (eL.postcomp (incl (n + 1)))).trans (εv.postcomp (incl (n + 1))))
        (S.trans ((Hc.trans (eL.trans εv)).postcomp (incl (n + 1)))) :=
      (PHtpc.assoc _ _ _).trans <| (PHtpc.assoc _ _ _).trans <| PHtpc.of_ev_eq <|
        PathFamily.trans_ev_congr (fun _ _ => rfl) fun z t =>
          (PathFamily.trans_ev_congr (fun _ _ => rfl)
            (fun z t => (PathFamily.map_trans_ev (incl (n + 1)) eL εv z t).symm) z t).trans
            (PathFamily.map_trans_ev (incl (n + 1)) Hc _ z t).symm
    refine (j1.trans sq).ofEv (fun z s => ?_) (fun z s => ?_)
    swap
    · exact PathFamily.trans_ev_congr (fun _ _ => rfl) (fun _ _ => rfl) z s
    refine PathFamily.trans_ev_congr (fun z s => ?_) (fun _ _ => ?_) z s
    swap
    · rfl
    change inducedMap _ H (inducedMap (fun n => (D n).c) (inverseTracks D H) (strip n (z, s))) = _
    rw [inducedMap_strip_eq (fun n => (D n).c)]
    refine (PathFamily.map_trans_ev (inducedMap _ H) _ _ z s).trans
      (PathFamily.trans_ev_congr (fun z t => ?_) (fun z t => inducedMap_incl _ H (n + 1) _) z s)
    exact (inducedMap_strip_eq _ H n _ t).trans
      (PathFamily.trans_ev_eq (fun _ => rfl) (fun _ => rfl) t)

/-! ### The based case -/

section Based

variable (x₀ : X 0) (y₀ : Y 0) (he : (D 0).e x₀ = y₀) (hc : (D 0).c y₀ = x₀)
  (hη : ∀ t, (D 0).η (t, x₀) = x₀) (hε : ∀ t, (D 0).ε (t, y₀) = y₀)

include he hc hη hε in
theorem improvedCounit_base (t : I) : (D 0).improvedCounit (t, y₀) = y₀ :=
  BasedHtpyEquivData.improvedCounit_base (x₀' := x₀)
    { toHtpyEquivData := D 0
      e_mem := fun a ha => by rw [Set.mem_singleton_iff.mp ha, he]; rfl
      c_mem := fun b hb => by rw [Set.mem_singleton_iff.mp hb, hc]; rfl
      η_const := fun a ha t => by rw [Set.mem_singleton_iff.mp ha, hη]
      ε_const := fun b hb t => by rw [Set.mem_singleton_iff.mp hb, hε] } t

/-- Based case of `objectwise-equivalence-telescope-comparison`: for based data at the height-zero
points, `F` and `G` are based and both homotopies fix the height-zero basepoints. Only the based
property of the level-zero data is used. -/
def objectwise_equivalence_telescope_comparison_based :
    BasedHomotopyEquiv (Tel X f) (Tel Y v) (basepoint x₀) (basepoint y₀) where
  toFun := inducedMap (fun n => (D n).e) H
  invFun := telescopeInv D H
  map_base := (inducedMap_incl _ H 0 x₀).trans (congrArg (incl 0) he)
  inv_map_base := (inducedMap_incl _ _ 0 y₀).trans (congrArg (incl 0) hc)
  left := ((invCompEdgeHomotopy D H).toHomotopyRel x₀ fun t => by
      change incl 0 ((D 0).η (t, x₀)) = telescopeInv D H (inducedMap _ H (incl 0 x₀))
      rw [hη, inducedMap_incl, telescopeInv, inducedMap_incl, he, hc]).cast
    (EdgeData.toMap_ofMap _) (EdgeData.toMap_ofMap _)
  right := ((compInvEdgeHomotopy D H).toHomotopyRel y₀ fun t => by
      change incl 0 ((D 0).improvedCounit (t, y₀)) =
        inducedMap _ H (telescopeInv D H (incl 0 y₀))
      rw [improvedCounit_base D x₀ y₀ he hc hη hε, telescopeInv, inducedMap_incl,
        inducedMap_incl, hc, he]).cast
    (EdgeData.toMap_ofMap _) (EdgeData.toMap_ofMap _)

end Based

/-- The based clause for levelwise based data `Dₙ : (Xₙ, xₙ) ≃ (Yₙ, yₙ)`: the induced telescope map
is a based homotopy equivalence at the height-zero points. -/
def objectwise_equivalence_telescope_comparison_of_based {x : ∀ n, X n} {y : ∀ n, Y n}
    (D : ∀ n, BasedHtpyEquivData (X n) (Y n) (x n) (y n))
    (H : ∀ n, PathFamily (X n) (Y (n + 1)) (fun z => v n ((D n).e z))
      fun z => (D (n + 1)).e (f n z)) :
    BasedHomotopyEquiv (Tel X f) (Tel Y v) (basepoint (x 0)) (basepoint (y 0)) :=
  objectwise_equivalence_telescope_comparison_based (fun n => (D n).toHtpyEquivData) H (x 0) (y 0)
    ((D 0).e_mem _ rfl) ((D 0).c_mem _ rfl) ((D 0).η_const _ rfl) ((D 0).ε_const _ rfl)

end Induced

end StableAdams.ArithmeticFractureSquare.Telescope
