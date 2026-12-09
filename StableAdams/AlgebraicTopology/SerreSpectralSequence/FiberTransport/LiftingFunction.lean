module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Hurewicz connections (lifting functions), fibre transport and fibre homotopy triviality

A *lifting function* (Hurewicz connection) for a continuous map `p : E → B` is a continuous choice,
for every pair `(e, γ)` consisting of a point `e : E` and a path `γ` in `B` starting at `p e`, of a
lift of `γ` to a path in `E` starting at `e`.  Both the path spaces and the space of pairs
carry the compact-open (resp. subspace) topology.  A lifting function implies the homotopy lifting
property for *all* spaces, and it is exactly the structure carried by the standard constructions
(path fibrations, mapping path spaces, pullbacks), which is why we use it as the working notion of
fibration.

## Main definitions and results

* `mapPath f`, `LiftingFunction p`, `fiber p b`: the space of lifting problems, a lifting function,
  and the fibre.  `LiftingFunction.liftHomotopy` is the homotopy lifting property.
* `LiftingFunction.transport`: transport `fiber p b → fiber p b'` along a path of `B`.  Homotopic
  paths give homotopic transports (`transport_homotopic`), transport along the constant path is
  homotopic to the identity (`transport_refl`), transport along a concatenation is homotopic to
  the composite of the transports (`transport_trans`), and transport along a path followed by
  transport along the reverse path is homotopic to the identity
  (`transport_symm_comp_transport`); over a simply connected base all transports between two
  fibres are homotopic (`transport_homotopic_of_simplyConnected`).  The proofs go through
  parametrised versions (`homotopic_end`, `homotopic_comp`, `homotopic_roundTrip`,
  `homotopic_reverse`) which hold for arbitrary families of lifting problems.
* `pathSpace B b₀`, `evalOne B b₀`, `pathSpaceLifting`: the path space fibration, with its
  lifting function; its fibre over `b₀` is the loop space (`loopSpaceHomeomorph`) and the path
  space is contractible (`contractibleSpace_pathSpace`).
* `pullbackSpace p g`, `pullbackProj p g`, `pullbackSnd p g`: the pullback of `p : E → B` along
  `g : A → B`, with its projections to `A` and to `E`.
* `Contraction Δ v₀`, `contrPhi`, `contrPsi`: if `Δ` is contracted to `v₀` and `σ : Δ → B`, the
  maps `Φ : Δ × F → σ* E` and `Ψ : σ* E → Δ × F` over `Δ`, `F` the fibre over `σ v₀`, are inverse
  to each other up to fibrewise homotopy (`contrPsi_comp_contrPhi_fibrewiseHomotopic`,
  `contrPhi_comp_contrPsi_fibrewiseHomotopic`).  The map `Φ` is strictly natural in maps of
  contractions (`contrPhi_natural`).

The twisted naturality of `Φ` when the base point of the contraction changes, and the
contractions of the standard simplex `StdSimplex ℝ M`, are in
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexContraction`.
-/

@[expose] public section

noncomputable section

open scoped ContinuousMap

local notation "I" => unitInterval

namespace StableAdams.EtaleHomotopyType.OddSphere.Fibration

universe u v w w' uM uM'

variable {X : Type u} {B : Type v} {E : Type u} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace E]

/-! ### Lifting problems, lifting functions and fibres -/

/-- The mapping path space of `f : X → B`: pairs `(x, γ)` of a point `x : X` and a path `γ` in `B`
starting at `f x`.  With `f = p` this is the space of *lifting problems* for `p`.  Paths carry the
compact-open topology and the pairs the subspace topology. -/
abbrev mapPath (f : C(X, B)) : Type (max u v) :=
  {q : X × C(I, B) // q.2 0 = f q.1}

/-- A lifting function (Hurewicz connection) for `p : E → B`: a continuous map
`lift : mapPath p → C(I, E)` sending a lifting problem `(e, γ)` (a point `e : E` and a path `γ`
in `B` with `γ 0 = p e`) to a lift of `γ` starting at `e`. -/
structure LiftingFunction (p : C(E, B)) where
  /-- The continuous choice of lifts. -/
  lift : C(mapPath p, C(I, E))
  /-- The lift of `(e, γ)` starts at `e`. -/
  lift_zero : ∀ q : mapPath p, lift q 0 = q.1.1
  /-- The lift of `(e, γ)` lies over `γ`. -/
  proj_lift : ∀ (q : mapPath p) (t : I), p (lift q t) = q.1.2 t

/-- The fibre `p ⁻¹' {b}` of `p` over `b`, with the subspace topology. -/
abbrev fiber (p : C(E, B)) (b : B) : Type u := {e : E // p e = b}

/-- Two points of `mapPath f` are equal as soon as their points and paths agree. -/
theorem mapPath_ext {f : C(X, B)} {q₁ q₂ : mapPath f} (h₁ : q₁.1.1 = q₂.1.1)
    (h₂ : ∀ t, q₁.1.2 t = q₂.1.2 t) : q₁ = q₂ :=
  Subtype.ext (Prod.ext h₁ (ContinuousMap.ext h₂))

section MapPath

variable {Z : Type w} [TopologicalSpace Z]

/-- A continuous family of points of `mapPath f`, indexed by `Z`, from a family of points
`x : Z → X` and a family of paths `α : Z × I → B` with `α (z, 0) = f (x z)`. -/
def mapPathMk (f : C(X, B)) (x : C(Z, X)) (α : C(Z × I, B)) (h : ∀ z, α (z, 0) = f (x z)) :
    C(Z, mapPath f) :=
  ⟨fun z => ⟨(x z, α.curry z), h z⟩,
    Continuous.subtype_mk (x.continuous.prodMk α.curry.continuous) _⟩

@[simp] theorem mapPathMk_fst (f : C(X, B)) (x : C(Z, X)) (α : C(Z × I, B))
    (h : ∀ z, α (z, 0) = f (x z)) (z : Z) : (mapPathMk f x α h z).1.1 = x z := rfl

@[simp] theorem mapPathMk_snd (f : C(X, B)) (x : C(Z, X)) (α : C(Z × I, B))
    (h : ∀ z, α (z, 0) = f (x z)) (z : Z) (t : I) : (mapPathMk f x α h z).1.2 t = α (z, t) :=
  rfl

end MapPath

namespace LiftingFunction

variable {p : C(E, B)} (L : LiftingFunction p) {Z : Type w} [TopologicalSpace Z]

/-- The end-point `lift q 1` of the lift of a lifting problem `q`, as a continuous map. -/
def endMap : C(mapPath p, E) :=
  ⟨fun q => L.lift q 1, L.lift.continuous.eval_const 1⟩

@[simp] theorem endMap_apply (q : mapPath p) : L.endMap q = L.lift q 1 := rfl

theorem proj_endMap (q : mapPath p) : p (L.endMap q) = q.1.2 1 := L.proj_lift q 1

/-- The homotopy lifting property for every space `Z`: a homotopy `H : Z × I → B` starting at
`p ∘ f` lifts to the homotopy `(z, t) ↦ lift (f z, H (z, ·)) t` starting at `f`. -/
def liftHomotopy (f : C(Z, E)) (H : C(Z × I, B)) (h : ∀ z, H (z, 0) = p (f z)) :
    C(Z × I, E) :=
  ContinuousMap.uncurry (L.lift.comp (mapPathMk p f H h))

theorem liftHomotopy_apply (f : C(Z, E)) (H : C(Z × I, B)) (h : ∀ z, H (z, 0) = p (f z))
    (z : Z) (t : I) : L.liftHomotopy f H h (z, t) = L.lift (mapPathMk p f H h z) t := rfl

theorem liftHomotopy_zero (f : C(Z, E)) (H : C(Z × I, B)) (h : ∀ z, H (z, 0) = p (f z))
    (z : Z) : L.liftHomotopy f H h (z, 0) = f z := L.lift_zero _

theorem proj_liftHomotopy (f : C(Z, E)) (H : C(Z × I, B)) (h : ∀ z, H (z, 0) = p (f z))
    (z : Z) (t : I) : p (L.liftHomotopy f H h (z, t)) = H (z, t) := L.proj_lift _ _

end LiftingFunction

/-! ### Homotopies of lifts -/

/-- `f₀` and `f₁ : Z → E` are homotopic through maps lying over the fixed function `g : Z → B`,
i.e. through lifts of `g`. -/
abbrev LiftHomotopic (p : C(E, B)) {Z : Type w} [TopologicalSpace Z] (g : Z → B)
    (f₀ f₁ : C(Z, E)) : Prop :=
  ContinuousMap.HomotopicWith f₀ f₁ (fun h => ∀ z, p (h z) = g z)

namespace LiftHomotopic

variable {p : C(E, B)} {Z : Type w} [TopologicalSpace Z] {g : Z → B} {f₀ f₁ f₂ : C(Z, E)}

theorem symm (h : LiftHomotopic p g f₀ f₁) : LiftHomotopic p g f₁ f₀ :=
  ContinuousMap.HomotopicWith.symm h

theorem trans (h₀ : LiftHomotopic p g f₀ f₁) (h₁ : LiftHomotopic p g f₁ f₂) :
    LiftHomotopic p g f₀ f₂ :=
  ContinuousMap.HomotopicWith.trans h₀ h₁

/-- A homotopy `H` between `f₀` and `f₁` all of whose stages lie over `g`. -/
theorem of_fun (H : C(I × Z, E)) (h₀ : ∀ z, H (0, z) = f₀ z) (h₁ : ∀ z, H (1, z) = f₁ z)
    (hg : ∀ s z, p (H (s, z)) = g z) : LiftHomotopic p g f₀ f₁ :=
  ⟨{ toFun := H
     continuous_toFun := H.continuous
     map_zero_left := h₀
     map_one_left := h₁
     prop' := fun s z => hg s z }⟩

/-- Replace the base map `g` by a pointwise equal one. -/
theorem congr_g {g' : Z → B} (hg : ∀ z, g z = g' z) (h : LiftHomotopic p g f₀ f₁) :
    LiftHomotopic p g' f₀ f₁ := by
  have : g = g' := funext hg
  exact this ▸ h

/-- Replace the end maps by equal ones. -/
theorem congr {f₀' f₁' : C(Z, E)} (h₀ : f₀ = f₀') (h₁ : f₁ = f₁') (h : LiftHomotopic p g f₀ f₁) :
    LiftHomotopic p g f₀' f₁' := by
  subst h₀ h₁
  exact h

end LiftHomotopic

/-- The time-`t` slice `z ↦ Λ (z, t)` of a map `Λ : Z × I → Y`. -/
abbrev atTime {Z : Type w} {Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (Λ : C(Z × I, Y)) (t : I) : C(Z, Y) :=
  ⟨fun z => Λ (z, t), by fun_prop⟩

@[simp] theorem atTime_apply {Z : Type w} {Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    (Λ : C(Z × I, Y)) (t : I) (z : Z) : atTime Λ t z = Λ (z, t) := rfl

/-! ### Reparametrisations of the unit interval -/

private theorem tailParam_mem (x : I × I) : (x.1 : ℝ) + (1 - x.1) * x.2 ∈ I := by
  have h1 := x.1.2.1
  have h2 := x.1.2.2
  have h3 := x.2.2.1
  have h4 := x.2.2.2
  constructor <;> nlinarith

/-- `(s, t) ↦ s + (1 - s) * t`: the reparametrisation of `[0, 1]` onto `[s, 1]`. -/
private def tailParam : C(I × I, I) where
  toFun x := ⟨(x.1 : ℝ) + (1 - x.1) * x.2, tailParam_mem x⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) tailParam_mem

@[simp] private theorem tailParam_zero_left (t : I) : tailParam (0, t) = t :=
  Subtype.ext (by simp [tailParam])

@[simp] private theorem tailParam_one_left (t : I) : tailParam (1, t) = 1 :=
  Subtype.ext (by simp [tailParam])

@[simp] private theorem tailParam_zero_right (s : I) : tailParam (s, 0) = s :=
  Subtype.ext (by simp [tailParam])

@[simp] private theorem tailParam_one_right (s : I) : tailParam (s, 1) = 1 :=
  Subtype.ext (by simp [tailParam])

private theorem half_mem (t : I) : (t : ℝ) / 2 ∈ I := by
  have h1 := t.2.1
  have h2 := t.2.2
  constructor <;> linarith

private theorem halfAdd_mem (t : I) : (1 + (t : ℝ)) / 2 ∈ I := by
  have h1 := t.2.1
  have h2 := t.2.2
  constructor <;> linarith

/-- `t ↦ t / 2`. -/
private def halfI : C(I, I) where
  toFun t := ⟨(t : ℝ) / 2, half_mem t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) half_mem

/-- `t ↦ (1 + t) / 2`. -/
private def halfAddI : C(I, I) where
  toFun t := ⟨(1 + (t : ℝ)) / 2, halfAdd_mem t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) halfAdd_mem

@[simp] private theorem halfI_zero : halfI 0 = 0 := Subtype.ext (by simp [halfI])

@[simp] private theorem halfAddI_one : halfAddI 1 = 1 := Subtype.ext (by simp [halfAddI])

private theorem halfI_one_eq : halfI 1 = halfAddI 0 :=
  Subtype.ext (by simp [halfI, halfAddI])

private theorem continuous_mulI : Continuous fun p : I × I => p.1 * p.2 :=
  Topology.IsInducing.subtypeVal.continuous_iff.2
    (show Continuous fun p : I × I => (p.1 : ℝ) * p.2 from
      (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))

private theorem theta_mem (t : I) : 1 - |1 - 2 * (t : ℝ)| ∈ I := by
  have h1 := t.2.1
  have h2 := t.2.2
  constructor
  · rcases abs_cases (1 - 2 * (t : ℝ)) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · have := abs_nonneg (1 - 2 * (t : ℝ))
    linarith

/-- `θ (t) = 1 - |1 - 2 t|`, running from `0` to `1` on `[0, 1/2]` and back to `0` on `[1/2, 1]`:
the parametrisation of a path followed by its reverse. -/
private def theta : C(I, I) where
  toFun t := ⟨1 - |1 - 2 * (t : ℝ)|, theta_mem t⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) theta_mem

private theorem theta_zero : theta 0 = 0 := Subtype.ext (by simp [theta])

private theorem theta_one : theta 1 = 0 := Subtype.ext (by norm_num [theta])

private theorem theta_half (t u : I) (h : (u : ℝ) = t / 2) : theta u = t := by
  refine Subtype.ext ?_
  show 1 - |1 - 2 * (u : ℝ)| = t
  rw [h, show (1 : ℝ) - 2 * (t / 2) = 1 - t by ring, abs_of_nonneg (by linarith [t.2.2])]
  ring

private theorem theta_halfAdd (t u : I) (h : (u : ℝ) = (1 + t) / 2) :
    theta u = unitInterval.symm t := by
  refine Subtype.ext ?_
  show 1 - |1 - 2 * (u : ℝ)| = 1 - t
  rw [h, show (1 : ℝ) - 2 * ((1 + t) / 2) = -t by ring, abs_neg, abs_of_nonneg t.2.1]

/-! ### Parametrised transport -/

namespace LiftingFunction

variable {p : C(E, B)} (L : LiftingFunction p) {Z : Type w} [TopologicalSpace Z]

/-- Homotopy invariance of the end-point of lifts: if `Q` is a homotopy of families of lifting
problems whose paths all end at `g z`, the end-points of the lifts at the two ends of the
homotopy are homotopic through lifts of `g`. -/
theorem endMap_comp_homotopic (Q : C(I × Z, mapPath p)) (g : Z → B)
    (hg : ∀ s z, (Q (s, z)).1.2 1 = g z) :
    LiftHomotopic p g (L.endMap.comp (Q.curry 0)) (L.endMap.comp (Q.curry 1)) :=
  LiftHomotopic.of_fun (L.endMap.comp Q) (fun _ => rfl) (fun _ => rfl)
    (fun s z => (L.proj_endMap _).trans (hg s z))

/-- The family of lifting problems `z ↦ (e z, const)` staying at the point `e z` over the
constant path at `p (e z)`. -/
def constProb (e : C(Z, E)) : C(Z, mapPath p) :=
  mapPathMk p e (p.comp (e.comp ContinuousMap.fst)) (fun _ => rfl)

@[simp] theorem constProb_fst (e : C(Z, E)) (z : Z) : (constProb (p := p) e z).1.1 = e z := rfl

@[simp] theorem constProb_snd (e : C(Z, E)) (z : Z) (t : I) :
    (constProb (p := p) e z).1.2 t = p (e z) := rfl

/-- Lifting the constant path at `p (e z)` starting at `e z` ends at a point homotopic to `e z`
through lifts of `p ∘ e`. -/
theorem homotopic_endMap_constProb (e : C(Z, E)) :
    LiftHomotopic p (fun z => p (e z)) e (L.endMap.comp (constProb e)) :=
  LiftHomotopic.of_fun
    ((L.liftHomotopy e (p.comp (e.comp ContinuousMap.fst)) (fun _ => rfl)).comp
      ContinuousMap.prodSwap)
    (fun z => L.liftHomotopy_zero _ _ _ z) (fun _ => rfl)
    (fun s z => L.proj_liftHomotopy _ _ _ z s)

/-- Let `Λ : Z × I → E` be a family of paths in `E`, `α = p ∘ Λ`.  The end-point of the lift of
`α (z, ·)` starting at `Λ (z, 0)` is homotopic, through lifts of `α (·, 1)`, to the end-point
`Λ (z, 1)` of the path itself. -/
theorem homotopic_end (Λ : C(Z × I, E)) (α : C(Z × I, B))
    (hα : ∀ z t, α (z, t) = p (Λ (z, t))) :
    LiftHomotopic p (fun z => α (z, 1))
      (L.endMap.comp (mapPathMk p (atTime Λ 0) α (fun z => hα z 0))) (atTime Λ 1) := by
  let f : C(I × Z, E) := ⟨fun x => Λ (x.2, x.1), by fun_prop⟩
  let K : C((I × Z) × I, B) := ⟨fun y => α (y.1.2, tailParam (y.1.1, y.2)), by fun_prop⟩
  have hK : ∀ x : I × Z, K (x, 0) = p (f x) := fun x => by simp [K, f, hα]
  let Q : C(I × Z, mapPath p) := mapPathMk p f K hK
  have h1 := L.endMap_comp_homotopic Q (fun z => α (z, 1)) (fun s z => by simp [Q, K])
  have hQ0 : Q.curry 0 = mapPathMk p (atTime Λ 0) α (fun z => hα z 0) := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    simp [Q, K]
  have hQ1 : Q.curry 1 = constProb (atTime Λ 1) := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    simp [Q, K, hα]
  rw [hQ0, hQ1] at h1
  exact h1.trans ((L.homotopic_endMap_constProb (atTime Λ 1)).symm.congr_g
    fun z => (hα z 1).symm)

/-- Following a family `q` of lifting problems by a family of paths `β` starting at the end of
the paths of `q`: the family of lifting problems `z ↦ (end of the lift of q z, β z)`. -/
def follow (q : C(Z, mapPath p)) (β : C(Z × I, B)) (hβ : ∀ z, β (z, 0) = (q z).1.2 1) :
    C(Z, mapPath p) :=
  mapPathMk p (L.endMap.comp q) β (fun z => (hβ z).trans (L.proj_endMap (q z)).symm)

@[simp] theorem follow_fst (q : C(Z, mapPath p)) (β : C(Z × I, B))
    (hβ : ∀ z, β (z, 0) = (q z).1.2 1) (z : Z) :
    (L.follow q β hβ z).1.1 = L.endMap (q z) := rfl

@[simp] theorem follow_snd (q : C(Z, mapPath p)) (β : C(Z × I, B))
    (hβ : ∀ z, β (z, 0) = (q z).1.2 1) (z : Z) (t : I) :
    (L.follow q β hβ z).1.2 t = β (z, t) := rfl

/-- Parametrised transport along a concatenation: let `γ` be a family of paths whose first half
is `α` and whose second half is `β` (that is `γ (z, t / 2) = α (z, t)` and
`γ (z, (1 + t) / 2) = β (z, t)`).  Lifting `γ` in one go is homotopic, through lifts of
`β (·, 1)`, to lifting `α` and then `β` in succession. -/
theorem homotopic_comp (e : C(Z, E)) (α β γ : C(Z × I, B))
    (hα : ∀ z, α (z, 0) = p (e z)) (hβ : ∀ z, β (z, 0) = α (z, 1))
    (hγ : ∀ z, γ (z, 0) = p (e z))
    (hγ₁ : ∀ z (t u : I), (u : ℝ) = t / 2 → γ (z, u) = α (z, t))
    (hγ₂ : ∀ z (t u : I), (u : ℝ) = (1 + t) / 2 → γ (z, u) = β (z, t)) :
    LiftHomotopic p (fun z => β (z, 1))
      (L.endMap.comp (L.follow (mapPathMk p e α hα) β hβ))
      (L.endMap.comp (mapPathMk p e γ hγ)) := by
  obtain ⟨Λ, hΛ0, hΛp, hΛ1⟩ : ∃ Λ : C(Z × I, E), (∀ z, Λ (z, 0) = e z) ∧
      (∀ z t, p (Λ (z, t)) = γ (z, t)) ∧
      (∀ z, Λ (z, 1) = L.endMap (mapPathMk p e γ hγ z)) :=
    ⟨L.liftHomotopy e γ hγ, fun z => L.liftHomotopy_zero e γ hγ z,
      fun z t => L.proj_liftHomotopy e γ hγ z t, fun z => rfl⟩
  -- the first half of the lifted path
  let Λ₁ : C(Z × I, E) := ⟨fun x => Λ (x.1, halfI x.2), by fun_prop⟩
  have hα₁ : ∀ z t, α (z, t) = p (Λ₁ (z, t)) := fun z t => by
    show α (z, t) = p (Λ (z, halfI t))
    rw [hΛp]
    exact (hγ₁ z t (halfI t) rfl).symm
  have H1 := L.homotopic_end Λ₁ α hα₁
  have h1 : mapPathMk p (atTime Λ₁ 0) α (fun z => hα₁ z 0) = mapPathMk p e α hα := by
    refine ContinuousMap.ext fun z => mapPath_ext ?_ fun t => rfl
    show Λ (z, halfI 0) = e z
    rw [halfI_zero, hΛ0]
  have H1' : LiftHomotopic p (fun z => α (z, 1))
      (L.endMap.comp (mapPathMk p e α hα)) (atTime Λ₁ 1) :=
    H1.congr (congrArg _ h1) rfl
  obtain ⟨φ⟩ := H1'
  have hφ : ∀ s z, p (φ (s, z)) = α (z, 1) := fun s z => φ.prop s z
  let Q₂ : C(I × Z, mapPath p) :=
    mapPathMk p φ.toContinuousMap ⟨fun y => β (y.1.2, y.2), by fun_prop⟩
      (fun x => (hβ x.2).trans (hφ x.1 x.2).symm)
  have H2 := L.endMap_comp_homotopic Q₂ (fun z => β (z, 1)) (fun s z => rfl)
  have hm : ∀ z, β (z, 0) = p (atTime Λ₁ 1 z) := fun z => (hβ z).trans (hα₁ z 1)
  have h2 : Q₂.curry 0 = L.follow (mapPathMk p e α hα) β hβ := by
    refine ContinuousMap.ext fun z => mapPath_ext ?_ fun t => rfl
    show φ (0, z) = L.endMap (mapPathMk p e α hα z)
    exact φ.apply_zero z
  have h3 : Q₂.curry 1 = mapPathMk p (atTime Λ₁ 1) β hm := by
    refine ContinuousMap.ext fun z => mapPath_ext ?_ fun t => rfl
    show φ (1, z) = Λ₁ (z, 1)
    exact φ.apply_one z
  -- the second half of the lifted path
  let Λ₂ : C(Z × I, E) := ⟨fun x => Λ (x.1, halfAddI x.2), by fun_prop⟩
  have hβ₂ : ∀ z t, β (z, t) = p (Λ₂ (z, t)) := fun z t => by
    show β (z, t) = p (Λ (z, halfAddI t))
    rw [hΛp]
    exact (hγ₂ z t (halfAddI t) rfl).symm
  have H3 := L.homotopic_end Λ₂ β hβ₂
  have h4 : mapPathMk p (atTime Λ₂ 0) β (fun z => hβ₂ z 0) = mapPathMk p (atTime Λ₁ 1) β hm := by
    refine ContinuousMap.ext fun z => mapPath_ext ?_ fun t => rfl
    show Λ (z, halfAddI 0) = Λ (z, halfI 1)
    rw [halfI_one_eq]
  have h5 : atTime Λ₂ 1 = L.endMap.comp (mapPathMk p e γ hγ) := by
    refine ContinuousMap.ext fun z => ?_
    show Λ (z, halfAddI 1) = L.endMap (mapPathMk p e γ hγ z)
    rw [halfAddI_one, hΛ1]
  exact (H2.congr (congrArg _ h2) (congrArg _ h3)).trans (H3.congr (congrArg _ h4) h5)

/-- Parametrised round trip: if the concatenation `γ` of `α` and `β` is null-homotopic relative to
its end-points through `K`, and `β` ends where `e` lies over, then following the lifts of `α` and
`β` in succession from `e` gives a map homotopic to `e` through lifts of `p ∘ e`. -/
theorem homotopic_roundTrip (e : C(Z, E)) (α β γ : C(Z × I, B)) (K : C((I × Z) × I, B))
    (hα : ∀ z, α (z, 0) = p (e z)) (hβ : ∀ z, β (z, 0) = α (z, 1))
    (hβe : ∀ z, β (z, 1) = p (e z)) (hγ : ∀ z, γ (z, 0) = p (e z))
    (hγ₁ : ∀ z (t u : I), (u : ℝ) = t / 2 → γ (z, u) = α (z, t))
    (hγ₂ : ∀ z (t u : I), (u : ℝ) = (1 + t) / 2 → γ (z, u) = β (z, t))
    (hK₀ : ∀ z t, K ((0, z), t) = γ (z, t)) (hK₁ : ∀ z t, K ((1, z), t) = p (e z))
    (hKs : ∀ s z, K ((s, z), 0) = p (e z)) (hKt : ∀ s z, K ((s, z), 1) = p (e z)) :
    LiftHomotopic p (fun z => p (e z))
      (L.endMap.comp (L.follow (mapPathMk p e α hα) β hβ)) e := by
  have H1 := (L.homotopic_comp e α β γ hα hβ hγ hγ₁ hγ₂).congr_g hβe
  let Q : C(I × Z, mapPath p) :=
    mapPathMk p ⟨fun x => e x.2, by fun_prop⟩ K (fun x => hKs x.1 x.2)
  have H2 := L.endMap_comp_homotopic Q (fun z => p (e z)) (fun s z => hKt s z)
  have h0 : Q.curry 0 = mapPathMk p e γ hγ := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    exact hK₀ z t
  have h1 : Q.curry 1 = constProb e := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    exact hK₁ z t
  exact H1.trans ((H2.congr (congrArg _ h0) (congrArg _ h1)).trans
    (L.homotopic_endMap_constProb e).symm)

/-- Following a family of paths `ρ` starting at `p ∘ e`, and then the reversed family
`ρ' (z, t) = ρ (z, 1 - t)`, gives a map homotopic to `e` through lifts of `p ∘ e`. -/
theorem homotopic_reverse (e : C(Z, E)) (ρ ρ' : C(Z × I, B)) (hρ : ∀ z, ρ (z, 0) = p (e z))
    (hρ' : ∀ z t, ρ' (z, t) = ρ (z, unitInterval.symm t)) :
    LiftHomotopic p (fun z => p (e z))
      (L.endMap.comp (L.follow (mapPathMk p e ρ hρ) ρ'
        (fun z => (hρ' z 0).trans (congrArg (fun t => ρ (z, t)) unitInterval.symm_zero))))
      e := by
  let γ : C(Z × I, B) := ⟨fun y => ρ (y.1, theta y.2), by fun_prop⟩
  let K : C((I × Z) × I, B) :=
    ⟨fun y => ρ (y.1.2, unitInterval.symm y.1.1 * theta y.2),
      ρ.continuous.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_mulI.comp ((unitInterval.continuous_symm.comp
          (continuous_fst.comp continuous_fst)).prodMk (theta.continuous.comp continuous_snd))))⟩
  refine L.homotopic_roundTrip e ρ ρ' γ K hρ
    (fun z => (hρ' z 0).trans (congrArg (fun t => ρ (z, t)) unitInterval.symm_zero))
    (fun z => (hρ' z 1).trans (by rw [unitInterval.symm_one]; exact hρ z))
    (fun z => by show ρ (z, theta 0) = p (e z); rw [theta_zero]; exact hρ z)
    (fun z t u h => by show ρ (z, theta u) = ρ (z, t); rw [theta_half t u h])
    (fun z t u h => by
      show ρ (z, theta u) = ρ' (z, t)
      rw [theta_halfAdd t u h, hρ'])
    (fun z t => by
      show ρ (z, unitInterval.symm 0 * theta t) = ρ (z, theta t)
      rw [unitInterval.symm_zero, one_mul])
    (fun z t => by
      show ρ (z, unitInterval.symm 1 * theta t) = p (e z)
      rw [unitInterval.symm_one, zero_mul]
      exact hρ z)
    (fun s z => by
      show ρ (z, unitInterval.symm s * theta 0) = p (e z)
      rw [theta_zero, mul_zero]
      exact hρ z)
    (fun s z => by
      show ρ (z, unitInterval.symm s * theta 1) = p (e z)
      rw [theta_one, mul_zero]
      exact hρ z)

end LiftingFunction

/-! ### Fibres and transport -/

/-- The inclusion of the fibre `fiber p b` into the total space. -/
def fiberIncl (p : C(E, B)) (b : B) : C(fiber p b, E) :=
  ⟨Subtype.val, continuous_subtype_val⟩

@[simp] theorem fiberIncl_apply (p : C(E, B)) (b : B) (e : fiber p b) : fiberIncl p b e = e.1 :=
  rfl

/-- Corestriction to the fibre of a map into `E` whose image lies over `b`. -/
def fiberMk (p : C(E, B)) (b : B) {Z : Type w} [TopologicalSpace Z] (f : C(Z, E))
    (h : ∀ z, p (f z) = b) : C(Z, fiber p b) :=
  ⟨fun z => ⟨f z, h z⟩, f.continuous.subtype_mk _⟩

@[simp] theorem fiberIncl_comp_fiberMk (p : C(E, B)) (b : B) {Z : Type w} [TopologicalSpace Z]
    (f : C(Z, E)) (h : ∀ z, p (f z) = b) : (fiberIncl p b).comp (fiberMk p b f h) = f := rfl

/-- Maps into a fibre whose compositions with the inclusion are homotopic through lifts of the
constant map are homotopic. -/
theorem LiftHomotopic.toFiber {p : C(E, B)} {b : B} {Z : Type w} [TopologicalSpace Z]
    {f₀ f₁ : C(Z, fiber p b)}
    (h : LiftHomotopic p (fun _ => b) ((fiberIncl p b).comp f₀) ((fiberIncl p b).comp f₁)) :
    f₀.Homotopic f₁ := by
  obtain ⟨H⟩ := h
  have hp : ∀ x : I × Z, p (H x) = b := fun x => H.prop x.1 x.2
  exact ⟨{ toFun := fun x => ⟨H x, hp x⟩
           continuous_toFun := H.continuous.subtype_mk _
           map_zero_left := fun z => Subtype.ext (H.apply_zero z)
           map_one_left := fun z => Subtype.ext (H.apply_one z) }⟩

private theorem trans_apply_half {x y z : B} (γ : Path x y) (δ : Path y z) (t u : I)
    (h : (u : ℝ) = t / 2) : (γ.trans δ) u = γ t := by
  rw [Path.trans_apply]
  split_ifs with h1
  · congr 1
    exact Subtype.ext (by simp [h]; ring)
  · exfalso
    exact h1 (by rw [h]; have := t.2.2; linarith)

private theorem trans_apply_halfAdd {x y z : B} (γ : Path x y) (δ : Path y z) (t u : I)
    (h : (u : ℝ) = (1 + t) / 2) : (γ.trans δ) u = δ t := by
  rw [Path.trans_apply]
  split_ifs with h1
  · have ht0 : (t : ℝ) = 0 := by linarith [t.2.1]
    have ht : t = 0 := Subtype.ext (by simpa using ht0)
    have h2 : (⟨2 * (u : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨u.2.1, h1⟩⟩ : I) = 1 :=
      Subtype.ext (by simp; linarith)
    rw [h2, ht]
    simp
  · congr 1
    exact Subtype.ext (by simp [h]; ring)

namespace LiftingFunction

variable {p : C(E, B)} (L : LiftingFunction p) {b b' b'' : B}

/-- The family of lifting problems `e ↦ (e, γ)` for `e` in the fibre over the start `b` of a path
`γ` from `b` to `b'`. -/
def transportProb (γ : Path b b') : C(fiber p b, mapPath p) :=
  mapPathMk p (fiberIncl p b) ⟨fun x => γ x.2, by fun_prop⟩
    (fun e => γ.source.trans e.2.symm)

@[simp] theorem transportProb_fst (γ : Path b b') (e : fiber p b) :
    (transportProb (p := p) γ e).1.1 = e.1 := rfl

@[simp] theorem transportProb_snd (γ : Path b b') (e : fiber p b) (t : I) :
    (transportProb (p := p) γ e).1.2 t = γ t := rfl

/-- Transport of the fibre over `b` to the fibre over `b'` along a path `γ` from `b` to `b'`:
`e ↦ lift (e, γ) 1`. -/
def transport (γ : Path b b') : C(fiber p b, fiber p b') :=
  fiberMk p b' (L.endMap.comp (transportProb γ))
    (fun _ => (L.proj_endMap _).trans γ.target)

theorem transport_apply (γ : Path b b') (e : fiber p b) :
    ((L.transport γ e : fiber p b') : E) = L.lift (transportProb γ e) 1 := rfl

theorem transport_val (γ : Path b b') (e : fiber p b) :
    ((L.transport γ e : fiber p b') : E) = L.endMap (transportProb γ e) := rfl

/-- Homotopic paths (relative to their end-points) induce homotopic transport maps. -/
theorem transport_homotopic {γ γ' : Path b b'} (h : γ.Homotopic γ') :
    (L.transport γ).Homotopic (L.transport γ') := by
  obtain ⟨F⟩ := h
  let Q : C(I × fiber p b, mapPath p) :=
    mapPathMk p ((fiberIncl p b).comp ContinuousMap.snd) ⟨fun y => F (y.1.1, y.2), by fun_prop⟩
      (fun x => (F.source x.1).trans x.2.2.symm)
  have H := L.endMap_comp_homotopic Q (fun _ => b') (fun s e => F.target s)
  have h0 : Q.curry 0 = transportProb γ := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    exact F.apply_zero t
  have h1 : Q.curry 1 = transportProb γ' := by
    refine ContinuousMap.ext fun z => mapPath_ext rfl fun t => ?_
    exact F.apply_one t
  exact LiftHomotopic.toFiber (f₀ := L.transport γ) (f₁ := L.transport γ')
    (H.congr (congrArg L.endMap.comp h0) (congrArg L.endMap.comp h1))

/-- Transport along the constant path is homotopic to the identity. -/
theorem transport_refl :
    (L.transport (Path.refl b)).Homotopic (ContinuousMap.id (fiber p b)) := by
  have H := (L.homotopic_endMap_constProb (fiberIncl p b)).congr_g (fun e => e.2)
  have h : constProb (fiberIncl p b) = transportProb (p := p) (Path.refl b) :=
    ContinuousMap.ext fun e => mapPath_ext rfl fun t => e.2
  exact LiftHomotopic.toFiber (f₀ := L.transport (Path.refl b)) (f₁ := ContinuousMap.id _)
    (H.symm.congr (congrArg L.endMap.comp h) rfl)

/-- Transport along a concatenation of paths is homotopic to the composite of the transports. -/
theorem transport_trans (γ : Path b b') (δ : Path b' b'') :
    (L.transport (γ.trans δ)).Homotopic ((L.transport δ).comp (L.transport γ)) := by
  have H := L.homotopic_comp (fiberIncl p b) ⟨fun x => γ x.2, by fun_prop⟩
    ⟨fun x => δ x.2, by fun_prop⟩ ⟨fun x => (γ.trans δ) x.2, by fun_prop⟩
    (fun e => γ.source.trans e.2.symm) (fun e => δ.source.trans γ.target.symm)
    (fun e => (γ.trans δ).source.trans e.2.symm)
    (fun _ t u hu => trans_apply_half γ δ t u hu)
    (fun _ t u hu => trans_apply_halfAdd γ δ t u hu)
  exact (LiftHomotopic.toFiber (f₀ := (L.transport δ).comp (L.transport γ))
    (f₁ := L.transport (γ.trans δ)) (H.congr rfl rfl |>.congr_g fun _ => δ.target)).symm

/-- If the base `B` is simply connected, any two transport maps `fiber p b → fiber p b'` are
homotopic. -/
theorem transport_homotopic_of_simplyConnected [SimplyConnectedSpace B] (γ δ : Path b b') :
    (L.transport γ).Homotopic (L.transport δ) :=
  L.transport_homotopic (SimplyConnectedSpace.paths_homotopic γ δ)

/-- Transport along `γ` followed by transport along the reverse path is homotopic to the
identity. -/
theorem transport_symm_comp_transport (γ : Path b b') :
    ((L.transport γ.symm).comp (L.transport γ)).Homotopic (ContinuousMap.id _) :=
  (L.transport_trans γ γ.symm).symm.trans
    ((L.transport_homotopic ⟨(Path.Homotopy.reflTransSymm γ).symm⟩).trans L.transport_refl)

end LiftingFunction

/-! ### Concatenation of paths, depending continuously on parameters -/

/-- The concatenation of two paths on `[0, 2]`: follow `γ` on `[0, 1]`, then `δ` on `[1, 2]`
(continuous as soon as `γ 1 = δ 0`, see `continuous_pathConcat`). -/
def pathConcat {B : Type v} [TopologicalSpace B] (γ δ : C(I, B)) (u : ℝ) : B :=
  if u ≤ 1 then Set.IccExtend zero_le_one γ u else Set.IccExtend zero_le_one δ (u - 1)

/-- The concatenation of paths depends continuously on parameters. -/
theorem continuous_pathConcat {B : Type v} [TopologicalSpace B] {T : Type*}
    [TopologicalSpace T] {γ δ : T → C(I, B)} {u : T → ℝ} (hγ : Continuous γ)
    (hδ : Continuous δ) (hu : Continuous u) (h : ∀ x, γ x 1 = δ x 0) :
    Continuous fun x => pathConcat (γ x) (δ x) (u x) := by
  refine Continuous.if_le ?_ ?_ hu continuous_const ?_
  · exact Continuous.IccExtend (f := fun x => ⇑(γ x)) (g := u)
      ((hγ.comp continuous_fst).eval continuous_snd) hu
  · exact Continuous.IccExtend (f := fun x => ⇑(δ x)) (g := fun x => u x - 1)
      ((hδ.comp continuous_fst).eval continuous_snd) (hu.sub continuous_const)
  · intro x hx
    simp [hx, h x]

/-- On `[0, 1]` the concatenation is the first path. -/
theorem pathConcat_apply_left {B : Type v} [TopologicalSpace B] (γ δ : C(I, B)) (t : I) :
    pathConcat γ δ t = γ t := by
  unfold pathConcat
  split_ifs with h1
  · exact Set.IccExtend_val _ _ t
  · exact absurd t.2.2 h1

/-- On `[1, 2]` the concatenation is the second path. -/
theorem pathConcat_one_add {B : Type v} [TopologicalSpace B] (γ δ : C(I, B))
    (h : γ 1 = δ 0) (s : I) : pathConcat γ δ (1 + s) = δ s := by
  unfold pathConcat
  split_ifs with h1
  · have hs : (s : ℝ) = 0 := by linarith [s.2.1]
    have h2 : s = 0 := Subtype.ext (by simpa using hs)
    subst h2
    simpa using h
  · have : (1 + (s : ℝ) - 1) = s := by ring
    rw [this]
    exact Set.IccExtend_val _ _ s

/-- The path `t ↦ (γ * δ) (m t)`, where `γ * δ` is `γ` on `[0, 1]` followed by `δ` on `[1, 2]`. -/
private def catPath {B : Type v} [TopologicalSpace B] (γ δ : C(I, B)) (h : γ 1 = δ 0) (m : ℝ) :
    C(I, B) :=
  ⟨fun t => pathConcat γ δ (m * t),
    continuous_pathConcat (T := I) (γ := fun _ => γ) (δ := fun _ => δ) (u := fun t => m * t)
      continuous_const continuous_const (by fun_prop) (fun _ => h)⟩

@[simp] private theorem catPath_apply {B : Type v} [TopologicalSpace B] (γ δ : C(I, B))
    (h : γ 1 = δ 0) (m : ℝ) (t : I) : catPath γ δ h m t = pathConcat γ δ (m * t) := rfl

/-! ### The path space fibration -/

/-- The space of paths in `B` starting at `b₀`, with the compact-open topology. -/
abbrev pathSpace (B : Type v) [TopologicalSpace B] (b₀ : B) : Type v :=
  {γ : C(I, B) // γ 0 = b₀}

/-- The end-point evaluation `pathSpace B b₀ → B`, `γ ↦ γ 1`. -/
def evalOne (B : Type v) [TopologicalSpace B] (b₀ : B) : C(pathSpace B b₀, B) :=
  ⟨fun γ => γ.1 1, (continuous_eval_const 1).comp continuous_subtype_val⟩

@[simp] theorem evalOne_apply (b₀ : B) (γ : pathSpace B b₀) : evalOne B b₀ γ = γ.1 1 := rfl

section PathSpaceLifting

variable (b₀ : B)

private theorem pathEndpoint_eq (w : mapPath (evalOne B b₀)) : w.1.1.1 1 = w.1.2 0 := w.2.symm

private theorem pathLiftAux_mem (w : mapPath (evalOne B b₀)) (s : I) :
    (catPath w.1.1.1 w.1.2 (pathEndpoint_eq b₀ w) (1 + s)) 0 = b₀ := by
  rw [catPath_apply]
  have h0 : ((1 + (s : ℝ)) * ((0 : I) : ℝ)) = ((0 : I) : ℝ) := by simp
  rw [h0, pathConcat_apply_left]
  exact w.1.1.2

private def pathLiftAux (w : mapPath (evalOne B b₀)) (s : I) : pathSpace B b₀ :=
  ⟨catPath w.1.1.1 w.1.2 (pathEndpoint_eq b₀ w) (1 + s), pathLiftAux_mem b₀ w s⟩

private theorem continuous_pathLiftAux : Continuous fun a : mapPath (evalOne B b₀) × I =>
    pathLiftAux b₀ a.1 a.2 := by
  refine Continuous.subtype_mk ?_ _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_pathConcat (T := (mapPath (evalOne B b₀) × I) × I)
    (γ := fun y => y.1.1.1.1.1) (δ := fun y => y.1.1.1.2) (u := fun y => (1 + y.1.2) * y.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun y => pathEndpoint_eq b₀ y.1.1)

/-- The path space fibration `evalOne B b₀ : pathSpace B b₀ → B` has a lifting function: the lift
of `δ` starting at `γ` is `s ↦ γ * δ|[0, s]`, parametrised so that it equals `γ` for `s = 0`. -/
@[no_expose] def pathSpaceLifting : LiftingFunction (evalOne B b₀) where
  lift := ContinuousMap.curry ⟨fun a => pathLiftAux b₀ a.1 a.2, continuous_pathLiftAux b₀⟩
  lift_zero w := by
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    show pathConcat _ _ ((1 + ((0 : I) : ℝ)) * t) = _
    simpa using pathConcat_apply_left _ _ t
  proj_lift w t := by
    show pathConcat _ _ ((1 + (t : ℝ)) * ((1 : I) : ℝ)) = _
    simpa using pathConcat_one_add _ _ (pathEndpoint_eq b₀ w) t

end PathSpaceLifting

/-- The fibre of the path space fibration over the base point is the loop space `Path b₀ b₀`. -/
def loopSpaceHomeomorph (b₀ : B) : fiber (evalOne B b₀) b₀ ≃ₜ Path b₀ b₀ where
  toFun q := ⟨q.1.1, q.1.2, q.2⟩
  invFun γ := ⟨⟨γ.toContinuousMap, γ.source⟩, γ.target⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_subtype_val.comp continuous_subtype_val)
  continuous_invFun :=
    ((continuous_induced_dom (f := ((↑) : Path b₀ b₀ → C(I, B)))).subtype_mk _).subtype_mk _

/-! ### Shrinking paths -/

/-- Shrinking a path towards its starting point: `(s, γ) ↦ (t ↦ γ (s t))`. -/
private def shrink {B : Type v} [TopologicalSpace B] : C(I × C(I, B), C(I, B)) :=
  ContinuousMap.curry ⟨fun y => y.1.2 (y.1.1 * y.2),
    (continuous_snd.comp continuous_fst).eval
      (continuous_mulI.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))⟩

private theorem shrink_apply {B : Type v} [TopologicalSpace B] (s : I) (γ : C(I, B)) (t : I) :
    shrink (s, γ) t = γ (s * t) := rfl

private theorem shrink_zero {B : Type v} [TopologicalSpace B] (s : I) (γ : C(I, B)) :
    shrink (s, γ) 0 = γ 0 := by
  rw [shrink_apply, mul_zero]

/-- The path space `pathSpace B b₀` is contractible: shrink paths to the constant path. -/
theorem contractibleSpace_pathSpace (b₀ : B) : ContractibleSpace (pathSpace B b₀) := by
  refine (contractible_iff_id_nullhomotopic _).2 ⟨⟨ContinuousMap.const I b₀, rfl⟩, ⟨?_⟩⟩
  refine
    { toFun := fun y => ⟨shrink (unitInterval.symm y.1, y.2.1), (shrink_zero _ _).trans y.2.2⟩
      continuous_toFun := Continuous.subtype_mk
        (shrink.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) _
      map_zero_left := fun γ => Subtype.ext (ContinuousMap.ext fun t => ?_)
      map_one_left := fun γ => Subtype.ext (ContinuousMap.ext fun t => ?_) }
  · show γ.1 (unitInterval.symm 0 * t) = γ.1 t
    rw [unitInterval.symm_zero, one_mul]
  · show γ.1 (unitInterval.symm 1 * t) = b₀
    rw [unitInterval.symm_one, zero_mul]
    exact γ.2

/-! ### Pullbacks -/

section Pullback

variable {A : Type w} [TopologicalSpace A] (p : C(E, B)) (g : C(A, B))

/-- The pullback `A ×_B E` of `p : E → B` along `g : A → B`. -/
abbrev pullbackSpace : Type (max w u) := {q : A × E // g q.1 = p q.2}

/-- The projection of the pullback to `A`. -/
def pullbackProj : C(pullbackSpace p g, A) :=
  ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- The projection of the pullback to `E`. -/
def pullbackSnd : C(pullbackSpace p g, E) :=
  ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩

@[simp] theorem pullbackProj_apply (q : pullbackSpace p g) : pullbackProj p g q = q.1.1 := rfl

@[simp] theorem pullbackSnd_apply (q : pullbackSpace p g) : pullbackSnd p g q = q.1.2 := rfl

theorem pullbackSpace_ext {q₁ q₂ : pullbackSpace p g} (h₁ : q₁.1.1 = q₂.1.1)
    (h₂ : q₁.1.2 = q₂.1.2) : q₁ = q₂ :=
  Subtype.ext (Prod.ext h₁ h₂)

variable {p}

end Pullback

/-! ### Fibre homotopy triviality over a contractible base -/

/-- `f₀` and `f₁ : Z → Y` are homotopic over `ρ : Z → A` through maps `h` with `π ∘ h = ρ`,
for a projection `π : Y → A`. -/
abbrev HomotopicOver {Y : Type u} {Z : Type v} {A : Type w} [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace A] (π : C(Y, A)) (ρ : C(Z, A))
    (f₀ f₁ : C(Z, Y)) : Prop :=
  ContinuousMap.HomotopicWith f₀ f₁ (fun h => π.comp h = ρ)

/-- `f₀` and `f₁` are fibrewise homotopic over `A`: homotopic through maps `Y → Y` that commute
with the projection `π : Y → A` at every stage. -/
abbrev FibrewiseHomotopic {Y : Type u} {A : Type w} [TopologicalSpace Y] [TopologicalSpace A]
    (π : C(Y, A)) (f₀ f₁ : C(Y, Y)) : Prop :=
  HomotopicOver π π f₀ f₁

/-- A contraction of `Δ` to the point `v₀`: a continuous map `c : Δ × I → Δ` with `c (x, 0) = v₀`
and `c (x, 1) = x`, i.e. the path `t ↦ c (x, t)` runs from `v₀` to `x`, continuously in `x`. -/
structure Contraction (Δ : Type w) [TopologicalSpace Δ] (v₀ : Δ) where
  /-- The underlying continuous map `(x, t) ↦ c (x, t)`. -/
  toContinuousMap : C(Δ × I, Δ)
  map_zero : ∀ x, toContinuousMap (x, 0) = v₀
  map_one : ∀ x, toContinuousMap (x, 1) = x

namespace Contraction

variable {Δ : Type w} [TopologicalSpace Δ] {v₀ : Δ}

/-- The path `t ↦ c (x, t)` from `v₀` to `x`. -/
def path (c : Contraction Δ v₀) (x : Δ) : C(I, Δ) := c.toContinuousMap.curry x

@[simp] theorem path_apply (c : Contraction Δ v₀) (x : Δ) (t : I) :
    c.path x t = c.toContinuousMap (x, t) := rfl

/-- The path `t ↦ c (x, t)` from `v₀` to `x`, as a `Path`. -/
def toPath (c : Contraction Δ v₀) (x : Δ) : Path v₀ x where
  toContinuousMap := c.path x
  source' := c.map_zero x
  target' := c.map_one x

@[simp] theorem toPath_apply (c : Contraction Δ v₀) (x : Δ) (t : I) :
    c.toPath x t = c.toContinuousMap (x, t) := rfl

end Contraction

section Contraction

variable {p : C(E, B)} (L : LiftingFunction p) {Δ : Type w} [TopologicalSpace Δ] {v₀ : Δ}
  (c : Contraction Δ v₀) (σ : C(Δ, B)) {b₀ : B} (hb : σ v₀ = b₀)

/-- The family of lifting problems `(x, e) ↦ (e, σ ∘ c (x, ·))`, for `x : Δ` and `e` in the fibre
over `σ v₀ = b₀`. -/
def contrPhiProb : C(Δ × fiber p b₀, mapPath p) :=
  mapPathMk p ((fiberIncl p b₀).comp ContinuousMap.snd)
    ⟨fun y => σ (c.toContinuousMap (y.1.1, y.2)), by fun_prop⟩
    (fun a => (congrArg σ (c.map_zero a.1)).trans (hb.trans a.2.2.symm))

@[simp] theorem contrPhiProb_fst (a : Δ × fiber p b₀) : (contrPhiProb c σ hb a).1.1 = a.2.1 :=
  rfl

@[simp] theorem contrPhiProb_snd (a : Δ × fiber p b₀) :
    (contrPhiProb c σ hb a).1.2 = σ.comp (c.path a.1) := rfl

include hb in
theorem contrPhi_mem (a : Δ × fiber p b₀) :
    σ a.1 = p (L.endMap (contrPhiProb c σ hb a)) :=
  ((L.proj_endMap _).trans (congrArg σ (c.map_one a.1))).symm

/-- The map `Φ : Δ × F → σ* E`, `(x, e) ↦ (x, lift (e, σ ∘ c (x, ·)) 1)`, where `F` is the fibre
over `σ v₀ = b₀` and `σ* E` the pullback of `p` along `σ`.  It commutes with the projections
to `Δ`. -/
def contrPhi : C(Δ × fiber p b₀, pullbackSpace p σ) where
  toFun a := ⟨(a.1, L.endMap (contrPhiProb c σ hb a)), contrPhi_mem L c σ hb a⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_fst.prodMk (L.endMap.continuous.comp (contrPhiProb c σ hb).continuous))
    (contrPhi_mem L c σ hb)

/-- The family of lifting problems `(x, e) ↦ (e, σ ∘ c (x, 1 - ·))`, for `(x, e)` in the
pullback `σ* E`. -/
def contrPsiProb : C(pullbackSpace p σ, mapPath p) :=
  mapPathMk p (pullbackSnd p σ)
    ⟨fun y => σ (c.toContinuousMap (y.1.1.1, unitInterval.symm y.2)), by fun_prop⟩
    (fun q => (congrArg σ (by rw [unitInterval.symm_zero]; exact c.map_one _)).trans q.2)

@[simp] theorem contrPsiProb_fst (q : pullbackSpace p σ) : (contrPsiProb c σ q).1.1 = q.1.2 :=
  rfl

@[simp] theorem contrPsiProb_snd (q : pullbackSpace p σ) (t : I) :
    (contrPsiProb c σ q).1.2 t = σ (c.toContinuousMap (q.1.1, unitInterval.symm t)) := rfl

include hb in
theorem contrPsi_mem (q : pullbackSpace p σ) : p (L.endMap (contrPsiProb c σ q)) = b₀ :=
  (L.proj_endMap _).trans
    ((congrArg σ (by rw [unitInterval.symm_one]; exact c.map_zero _)).trans hb)

/-- The map `Ψ : σ* E → Δ × F`, `(x, e) ↦ (x, lift (e, σ ∘ c (x, 1 - ·)) 1)`, where `F` is the
fibre over `σ v₀ = b₀`.  It commutes with the projections to `Δ`. -/
def contrPsi : C(pullbackSpace p σ, Δ × fiber p b₀) where
  toFun q := (q.1.1, ⟨L.endMap (contrPsiProb c σ q), contrPsi_mem L c σ hb q⟩)
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk
    ((L.endMap.continuous.comp (contrPsiProb c σ).continuous).subtype_mk
      (contrPsi_mem L c σ hb))

@[simp] theorem contrPhi_fst (a : Δ × fiber p b₀) : (contrPhi L c σ hb a).1.1 = a.1 := rfl

@[simp] theorem contrPhi_snd (a : Δ × fiber p b₀) :
    (contrPhi L c σ hb a).1.2 = L.endMap (contrPhiProb c σ hb a) := rfl

@[simp] theorem contrPsi_fst (q : pullbackSpace p σ) : (contrPsi L c σ hb q).1 = q.1.1 := rfl

@[simp] theorem contrPsi_snd (q : pullbackSpace p σ) :
    ((contrPsi L c σ hb q).2 : E) = L.endMap (contrPsiProb c σ q) := rfl

/-- `Φ` commutes with the projections to `Δ`. -/
theorem pullbackProj_comp_contrPhi :
    (pullbackProj p σ).comp (contrPhi L c σ hb) = ContinuousMap.fst := rfl

/-- `Ψ` commutes with the projections to `Δ`. -/
theorem fst_comp_contrPsi :
    (ContinuousMap.fst : C(Δ × fiber p b₀, Δ)).comp (contrPsi L c σ hb) = pullbackProj p σ := rfl

/-- `Ψ ∘ Φ` is homotopic to the identity of `Δ × F` through maps commuting with the projection
to `Δ`. -/
theorem contrPsi_comp_contrPhi_fibrewiseHomotopic :
    FibrewiseHomotopic (ContinuousMap.fst : C(Δ × fiber p b₀, Δ))
      ((contrPsi L c σ hb).comp (contrPhi L c σ hb)) (ContinuousMap.id _) := by
  let e : C(Δ × fiber p b₀, E) := (fiberIncl p b₀).comp ContinuousMap.snd
  let ρ : C((Δ × fiber p b₀) × I, B) :=
    ⟨fun y => σ (c.toContinuousMap (y.1.1, y.2)), by fun_prop⟩
  let ρ' : C((Δ × fiber p b₀) × I, B) :=
    ⟨fun y => σ (c.toContinuousMap (y.1.1, unitInterval.symm y.2)), by fun_prop⟩
  obtain ⟨H⟩ := L.homotopic_reverse e ρ ρ'
    (fun a => (congrArg σ (c.map_zero a.1)).trans (hb.trans a.2.2.symm)) (fun _ _ => rfl)
  have hp : ∀ y : I × (Δ × fiber p b₀), p (H y) = b₀ := fun y =>
    (H.prop y.1 y.2).trans y.2.2.2
  exact ⟨{ toFun := fun y => (y.2.1, ⟨H y, hp y⟩)
           continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
             (H.continuous.subtype_mk hp)
           map_zero_left := fun a => Prod.ext rfl (Subtype.ext (H.apply_zero a))
           map_one_left := fun a => Prod.ext rfl (Subtype.ext (H.apply_one a))
           prop' := fun _ => rfl }⟩

/-- `Φ ∘ Ψ` is homotopic to the identity of `σ* E` through maps commuting with the projection
to `Δ`. -/
theorem contrPhi_comp_contrPsi_fibrewiseHomotopic :
    FibrewiseHomotopic (pullbackProj p σ)
      ((contrPhi L c σ hb).comp (contrPsi L c σ hb)) (ContinuousMap.id _) := by
  let e : C(pullbackSpace p σ, E) := pullbackSnd p σ
  let ρ : C(pullbackSpace p σ × I, B) :=
    ⟨fun y => σ (c.toContinuousMap (y.1.1.1, unitInterval.symm y.2)), by fun_prop⟩
  let ρ' : C(pullbackSpace p σ × I, B) :=
    ⟨fun y => σ (c.toContinuousMap (y.1.1.1, y.2)), by fun_prop⟩
  obtain ⟨H⟩ := L.homotopic_reverse e ρ ρ'
    (fun q => by
      show σ (c.toContinuousMap (q.1.1, unitInterval.symm 0)) = p q.1.2
      rw [unitInterval.symm_zero, c.map_one]
      exact q.2)
    (fun q t => by
      show σ (c.toContinuousMap (q.1.1, t)) =
        σ (c.toContinuousMap (q.1.1, unitInterval.symm (unitInterval.symm t)))
      rw [unitInterval.symm_symm])
  have hq : ∀ y : I × pullbackSpace p σ, σ y.2.1.1 = p (H y) := fun y =>
    y.2.2.trans (H.prop y.1 y.2).symm
  exact ⟨{ toFun := fun y => ⟨(y.2.1.1, H y), hq y⟩
           continuous_toFun := Continuous.subtype_mk
             (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
               H.continuous) hq
           map_zero_left := fun q => pullbackSpace_ext p σ rfl (H.apply_zero q)
           map_one_left := fun q => pullbackSpace_ext p σ rfl (H.apply_one q)
           prop' := fun _ => rfl }⟩

end Contraction

/-! ### Naturality in the contractible base -/

section ContractionNaturality

variable {p : C(E, B)} (L : LiftingFunction p) {Δ : Type w} {Δ' : Type w'} [TopologicalSpace Δ]
  [TopologicalSpace Δ'] {v₀ : Δ} {v₀' : Δ'} (c : Contraction Δ v₀) (c' : Contraction Δ' v₀')
  (σ : C(Δ, B)) {b₀ : B} (hb : σ v₀ = b₀) (j : C(Δ', Δ))

/-- If `j : Δ' → Δ` intertwines the contractions then it sends the base point to the base
point. -/
theorem Contraction.map_basepoint
    (hj : ∀ x t, j (c'.toContinuousMap (x, t)) = c.toContinuousMap (j x, t)) : j v₀' = v₀ := by
  have := hj v₀' 0
  rwa [c'.map_zero, c.map_zero] at this

/-- The map of pullbacks `(σ ∘ j)* E → σ* E` induced by `j : Δ' → Δ`, `(x', e) ↦ (j x', e)`. -/
def pullbackMap (p : C(E, B)) (σ : C(Δ, B)) (j : C(Δ', Δ)) :
    C(pullbackSpace p (σ.comp j), pullbackSpace p σ) :=
  ⟨fun q => ⟨(j q.1.1, q.1.2), q.2⟩,
    Continuous.subtype_mk
      ((j.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)) _⟩

/-- Strict naturality of `Φ`: if `j : Δ' → Δ` intertwines the contractions, then
`Φ_σ ∘ (j × id) = (pullback map of j) ∘ Φ_{σ ∘ j}` on the nose. -/
theorem contrPhi_natural (hj : ∀ x t, j (c'.toContinuousMap (x, t)) = c.toContinuousMap (j x, t)) :
    (contrPhi L c σ hb).comp (j.prodMap (ContinuousMap.id _)) =
      (pullbackMap p σ j).comp (contrPhi L c' (σ.comp j)
        ((congrArg σ (Contraction.map_basepoint c c' j hj)).trans hb)) := by
  refine ContinuousMap.ext fun a => pullbackSpace_ext p σ rfl ?_
  show L.endMap (contrPhiProb c σ hb (j a.1, a.2)) = L.endMap (contrPhiProb c' (σ.comp j) _ a)
  congr 1
  refine mapPath_ext rfl fun t => ?_
  show σ (c.toContinuousMap (j a.1, t)) = σ (j (c'.toContinuousMap (a.1, t)))
  rw [hj]

end ContractionNaturality

end StableAdams.EtaleHomotopyType.OddSphere.Fibration
