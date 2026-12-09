module

public import StableAdams.AlgebraicTopology.Completion.StableRange.MinimalKernel
public import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTerm
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
import StableAdams.AlgebraicTopology.Completion.StableRange.CrossTermAcyclic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The kernel of the algebra map in degree `c + 2` for a minimal simplicial module

Let `R` be a field of characteristic zero all of whose elements are rational, and `G` a simplicial
`R`-module with `G_j = 0` for `j ≤ c`, `c ≥ 1`. We show that every alternating `(c+2)`-cycle of
`kerS G` (degreewise `I² ⊆ R[G]`) is an alternating boundary (`kerS_alt_boundary`), hence
`H_{c+2}(N (kerS G)) = 0` (`subsingleton_kerS_homology_plus_two_of_minimal`).

The chase, with `m = c + 1` and `Λ = mapDomain (+) : R[G × G] → R[G]`:

1. `Λ` maps the cross term `crossT` onto `kerS` (`mem_spanE`: `I²` is spanned by the
   `E(p, q) = Λ (F2 p q)`), so a cycle `x` lifts to `t ∈ crossT_{m+1}`;
2. `d t ∈ crossT_m` is killed by `Λ`, so it is a combination of symmetry and cocycle relations
   (`mem_relSub_of_addPush_eq_zero`, characteristic zero);
3. each relation in degree `m` is the boundary of an element of `crossT_{m+1} ∩ ker Λ`, built
   functorially from degeneracies: `sig a b = d ((1 - swap) β(a, b))`,
   `kap a b c = d ((ψ₂ - ψ₃) β₃(a, b, c))` (`G_{m-1} = 0` makes all faces of `a, b, c` vanish);
4. the corrected lift is a cycle of the cross term, which is acyclic in degree `m + 1 ≤ 2c + 1`
   (`crossT_boundary`, Eilenberg–Zilber); applying `Λ` to its bounding chain bounds `x`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp MonoidalCategory

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R))

/-! ### Generic identities -/

section Generic

variable {V W Y : Type*} [AddCommGroup V] [AddCommGroup W]

variable (R) in
/-- `ω(a, b, c) = [(a, b, c)] - [(0, b, c)] - [(a, b, 0)] + [(0, b, 0)]`. -/
def omega3 (a b c : V) : V × (V × V) →₀ R :=
  single (a, (b, c)) 1 - single (0, (b, c)) 1 - single (a, (b, 0)) 1 + single (0, (b, 0)) 1

lemma mapDomain_prodMap_F2 (f : V →+ W) (a b : V) :
    mapDomain (Prod.map f f) (F2 R a b) = F2 R (f a) (f b) := by
  simp [F2, mapDomain_add, mapDomain_sub, mapDomain_single]

lemma mapDomain_prodMap3_omega3 (f : V →+ W) (a b c : V) :
    mapDomain (Prod.map f (Prod.map f f)) (omega3 R a b c) = omega3 R (f a) (f b) (f c) := by
  simp [omega3, mapDomain_add, mapDomain_sub, mapDomain_single]

lemma mapDomain_swap_F2 (a b : V) : mapDomain Prod.swap (F2 R a b) = F2 R b a := by
  simp only [F2, mapDomain_add, mapDomain_sub, mapDomain_single, Prod.swap_prod_mk]
  abel

lemma omega3_zero_left (b c : V) : omega3 R (0 : V) b c = 0 := by
  simp [omega3]

lemma omega3_zero_right (a b : V) : omega3 R a b (0 : V) = 0 := by
  simp [omega3]

lemma mapDomain_omega3_of_left (f : V × (V × V) → Y) (hf : ∀ x y z, f (x, (y, z)) = f (0, (y, z)))
    (a b c : V) : mapDomain f (omega3 R a b c) = 0 := by
  simp only [omega3, mapDomain_add, mapDomain_sub, mapDomain_single]
  rw [hf a b c, hf a b 0]
  abel

lemma mapDomain_omega3_of_right (f : V × (V × V) → Y) (hf : ∀ x y z, f (x, (y, z)) = f (x, (y, 0)))
    (a b c : V) : mapDomain f (omega3 R a b c) = 0 := by
  simp only [omega3, mapDomain_add, mapDomain_sub, mapDomain_single]
  rw [hf a b c, hf 0 b c]
  abel

lemma Psi_omega3 (a b c : V) :
    mapDomain (fun p : V × (V × V) => (p.1 + p.2.1, p.2.2)) (omega3 R a b c)
      - mapDomain (fun p : V × (V × V) => (p.1, p.2.1 + p.2.2)) (omega3 R a b c) = kap R a b c := by
  simp only [omega3, kap, F2, mapDomain_add, mapDomain_sub, mapDomain_single, zero_add, add_zero]
  abel

lemma aug_addPush_of_mem' {V : Type u} [AddCommGroup V] {w : V × V →₀ R}
    (hw : w ∈ crossSub R V) : aug R (addPush w) = 0 := by
  have hw' := mem_crossSub.1 hw
  have h1 : aug R w = aug R (mapDomain zero1 (mapDomain zero2 w)) := by
    rw [aug_mapDomain, aug_mapDomain]
  rw [addPush, aug_mapDomain, h1, hw'.2, mapDomain_zero]
  simp [aug]

lemma evalSum_addPush' {V : Type u} [AddCommGroup V] [Module R V] (w : V × V →₀ R) :
    evalSum (addPush w) = evalSum (mapDomain Prod.fst w) + evalSum (mapDomain Prod.snd w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp [addPush, evalSum_zero]
  | add v w hv hw =>
    simp only [addPush, mapDomain_add, evalSum_add] at hv hw ⊢
    rw [hv, hw]; abel
  | single p c =>
    simp only [addPush, mapDomain_single, evalSum_single]
    exact smul_add c p.1 p.2

lemma evalSum_addPush_of_mem' {V : Type u} [AddCommGroup V] [Module R V] {w : V × V →₀ R}
    (hw : w ∈ crossSub R V) : evalSum (addPush w) = 0 := by
  have hw' := mem_crossSub.1 hw
  have h1 : mapDomain Prod.fst w = mapDomain Prod.fst (mapDomain zero2 w) := by
    rw [← mapDomain_comp]; rfl
  have h2 : mapDomain Prod.snd w = mapDomain Prod.snd (mapDomain zero1 w) := by
    rw [← mapDomain_comp]; rfl
  rw [evalSum_addPush', h1, h2, hw'.1, hw'.2, mapDomain_zero, mapDomain_zero, evalSum_zero,
    add_zero]

end Generic

/-! ### Faces of the elementary chains -/

section Faces

/-- `F2 a b` in `R[(X2 G)_k]`. -/
def F2X {k : ℕ} (x y : G _⦋k⦌) : (X2 G) _⦋k⦌ →₀ R := F2 R x y

lemma F2X_eq {k : ℕ} (x y : G _⦋k⦌) : F2X (R := R) G x y = F2 R x y := rfl

lemma F2X_zero_left {k : ℕ} (y : G _⦋k⦌) : F2X (R := R) G 0 y = 0 := F2_zero_left y

lemma F2X_zero_right {k : ℕ} (x : G _⦋k⦌) : F2X (R := R) G x 0 = 0 := F2_zero_right x

lemma mapDomain_δ_F2X {n : ℕ} (i : Fin (n + 2)) (x y : G _⦋n + 1⦌) :
    mapDomain ((X2 G).δ i) (F2X (R := R) G x y) = F2X G ((G.δ i).hom x) ((G.δ i).hom y) :=
  mapDomain_prodMap_F2 (G.δ i).hom.toAddMonoidHom x y

/-- `ω(a, b, c)` in `R[(X3 G)_k]`. -/
def omega {k : ℕ} (a b c : G _⦋k⦌) : (X3 G) _⦋k⦌ →₀ R := omega3 R a b c

lemma omega_zero_left {k : ℕ} (b c : G _⦋k⦌) : omega (R := R) G 0 b c = 0 :=
  omega3_zero_left b c

lemma omega_zero_right {k : ℕ} (a b : G _⦋k⦌) : omega (R := R) G a b 0 = 0 :=
  omega3_zero_right a b

lemma mapDomain_δ_omega {n : ℕ} (i : Fin (n + 2)) (a b c : G _⦋n + 1⦌) :
    mapDomain ((X3 G).δ i) (omega (R := R) G a b c) =
      omega G ((G.δ i).hom a) ((G.δ i).hom b) ((G.δ i).hom c) :=
  mapDomain_prodMap3_omega3 (G.δ i).hom.toAddMonoidHom a b c

variable {G}

variable {n : ℕ}

lemma δ0_σ0' (x : G _⦋n + 1⦌) : (G.δ 0).hom ((G.σ 0).hom x) = x := by
  have := δ_σ_self (G := G) (0 : Fin (n + 2)) x
  simpa using this

lemma δ1_σ0' (x : G _⦋n + 1⦌) : (G.δ 1).hom ((G.σ 0).hom x) = x := by
  have := δ_σ_succ (G := G) (0 : Fin (n + 2)) x
  simpa using this

lemma δ1_σ1' (x : G _⦋n + 1⦌) : (G.δ 1).hom ((G.σ 1).hom x) = x := by
  have := δ_σ_self (G := G) (1 : Fin (n + 2)) x
  have e : (1 : Fin (n + 2)).castSucc = 1 := by simp
  rw [e] at this
  exact this

variable (hz : ∀ x : G _⦋n⦌, x = 0)
include hz

lemma faces_zero (x : G _⦋n + 1⦌) : ∀ i : Fin (n + 2), (G.δ i).hom x = 0 := fun _ => hz _

lemma δ0_σ1 (x : G _⦋n + 1⦌) : (G.δ 0).hom ((G.σ 1).hom x) = 0 :=
  BKCompleteness.δ_σ_eq_zero x (faces_zero hz x) 1 0
    (Fin.ne_of_val_ne (by simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_one]; omega))
    (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero, Fin.val_one]; omega))

lemma δss_σ0 (x : G _⦋n + 1⦌) (j : Fin (n + 1)) :
    (G.δ j.succ.succ).hom ((G.σ 0).hom x) = 0 :=
  BKCompleteness.δ_σ_eq_zero x (faces_zero hz x) 0 _
    (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_castSucc, Fin.val_zero]; omega))
    (Fin.ne_of_val_ne (by simp only [Fin.val_succ, Fin.val_zero]; omega))

omit hz in
variable (G) in
/-- `β(a, b) = F2(s₀ a, s₀ b) - F2(s₀ a, s₁ b)`. -/
def beta (a b : G _⦋n + 1⦌) : (X2 G) _⦋n + 2⦌ →₀ R :=
  F2X G ((G.σ 0).hom a) ((G.σ 0).hom b) - F2X G ((G.σ 0).hom a) ((G.σ 1).hom b)

/-- `d β(a, b) = F2 a b`. -/
lemma dA_beta (a b : G _⦋n + 1⦌) : dA R (X2 G) (n + 1) (beta G a b) = F2X G a b := by
  rw [dA_apply]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, beta, mapDomain_sub, mapDomain_δ_F2X,
    δ0_σ0', δ0_σ1 hz, δ1_σ0', δ1_σ1', δss_σ0 hz, F2X_zero_left, F2X_zero_right, sub_zero,
    sub_self, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]

omit hz in
variable (G) in
/-- `β₃(a, b, c) = ω(s₀ a, s₀ b, s₀ c) - ω(s₀ a, s₀ b, s₁ c)`. -/
def beta3 (a b c : G _⦋n + 1⦌) : (X3 G) _⦋n + 2⦌ →₀ R :=
  omega G ((G.σ 0).hom a) ((G.σ 0).hom b) ((G.σ 0).hom c)
    - omega G ((G.σ 0).hom a) ((G.σ 0).hom b) ((G.σ 1).hom c)

/-- `d β₃(a, b, c) = ω(a, b, c)`. -/
lemma dA_beta3 (a b c : G _⦋n + 1⦌) :
    dA R (X3 G) (n + 1) (beta3 G a b c) = omega G a b c := by
  rw [dA_apply]
  simp only [Fin.sum_univ_succ, Fin.succ_zero_eq_one, beta3, mapDomain_sub, mapDomain_δ_omega,
    δ0_σ0', δ0_σ1 hz, δ1_σ0', δ1_σ1', δss_σ0 hz, omega_zero_left, omega_zero_right, sub_zero,
    sub_self, smul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one]

end Faces

/-! ### The relations bound in `crossT ∩ ker Λ` -/

section Relations

/-- `Λ = mapDomain (+)`, as a linear map. -/
abbrev addL (k : ℕ) : ((X2 G) _⦋k⦌ →₀ R) →ₗ[R] ((U G) _⦋k⦌ →₀ R) :=
  lmapDomain R R ((addM G).app (op ⦋k⦌))

lemma addL_apply (k : ℕ) (w : (X2 G) _⦋k⦌ →₀ R) : addL G k w = addPush w := rfl

/-- The relation part `crossT ∩ ker Λ`. -/
def relK (k : ℕ) : Submodule R ((X2 G) _⦋k⦌ →₀ R) := crossT G k ⊓ LinearMap.ker (addL G k)

lemma mapDomain_omega_of_left {k : ℕ} {Y : Type u} (f : (X3 G) _⦋k⦌ → Y)
    (hf : ∀ x y z : G _⦋k⦌, f (x, (y, z)) = f (0, (y, z))) (a b c : G _⦋k⦌) :
    mapDomain f (omega (R := R) G a b c) = 0 :=
  mapDomain_omega3_of_left (R := R) (V := G _⦋k⦌) f hf a b c

lemma mapDomain_omega_of_right {k : ℕ} {Y : Type u} (f : (X3 G) _⦋k⦌ → Y)
    (hf : ∀ x y z : G _⦋k⦌, f (x, (y, z)) = f (x, (y, 0))) (a b c : G _⦋k⦌) :
    mapDomain f (omega (R := R) G a b c) = 0 :=
  mapDomain_omega3_of_right (R := R) (V := G _⦋k⦌) f hf a b c

lemma mapDomain_beta3_of_left {n : ℕ} {Y : Type u} (f : (X3 G) _⦋n + 2⦌ → Y)
    (hf : ∀ x y z, f (x, (y, z)) = f (0, (y, z))) (a b c : G _⦋n + 1⦌) :
    mapDomain f (beta3 (R := R) G a b c) = 0 := by
  rw [beta3, mapDomain_sub, mapDomain_omega_of_left G f hf, mapDomain_omega_of_left G f hf,
    sub_zero]

lemma mapDomain_beta3_of_right {n : ℕ} {Y : Type u} (f : (X3 G) _⦋n + 2⦌ → Y)
    (hf : ∀ x y z, f (x, (y, z)) = f (x, (y, 0))) (a b c : G _⦋n + 1⦌) :
    mapDomain f (beta3 (R := R) G a b c) = 0 := by
  rw [beta3, mapDomain_sub, mapDomain_omega_of_right G f hf, mapDomain_omega_of_right G f hf,
    sub_zero]

/-- `Ψ = R[ψ₂] - R[ψ₃]`. -/
def Psi (k : ℕ) (w : (X3 G) _⦋k⦌ →₀ R) : (X2 G) _⦋k⦌ →₀ R :=
  mapDomain ((psi2 G).app _) w - mapDomain ((psi3 G).app _) w

lemma Psi_omega {k : ℕ} (a b c : G _⦋k⦌) :
    Psi G k (omega (R := R) G a b c) = kap R a b c :=
  Psi_omega3 (R := R) (V := G _⦋k⦌) a b c

lemma dA_Psi {k : ℕ} (w : (X3 G) _⦋k + 1⦌ →₀ R) :
    dA R (X2 G) k (Psi G (k + 1) w) = Psi G k (dA R (X3 G) k w) := by
  simp only [Psi, map_sub, dA_natural]

lemma F2X_mem_crossT {k : ℕ} (a b : G _⦋k⦌) : F2X (R := R) G a b ∈ crossT G k := by
  rw [crossT_eq, F2X_eq]; exact F2_mem_crossSub a b

lemma swap_mem_crossT {k : ℕ} {w : (X2 G) _⦋k⦌ →₀ R} (hw : w ∈ crossT G k) :
    mapDomain ((swapM G).app _) w ∈ crossT G k := by
  rw [mem_crossT] at hw ⊢
  rw [← mapDomain_comp, ← mapDomain_comp]
  exact ⟨by rw [show (⇑(ConcreteCategory.hom ((e21 G).app (op ⦋k⦌))) ∘
      ⇑(ConcreteCategory.hom ((swapM G).app (op ⦋k⦌)))) =
      ⇑(ConcreteCategory.hom ((swapM G).app _)) ∘ ⇑(ConcreteCategory.hom ((e12 G).app _)) from rfl,
      mapDomain_comp, hw.2, mapDomain_zero],
    by rw [show (⇑(ConcreteCategory.hom ((e12 G).app (op ⦋k⦌))) ∘
      ⇑(ConcreteCategory.hom ((swapM G).app (op ⦋k⦌)))) =
      ⇑(ConcreteCategory.hom ((swapM G).app _)) ∘ ⇑(ConcreteCategory.hom ((e21 G).app _)) from rfl,
      mapDomain_comp, hw.1, mapDomain_zero]⟩

lemma mapDomain_swap_F2X {k : ℕ} (a b : G _⦋k⦌) :
    mapDomain ((swapM G).app _) (F2X (R := R) G a b) = F2X G b a :=
  mapDomain_swap_F2 (R := R) (V := G _⦋k⦌) a b

variable {G} {n : ℕ} (hz : ∀ x : G _⦋n⦌, x = 0)
include hz

omit hz in
lemma Psi_beta3_mem (a b c : G _⦋n + 1⦌) :
    Psi G (n + 2) (beta3 (R := R) G a b c) ∈ relK G (n + 2) := by
  refine ⟨(mem_crossT G).2 ⟨?_, ?_⟩, ?_⟩
  · rw [Psi, mapDomain_sub, ← mapDomain_comp, ← mapDomain_comp,
      mapDomain_beta3_of_left G _ (fun _ _ _ => rfl), mapDomain_beta3_of_left G _
        (fun _ _ _ => rfl), sub_zero]
  · rw [Psi, mapDomain_sub, ← mapDomain_comp, ← mapDomain_comp,
      mapDomain_beta3_of_right G _ (fun _ _ _ => rfl), mapDomain_beta3_of_right G _
        (fun _ _ _ => rfl), sub_zero]
  · show lmapDomain R R ((addM G).app (op ⦋n + 2⦌)) _ = 0
    rw [lmapDomain_apply, Psi, mapDomain_sub, ← mapDomain_comp, ← mapDomain_comp]
    have : (⇑(ConcreteCategory.hom ((addM G).app (op ⦋n + 2⦌))) ∘
        ⇑(ConcreteCategory.hom ((psi2 G).app (op ⦋n + 2⦌)))) =
        ⇑(ConcreteCategory.hom ((addM G).app (op ⦋n + 2⦌))) ∘
          ⇑(ConcreteCategory.hom ((psi3 G).app (op ⦋n + 2⦌))) := by
      funext p
      exact add_assoc p.1 p.2.1 p.2.2
    rw [this, sub_self]

lemma kap_mem_map (a b c : G _⦋n + 1⦌) :
    kap R a b c ∈ (relK G (n + 2)).map (dA R (X2 G) (n + 1)) :=
  ⟨_, Psi_beta3_mem a b c, by rw [dA_Psi, dA_beta3 hz, Psi_omega]⟩

lemma sig_mem_map (a b : G _⦋n + 1⦌) :
    sig R a b ∈ (relK G (n + 2)).map (dA R (X2 G) (n + 1)) := by
  have hβ : beta G a b ∈ crossT G (n + 2) :=
    Submodule.sub_mem _ (F2X_mem_crossT G _ _) (F2X_mem_crossT G _ _)
  refine ⟨beta G a b - mapDomain ((swapM G).app _) (beta G a b),
    ⟨Submodule.sub_mem _ hβ (swap_mem_crossT G hβ), ?_⟩, ?_⟩
  · show lmapDomain R R ((addM G).app (op ⦋n + 2⦌)) _ = 0
    rw [map_sub, lmapDomain_apply, lmapDomain_apply, ← mapDomain_comp]
    have : (⇑(ConcreteCategory.hom ((addM G).app (op ⦋n + 2⦌))) ∘
        ⇑(ConcreteCategory.hom ((swapM G).app (op ⦋n + 2⦌)))) =
        ⇑(ConcreteCategory.hom ((addM G).app (op ⦋n + 2⦌))) := by
      funext p
      exact add_comm p.2 p.1
    rw [this, sub_self]
  · rw [map_sub, dA_natural, dA_beta hz, mapDomain_swap_F2X]
    rfl

/-- **Every relation in degree `n + 1` bounds in `crossT ∩ ker Λ`.** -/
lemma relSub_le_map : relSub R (G _⦋n + 1⦌) ≤ (relK G (n + 2)).map (dA R (X2 G) (n + 1)) := by
  refine Submodule.span_le.2 ?_
  rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
  · exact sig_mem_map hz p.1 p.2
  · exact kap_mem_map hz p.1 p.2.1 p.2.2

end Relations

/-! ### The chase -/

section Chase

/-- The underlying formal combination of an element of `kerS G`, as a linear map. -/
def kL (k : ℕ) : (kerS G) _⦋k⦌ →ₗ[R] ((U G) _⦋k⦌ →₀ R) :=
  (Vsub R (G _⦋k⦌)).subtype ∘ₗ (LinearMap.ker ((eps G).app (op ⦋k⦌)).hom).subtype

lemma kL_apply {k : ℕ} (w : (kerS G) _⦋k⦌) : kL G k w = kval G w := rfl

lemma kL_injective (k : ℕ) : Function.Injective (kL G k) := fun _ _ h => kerS_ext G h

/-- The alternating differential of `kerS G`, on underlying combinations. -/
lemma kL_d (k : ℕ) (w : (kerS G) _⦋k + 1⦌) :
    kL G k ((((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (kerS G)).d (k + 1) k).hom w) =
      dA R (U G) k (kL G (k + 1) w) := by
  have h := congrArg (fun f => f.hom w)
    (((alternatingFaceMapComplex (ModuleCat.{u} R)).map (kerι G ≫ imap R (U G))).comm (k + 1) k)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
  rw [← d_eq_dA]
  exact h.symm

lemma aug_addPush_of_mem {k : ℕ} {w : (X2 G) _⦋k⦌ →₀ R} (hw : w ∈ crossT G k) :
    aug R (addPush w) = 0 :=
  aug_addPush_of_mem' (by rw [← crossT_eq]; exact hw)

lemma evalSum_addPush_of_mem {k : ℕ} {w : (X2 G) _⦋k⦌ →₀ R} (hw : w ∈ crossT G k) :
    evalSum (addPush w) = 0 :=
  evalSum_addPush_of_mem' (by rw [← crossT_eq]; exact hw)

end Chase

section Main

/-- **The chase.** Over a field of characteristic zero whose elements are rational, for `G` with
`G_j = 0` for `j ≤ c`, `c ≥ 1`, every alternating `(c+2)`-cycle of `kerS G` is a boundary. -/
theorem kerS_alt_boundary {R : Type u} [Field R] [CharZero R]
    (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c) {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hc : 1 ≤ c) (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) (x : (kerS G) _⦋c + 2⦌)
    (hx : (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (kerS G)).d (c + 2) (c + 1)).hom x
      = 0) :
    ∃ y : (kerS G) _⦋c + 3⦌,
      (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (kerS G)).d (c + 3) (c + 2)).hom y = x := by
  have hz : ∀ x : G _⦋c⦌, x = 0 := hmin c le_rfl
  -- 1. lift to the cross term
  have hspan : spanE R (G _⦋c + 2⦌) ≤ (crossT G (c + 2)).map (addL G (c + 2)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨p, q⟩, rfl⟩
    exact ⟨F2X G p q, F2X_mem_crossT G p q, addPush_F2 (R := R) p q⟩
  obtain ⟨t, ht, htx⟩ := hspan (mem_spanE hR (kL G _ x) ((mem_Vsub R _).1 (kval_mem G x))
    (evalSum_kval G x))
  -- 2. its boundary is a relation
  have hdt : dA R (X2 G) (c + 1) t ∈ crossT G (c + 1) := dA_mem_crossT G ht
  have hΛ : addL G (c + 1) (dA R (X2 G) (c + 1) t) = 0 := by
    have h1 : addL G (c + 1) (dA R (X2 G) (c + 1) t) = dA R (U G) (c + 1) (addL G (c + 2) t) :=
      (dA_natural (addM G) (c + 1) t).symm
    rw [h1, htx, ← kL_d, hx, map_zero]
  have hrel : dA R (X2 G) (c + 1) t ∈ relSub R (G _⦋c + 1⦌) :=
    mem_relSub_of_addPush_eq_zero (by rw [← crossT_eq]; exact hdt) hΛ
  -- 3. bound the relation inside `crossT ∩ ker Λ`
  obtain ⟨κ, hκ, hκd⟩ := relSub_le_map hz hrel
  have hκΛ : addL G (c + 2) κ = 0 := LinearMap.mem_ker.1 hκ.2
  -- 4. the corrected lift is a cycle of the cross term
  have hmem : t - κ ∈ crossT G (c + 2) := Submodule.sub_mem _ ht hκ.1
  have hcyc : dA R (X2 G) (c + 1) (t - κ) = 0 := by rw [map_sub, hκd, sub_self]
  obtain ⟨τ, hτ, hτd⟩ := crossT_boundary G hmin (n := c + 1) (by omega) hmem hcyc
  -- 5. push the bounding chain to `kerS G`
  refine ⟨mkK G (addPush τ) (aug_addPush_of_mem G hτ) (evalSum_addPush_of_mem G hτ), ?_⟩
  apply kL_injective G
  rw [kL_d]
  have h2 : dA R (U G) (c + 2) (addL G (c + 3) τ) = addL G (c + 2) (dA R (X2 G) (c + 2) τ) :=
    dA_natural (addM G) (c + 2) τ
  change dA R (U G) (c + 2) (addL G (c + 3) τ) = kL G (c + 2) x
  rw [h2]
  change addL G (c + 2) (dA R (X2 G) (c + 1 + 1) τ) = kL G (c + 2) x
  rw [hτd, map_sub, htx, hκΛ, sub_zero]

end Main

end StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange.Two
