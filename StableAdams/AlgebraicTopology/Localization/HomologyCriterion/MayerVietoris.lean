module

public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.Bockstein
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.MayerVietoris
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.RingTheory.Localization.Int.LocalAddCommGroup
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Zero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Locality of positive-degree homology along Mayer–Vietoris pushouts

* `injective_smul_of_exact`, `surjective_smul_of_exact`: the four-lemma for multiplication by a
  fixed integer along an exact sequence of abelian groups;
* **`isLocal_homology_pushout`**: for a pushout square of simplicial sets with monomorphic top map
  `X₁ ↪ X₂`, `X₁ → X₃`, if the positive-degree integral homology of `X₁, X₂, X₃` is `S`-local,
  `S`-multiplication is injective on `H_0(X₁)` and `H_0(X₁) → H_0(X₂) ⊕ H_0(X₃)` is injective, then the
  positive-degree integral homology of the pushout `X₄` is `S`-local. No locality is claimed or
  needed in degree zero.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

section Algebra

variable {A B C D E : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup E]

/-- Injectivity of `s •` in the middle of an exact sequence `A → B → C → D`. -/
theorem injective_smul_of_exact (f : A →+ B) (g : B →+ C) (h : C →+ D)
    (hgf : ∀ a, g (f a) = 0)
    (hfg : ∀ b, g b = 0 → ∃ a, f a = b) (hgh : ∀ c, h c = 0 → ∃ b, g b = c) (s : ℤ)
    (hA : Function.Surjective (fun a : A => s • a)) (hB : Function.Injective (fun b : B => s • b))
    (hD : Function.Injective (fun d : D => s • d)) : Function.Injective (fun c : C => s • c) := by
  have key : ∀ c : C, s • c = 0 → c = 0 := by
    intro c hc
    have h1 : s • h c = s • 0 := by rw [← map_zsmul, hc, map_zero, smul_zero]
    obtain ⟨b, rfl⟩ := hgh c (hD h1)
    have h2 : g (s • b) = 0 := by rw [map_zsmul, hc]
    obtain ⟨a, ha⟩ := hfg _ h2
    obtain ⟨a', rfl⟩ := hA a
    have : s • f a' = s • b := by rw [← map_zsmul]; exact ha
    rw [← hB this]
    exact hgf a'
  intro c c' hcc
  have : s • (c - c') = 0 := by
    simp only at hcc
    rw [smul_sub, hcc, sub_self]
  exact sub_eq_zero.1 (key _ this)

/-- Surjectivity of `s •` in the middle of an exact sequence `B → C → D → E`. -/
theorem surjective_smul_of_exact (g : B →+ C) (h : C →+ D) (k : D →+ E)
    (hgh : ∀ c, h c = 0 → ∃ b, g b = c) (hhk : ∀ d, k d = 0 → ∃ c, h c = d)
    (hkh : ∀ c, k (h c) = 0) (s : ℤ)
    (hB : Function.Surjective (fun b : B => s • b)) (hD : Function.Surjective (fun d : D => s • d))
    (hE : Function.Injective (fun e : E => s • e)) : Function.Surjective (fun c : C => s • c) := by
  intro c
  obtain ⟨d, hd⟩ := hD (h c)
  simp only at hd
  have hkd : k d = 0 := by
    apply hE
    simp only
    rw [← map_zsmul, hd, hkh, smul_zero]
  obtain ⟨c', rfl⟩ := hhk d hkd
  have : h (c - s • c') = 0 := by
    rw [map_sub, map_zsmul, hd, sub_self]
  obtain ⟨b, hb⟩ := hgh _ this
  obtain ⟨b', rfl⟩ := hB b
  refine ⟨c' + g b', ?_⟩
  simp only
  rw [smul_add, ← map_zsmul, hb]
  abel

/-- Surjectivity of `s •` on `C` when `B → C` is surjective. -/
theorem surjective_smul_of_surjective (g : B →+ C) (hg : Function.Surjective g) (s : ℤ)
    (hB : Function.Surjective (fun b : B => s • b)) : Function.Surjective (fun c : C => s • c) := by
  intro c
  obtain ⟨b, rfl⟩ := hg c
  obtain ⟨b', rfl⟩ := hB b
  exact ⟨g b', by simp [map_zsmul]⟩

theorem isLocal_of_addEquiv {S : Submonoid ℤ} (e : A ≃+ B) (h : LocalizationCalculus.IsLocal S A) :
    LocalizationCalculus.IsLocal S B := by
  intro s hs
  have : (fun b : B => s • b) = e ∘ (fun a : A => s • a) ∘ e.symm := by
    funext b
    simp [map_zsmul]
  rw [this]
  exact e.bijective.comp ((h s hs).comp e.symm.bijective)

theorem isLocal_prod {S : Submonoid ℤ} (hA : LocalizationCalculus.IsLocal S A)
    (hB : LocalizationCalculus.IsLocal S B) : LocalizationCalculus.IsLocal S (A × B) := by
  intro s hs
  have : (fun x : A × B => s • x) = Prod.map (fun a : A => s • a) (fun b : B => s • b) := by
    funext x
    rfl
  rw [this]
  exact (hA s hs).prodMap (hB s hs)

end Algebra

section MV

variable (S : Submonoid ℤ) {X₁ X₂ X₃ X₄ : SSet.{u}} {t : X₁ ⟶ X₂} {l : X₁ ⟶ X₃} {r : X₂ ⟶ X₄}
  {b : X₃ ⟶ X₄}

/-- Integral homology of a simplicial set (coefficients `ULift ℤ`). -/
abbrev HZ (X : SSet.{u}) (n : ℕ) : ModuleCat.{u} (ULift.{u} ℤ) := X.homology Zl.{u} n

/-- The biproduct in `ModuleCat` is the product. -/
def biprodAddEquiv (M N : ModuleCat.{u} (ULift.{u} ℤ)) : (↑M × ↑N) ≃+ ↑(M ⊞ N : ModuleCat.{u} _) where
  toFun y := (ModuleCat.biprodIsoProd M N).inv.hom y
  invFun x := (ModuleCat.biprodIsoProd M N).hom.hom x
  left_inv y := by
    change ((ModuleCat.biprodIsoProd M N).inv ≫ (ModuleCat.biprodIsoProd M N).hom).hom y = y
    rw [Iso.inv_hom_id]
    rfl
  right_inv x := by
    change ((ModuleCat.biprodIsoProd M N).hom ≫ (ModuleCat.biprodIsoProd M N).inv).hom x = x
    rw [Iso.hom_inv_id]
    rfl
  map_add' a b := map_add (ModuleCat.biprodIsoProd M N).inv.hom a b

theorem isLocal_biprod {M N : ModuleCat.{u} (ULift.{u} ℤ)} (hM : LocalizationCalculus.IsLocal S M)
    (hN : LocalizationCalculus.IsLocal S N) : LocalizationCalculus.IsLocal S (M ⊞ N : ModuleCat.{u} _) :=
  isLocal_of_addEquiv (biprodAddEquiv M N) (isLocal_prod hM hN)

/-- **Mayer–Vietoris locality.** -/
theorem isLocal_homology_pushout (sq : IsPushout t l r b) [Mono t]
    (h₁ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₁ (n + 1)))
    (h₂ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₂ (n + 1)))
    (h₃ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₃ (n + 1)))
    (h₁₀ : ∀ s ∈ S, Function.Injective (fun x : HZ X₁ 0 => s • x))
    (h₀ : Function.Injective (SSet.mayerVietorisToBiprod Zl.{u} t l 0).hom) :
    ∀ n, LocalizationCalculus.IsLocal S (HZ X₄ (n + 1)) := by
  intro n s hs
  have hBi : ∀ m, LocalizationCalculus.IsLocal S (HZ X₂ (m + 1) ⊞ HZ X₃ (m + 1) : ModuleCat.{u} _) :=
    fun m => isLocal_biprod S (h₂ m) (h₃ m)
  -- the exact pieces
  have e₂ := (SSet.mayerVietoris_exact₂ Zl.{u} sq (n + 1)).moduleCat_range_eq_ker
  have e₃ := (SSet.mayerVietoris_exact₃ Zl.{u} sq (n + 1) n).moduleCat_range_eq_ker
  have e₁ := (SSet.mayerVietoris_exact₁ Zl.{u} sq (n + 1) n).moduleCat_range_eq_ker
  let f := (SSet.mayerVietorisToBiprod Zl.{u} t l (n + 1)).hom.toAddMonoidHom
  let g := (SSet.mayerVietorisFromBiprod Zl.{u} r b (n + 1)).hom.toAddMonoidHom
  let δ := (SSet.mayerVietorisδ Zl.{u} sq (n + 1) n).hom.toAddMonoidHom
  let k := (SSet.mayerVietorisToBiprod Zl.{u} t l n).hom.toAddMonoidHom
  have hgf : ∀ a, g (f a) = 0 := fun a => by
    exact congrArg (fun φ => ModuleCat.Hom.hom φ a)
      (SSet.mayerVietorisToBiprod_fromBiprod Zl.{u} sq.toCommSq (n + 1))
  have hkδ : ∀ c, k (δ c) = 0 := fun c => by
    exact congrArg (fun φ => ModuleCat.Hom.hom φ c) (SSet.mayerVietorisδ_toBiprod Zl.{u} sq (n + 1) n)
  have hfg : ∀ x, g x = 0 → ∃ a, f a = x := fun x hx => by
    have : x ∈ LinearMap.ker (SSet.mayerVietorisFromBiprod Zl.{u} r b (n + 1)).hom := hx
    rw [← e₂] at this
    exact this
  have hgh : ∀ c, δ c = 0 → ∃ x, g x = c := fun c hc => by
    have : c ∈ LinearMap.ker (SSet.mayerVietorisδ Zl.{u} sq (n + 1) n).hom := hc
    rw [← e₃] at this
    exact this
  have hhk : ∀ d, k d = 0 → ∃ c, δ c = d := fun d hd => by
    have : d ∈ LinearMap.ker (SSet.mayerVietorisToBiprod Zl.{u} t l n).hom := hd
    rw [← e₁] at this
    exact this
  refine ⟨injective_smul_of_exact f g δ hgf hfg hgh s (h₁ n s hs).2 (hBi n s hs).1 ?_, ?_⟩
  · cases n with
    | zero => exact h₁₀ s hs
    | succ n => exact (h₁ n s hs).1
  · cases n with
    | zero =>
      have hδ0 : ∀ c, δ c = 0 := fun c => h₀ ((hkδ c).trans (map_zero _).symm)
      exact surjective_smul_of_surjective g (fun c => hgh c (hδ0 c)) s (hBi 0 s hs).2
    | succ n =>
      exact surjective_smul_of_exact g δ k hgh hhk hkδ s (hBi (n + 1) s hs).2 (h₁ n s hs).2
        (hBi n s hs).1

/-- `s •` is injective on `H_0` of a connected simplicial set, for `s ≠ 0`. -/
theorem injective_smul_HZ_zero (X : SSet.{u}) [X.IsConnected] {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun x : HZ X 0 => s • x) := by
  let e := (asIso (X.homology₀ε Zl.{u})).toLinearEquiv
  intro a b hab
  apply e.injective
  have h := congrArg e hab
  simp only [map_zsmul] at h
  apply ULift.ext
  have h' := congrArg ULift.down h
  change s • (e a).down = s • (e b).down at h'
  simp only [smul_eq_mul] at h'
  exact mul_left_cancel₀ hs h'

/-- The first Mayer–Vietoris map is injective in degree zero for connected `X₁, X₂`. -/
theorem injective_toBiprod_zero (t : X₁ ⟶ X₂) (l : X₁ ⟶ X₃) [X₁.IsConnected] [X₂.IsConnected] :
    Function.Injective (SSet.mayerVietorisToBiprod Zl.{u} t l 0).hom := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have h1 : (SSet.homologyMap t Zl.{u} 0).hom x = 0 := by
    have := congrArg (biprod.fst : HZ X₂ 0 ⊞ HZ X₃ 0 ⟶ _).hom hx
    rw [map_zero, ← ModuleCat.comp_apply, SSet.mayerVietorisToBiprod_fst] at this
    exact this
  have h2 : (X₁.homology₀ε Zl.{u}).hom x = 0 := by
    rw [← SSet.homologyMap_homology₀ε Zl.{u} t, ModuleCat.comp_apply, h1, map_zero]
  have := (asIso (X₁.homology₀ε Zl.{u})).toLinearEquiv.injective (h2.trans (map_zero _).symm)
  rw [Submodule.mem_bot]
  exact this

/-- **Mayer–Vietoris locality, connected form.** -/
theorem isLocal_homology_pushout_of_connected (sq : IsPushout t l r b) [Mono t] [X₁.IsConnected]
    [X₂.IsConnected] (hS : ∀ s ∈ S, s ≠ 0)
    (h₁ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₁ (n + 1)))
    (h₂ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₂ (n + 1)))
    (h₃ : ∀ n, LocalizationCalculus.IsLocal S (HZ X₃ (n + 1))) :
    ∀ n, LocalizationCalculus.IsLocal S (HZ X₄ (n + 1)) :=
  isLocal_homology_pushout S sq h₁ h₂ h₃ (fun s hs => injective_smul_HZ_zero X₁ (hS s hs))
    (injective_toBiprod_zero t l)

end MV

section Union

variable (S : Submonoid ℤ) {K : SSet.{u}}

/-- Positive-degree integral homology of a subcomplex is `S`-local. -/
def PosLocal (A : K.Subcomplex) : Prop := ∀ n, LocalizationCalculus.IsLocal S (HZ (A : SSet.{u}) (n + 1))

/-- A union of two connected subcomplexes with nonempty intersection is connected. -/
theorem isConnected_sup (A B : K.Subcomplex) [(A : SSet.{u}).IsConnected] [(B : SSet.{u}).IsConnected]
    (h : ((A ⊓ B : K.Subcomplex) : SSet.{u}).Nonempty) : ((A ⊔ B : K.Subcomplex) : SSet.{u}).IsConnected := by
  obtain ⟨⟨c, hc⟩⟩ := h
  have hcA : c ∈ A.obj _ := hc.1
  have hcB : c ∈ B.obj _ := hc.2
  have hU : ((A ⊔ B : K.Subcomplex) : SSet.{u}).Nonempty := ⟨⟨c, Or.inl hcA⟩⟩
  rw [SSet.isConnected_iff]
  refine ⟨⟨fun x y => ?_⟩, hU⟩
  have key : ∀ z : SSet.π₀ ((A ⊔ B : K.Subcomplex) : SSet.{u}), z = SSet.π₀.mk (⟨c, Or.inl hcA⟩ : ((A ⊔ B : K.Subcomplex) : SSet.{u}) _⦋0⦌) := by
    intro z
    obtain ⟨⟨v, hv⟩, rfl⟩ := SSet.π₀.mk_surjective z
    rcases hv with hv | hv
    · have := congrArg (SSet.mapπ₀ (SSet.Subcomplex.homOfLE (le_sup_left : A ≤ A ⊔ B)))
        (Subsingleton.elim (SSet.π₀.mk (⟨v, hv⟩ : (A : SSet.{u}) _⦋0⦌)) (SSet.π₀.mk (⟨c, hcA⟩ : (A : SSet.{u}) _⦋0⦌)))
      exact this
    · have := congrArg (SSet.mapπ₀ (SSet.Subcomplex.homOfLE (le_sup_right : B ≤ A ⊔ B)))
        (Subsingleton.elim (SSet.π₀.mk (⟨v, hv⟩ : (B : SSet.{u}) _⦋0⦌)) (SSet.π₀.mk (⟨c, hcB⟩ : (B : SSet.{u}) _⦋0⦌)))
      exact this
  rw [key x, key y]

/-- **Two-piece union.** -/
theorem posLocal_sup (hS : ∀ s ∈ S, s ≠ 0) (A B : K.Subcomplex) [((A ⊓ B : K.Subcomplex) : SSet.{u}).IsConnected]
    [(A : SSet.{u}).IsConnected] (hi : PosLocal S (A ⊓ B)) (hA : PosLocal S A) (hB : PosLocal S B) :
    PosLocal S (A ⊔ B) :=
  have sq : SSet.Subcomplex.BicartSq (A ⊓ B) A B (A ⊔ B) := ⟨rfl, rfl⟩
  isLocal_homology_pushout_of_connected S sq.isPushout hS hi hA hB

theorem inf_biSup_eq {ι : Type*} (a : K.Subcomplex) (f : ι → K.Subcomplex) (P : Finset ι) :
    a ⊓ ⨆ i ∈ P, f i = ⨆ i ∈ P, (a ⊓ f i) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => inf_le_inf_left a (le_iSup₂ (f := fun i (_ : i ∈ P) => f i) i hi))
  intro n x hx
  obtain ⟨h1, h2⟩ := hx
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop] at h2 ⊢
  obtain ⟨i, hi, h⟩ := h2
  exact ⟨i, hi, h1, h⟩

theorem biInf_inf_const {α ι : Type*} [CompleteLattice α] (a : α) (f : ι → α) {T : Finset ι}
    (hT : T.Nonempty) : ⨅ i ∈ T, (a ⊓ f i) = a ⊓ ⨅ i ∈ T, f i := by
  obtain ⟨i₀, h₀⟩ := hT
  refine le_antisymm (le_inf ((iInf₂_le i₀ h₀).trans inf_le_left)
    (le_iInf₂ fun i hi => (iInf₂_le i hi).trans inf_le_right)) ?_
  exact le_iInf₂ fun i hi => le_inf inf_le_left (inf_le_right.trans (iInf₂_le i hi))

/-- **Finite unions.** If every nonempty finite intersection of the pieces is connected with
`S`-local positive-degree homology, so is the union. -/
theorem posLocal_biSup (hS : ∀ s ∈ S, s ≠ 0) {ι : Type*} [DecidableEq ι] (P : Finset ι) :
    ∀ A : ι → K.Subcomplex,
      (∀ T ⊆ P, T.Nonempty → ((⨅ i ∈ T, A i : K.Subcomplex) : SSet.{u}).IsConnected ∧
        PosLocal S (⨅ i ∈ T, A i)) →
      P.Nonempty → ((⨆ i ∈ P, A i : K.Subcomplex) : SSet.{u}).IsConnected ∧
        PosLocal S (⨆ i ∈ P, A i) := by
  induction P using Finset.induction_on with
  | empty => intro A _ h; exact absurd h (Finset.not_nonempty_empty)
  | insert t P ht ih =>
    intro A hT _
    have ht' := hT {t} (Finset.singleton_subset_iff.2 (Finset.mem_insert_self t P))
      (Finset.singleton_nonempty t)
    rw [Finset.iInf_singleton] at ht'
    rw [Finset.iSup_insert]
    rcases P.eq_empty_or_nonempty with hP | hP
    · subst hP
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, sup_bot_eq]
      exact ht'
    · have hU := ih A (fun T hTP hne => hT T (hTP.trans (Finset.subset_insert t P)) hne) hP
      have hi := ih (fun i => A t ⊓ A i) (fun T hTP hne => by
        have := hT (insert t T) (Finset.insert_subset_insert t hTP) (Finset.insert_nonempty t T)
        rw [Finset.iInf_insert, ← biInf_inf_const _ _ hne] at this
        exact this) hP
      rw [← inf_biSup_eq] at hi
      obtain ⟨hc, hl⟩ := hi
      obtain ⟨hcU, hlU⟩ := hU
      obtain ⟨hct, hlt⟩ := ht'
      refine ⟨isConnected_sup _ _ hc.nonempty, ?_⟩
      exact posLocal_sup S hS _ _ hl hlt hlU

end Union

end StableAdams.ArithmeticFractureSquare.SerreLocal
