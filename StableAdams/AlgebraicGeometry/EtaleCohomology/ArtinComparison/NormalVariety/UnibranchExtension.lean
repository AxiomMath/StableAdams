module

public import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Extending lifts across unibranch points

Local triviality of a finite projection of a normal variety along its branch locus: a trivialization of the
covering part extends continuously across the branch points, because normal points are unibranch,
`StableAdams.EtaleHomotopyType.Artin.NormalUnibranch`.

Let `p' : X' → Y'` be a closed map with finite fibres to a regular Hausdorff `X'`, `f : X → Y'` continuous, `O ⊆ X`
open and dense, and `ψ₀ : X → X'` continuous on `O` with `p' ∘ ψ₀ = f` on `O`. Suppose every point outside `O` is
unibranch: it has a basis of neighbourhoods `V` with `V ∩ O` preconnected.

* `pick_branch`: for a disjoint open separation of the fibre `p'⁻¹(f x)`, a neighbourhood of `x` is sent into one
  member;
* **`exists_branch_limit`**: for `x ∉ O`, `ψ₀` has a limit along `O` at `x`, a point of the fibre `p'⁻¹(f x)`;
* **`exists_continuous_extension`**: `ψ₀|_O` extends to a continuous `ψ : X → X'` with `p' ∘ ψ = f`;
* **`exists_homeomorph_extension`**: a homeomorphism between dense open parts, compatible with closed finite maps,
  extends to a homeomorphism when both sides are unibranch off the dense parts.
-/

noncomputable section

open Set Filter Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {X X' Y' : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y']
  {p' : X' → Y'} {f : X → Y'} {O : Set X} {ψ₀ : X → X'}

/-- **The branch through a unibranch point picks one sheet of a separated fibre.** -/
lemma pick_branch (hp : IsClosedMap p') (hf : Continuous f) (hOd : Dense O) (hψ : ContinuousOn ψ₀ O)
    (hcomm : ∀ y ∈ O, p' (ψ₀ y) = f y)
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O)) {x : X} (hx : x ∉ O)
    (U : X' → Set X') (hU : ∀ a, a ∈ U a ∧ IsOpen (U a)) (hdisj : (p' ⁻¹' {f x}).PairwiseDisjoint U) :
    ∃ V ∈ 𝓝 x, ∃ a ∈ p' ⁻¹' {f x}, ψ₀ '' (V ∩ O) ⊆ U a := by
  classical
  set F := p' ⁻¹' {f x}
  set W := ⋃ a ∈ F, U a
  have hW : IsOpen W := isOpen_biUnion fun a _ => (hU a).2
  set N := (p' '' Wᶜ)ᶜ
  have hN : IsOpen N := (hp _ hW.isClosed_compl).isOpen_compl
  have hxN : f x ∈ N := by
    rintro ⟨y, hyW, hy⟩
    exact hyW (mem_biUnion (show y ∈ F from hy) (hU y).1)
  obtain ⟨V, hV, hVU, hVc⟩ := hub x hx _ (hf.continuousAt.preimage_mem_nhds (hN.mem_nhds hxN))
  have hne : (V ∩ O).Nonempty := mem_closure_iff_nhds.1 (hOd.closure_eq ▸ mem_univ x) V hV
  have himW : ψ₀ '' (V ∩ O) ⊆ W := by
    rintro _ ⟨y, ⟨hyV, hyO⟩, rfl⟩
    by_contra hyW
    exact hVU hyV ⟨ψ₀ y, hyW, hcomm y hyO⟩
  obtain ⟨y₀, hy₀⟩ := hne
  have hy₀W := himW ⟨y₀, hy₀, rfl⟩
  obtain ⟨a, haF, hya⟩ := mem_iUnion₂.1 hy₀W
  refine ⟨V, hV, a, haF, ?_⟩
  have hpc : IsPreconnected (ψ₀ '' (V ∩ O)) := hVc.image _ (hψ.mono inter_subset_right)
  refine hpc.subset_left_of_subset_union (hU a).2 (isOpen_biUnion fun b _ => (hU b).2 : IsOpen (⋃ b ∈ F \ {a}, U b))
    ?_ ?_ ⟨ψ₀ y₀, ⟨y₀, hy₀, rfl⟩, hya⟩
  · rw [Set.disjoint_iUnion₂_right]
    intro b hb
    exact hdisj haF hb.1 (Ne.symm hb.2)
  · intro z hz
    obtain ⟨b, hbF, hzb⟩ := mem_iUnion₂.1 (himW hz)
    by_cases hba : b = a
    · exact Or.inl (hba ▸ hzb)
    · exact Or.inr (mem_iUnion₂.2 ⟨b, ⟨hbF, hba⟩, hzb⟩)

/-- **Limits along the dense open part at unibranch points.** -/
theorem exists_branch_limit [T2Space X'] (hp : IsClosedMap p') (hfin : ∀ y, (p' ⁻¹' {y}).Finite)
    (hf : Continuous f) (hOd : Dense O) (hψ : ContinuousOn ψ₀ O) (hcomm : ∀ y ∈ O, p' (ψ₀ y) = f y)
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O)) {x : X} (hx : x ∉ O) :
    ∃ s ∈ p' ⁻¹' {f x}, Tendsto ψ₀ (𝓝[O] x) (𝓝 s) := by
  classical
  obtain ⟨U, hU, hdisj⟩ := (hfin (f x)).t2_separation
  obtain ⟨V, hV, s, hsF, hsub⟩ := pick_branch hp hf hOd hψ hcomm hub hx U hU hdisj
  refine ⟨s, hsF, fun Q hQ => ?_⟩
  let U' : X' → Set X' := fun a => if a = s then U a ∩ interior Q else U a
  have hU' : ∀ a, a ∈ U' a ∧ IsOpen (U' a) := fun a => by
    by_cases ha : a = s
    · simp only [U', ha, ↓reduceIte]
      exact ⟨⟨(hU s).1, mem_interior_iff_mem_nhds.2 hQ⟩, (hU s).2.inter isOpen_interior⟩
    · simp only [U', ha, ↓reduceIte]; exact hU a
  have hsubU : ∀ a, U' a ⊆ U a := fun a => by
    by_cases ha : a = s
    · simp only [U', ha, ↓reduceIte]; exact inter_subset_left
    · simp only [U', ha, ↓reduceIte]; exact le_rfl
  have hdisj' : (p' ⁻¹' {f x}).PairwiseDisjoint U' := fun a ha b hb hab =>
    (hdisj ha hb hab).mono (hsubU a) (hsubU b)
  obtain ⟨V', hV', a, haF, hsub'⟩ := pick_branch hp hf hOd hψ hcomm hub hx U' hU' hdisj'
  have has : a = s := by
    by_contra hne
    obtain ⟨y, hyV, hyO⟩ : (V ∩ V' ∩ O).Nonempty :=
      mem_closure_iff_nhds.1 (hOd.closure_eq ▸ mem_univ x) _ (inter_mem hV hV')
    have h1 : ψ₀ y ∈ U s := hsub ⟨y, ⟨hyV.1, hyO⟩, rfl⟩
    have h2 : ψ₀ y ∈ U a := hsubU a (hsub' ⟨y, ⟨hyV.2, hyO⟩, rfl⟩)
    exact Set.disjoint_left.1 (hdisj hsF haF (Ne.symm hne)) h1 h2
  subst has
  have hmem : ∀ y ∈ V' ∩ O, ψ₀ y ∈ Q := fun y hy => by
    have := hsub' ⟨y, hy, rfl⟩
    simp only [U', ↓reduceIte] at this
    exact interior_subset this.2
  exact Filter.mem_map.2 (mem_of_superset (inter_mem_nhdsWithin O hV') fun y hy => hmem y ⟨hy.2, hy.1⟩)

/-- **Continuous extension across unibranch points.** -/
theorem exists_continuous_extension [T2Space X'] [RegularSpace X'] (hp : IsClosedMap p')
    (hfin : ∀ y, (p' ⁻¹' {y}).Finite) (hf : Continuous f) (hOd : Dense O)
    (hψ : ContinuousOn ψ₀ O) (hcomm : ∀ y ∈ O, p' (ψ₀ y) = f y)
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O)) :
    ∃ ψ : X → X', Continuous ψ ∧ (∀ y ∈ O, ψ y = ψ₀ y) ∧ ∀ x, p' (ψ x) = f x := by
  classical
  have hlim := fun x (hx : x ∉ O) => exists_branch_limit hp hfin hf hOd hψ hcomm hub hx
  let ψ : X → X' := fun x => if hx : x ∈ O then ψ₀ x else (hlim x hx).choose
  have hψO : ∀ y ∈ O, ψ y = ψ₀ y := fun y hy => by simp only [ψ, hy, ↓reduceDIte]
  have hψN : ∀ x (hx : x ∉ O), ψ x = (hlim x hx).choose := fun x hx => by simp only [ψ, hx, ↓reduceDIte]
  have hneBot : ∀ x, (𝓝[O] x).NeBot := fun x =>
    mem_closure_iff_nhdsWithin_neBot.1 (hOd.closure_eq ▸ mem_univ x)
  -- the extension is the limit along `O` everywhere
  have htend : ∀ x, Tendsto ψ₀ (𝓝[O] x) (𝓝 (ψ x)) := fun x => by
    by_cases hx : x ∈ O
    · rw [hψO x hx]; exact hψ x hx
    · rw [hψN x hx]; exact (hlim x hx).choose_spec.2
  refine ⟨ψ, continuous_iff_continuousAt.2 fun x => ?_, hψO, fun x => ?_⟩
  · intro Q hQ
    obtain ⟨Q', ⟨hQ', hQ'c⟩, hQ'Q⟩ := (closed_nhds_basis (ψ x)).mem_iff.1 hQ
    have h1 : ψ₀ ⁻¹' Q' ∈ 𝓝[O] x := htend x hQ'
    obtain ⟨V, hVo, hxV, hVsub⟩ := mem_nhdsWithin.1 h1
    refine Filter.mem_map.2 (mem_of_superset (hVo.mem_nhds hxV) fun z hz => hQ'Q ?_)
    have h2 : ∀ᶠ y in 𝓝[O] z, ψ₀ y ∈ Q' :=
      mem_of_superset (inter_mem_nhdsWithin O (hVo.mem_nhds hz)) fun y hy => hVsub ⟨hy.2, hy.1⟩
    have := hneBot z
    exact hQ'c.mem_of_tendsto (htend z) h2
  · by_cases hx : x ∈ O
    · rw [hψO x hx]; exact hcomm x hx
    · rw [hψN x hx]; exact (hlim x hx).choose_spec.1

/-- **Homeomorphisms of dense open parts extend across unibranch points.** -/
theorem exists_homeomorph_extension {Y : Type} [TopologicalSpace Y] [T2Space X] [RegularSpace X] [T2Space X']
    [RegularSpace X'] {p : X → Y} {g : X' → Y} {O' : Set X'} {φ₀ : X' → X}
    (hp : IsClosedMap p) (hfinp : ∀ y, (p ⁻¹' {y}).Finite) (hp' : IsClosedMap p')
    (hfin : ∀ y, (p' ⁻¹' {y}).Finite) (hf : Continuous f) (hg : Continuous g) (hOd : Dense O) (hO'd : Dense O')
    (hψ : ContinuousOn ψ₀ O) (hφ : ContinuousOn φ₀ O') (hcomm : ∀ y ∈ O, p' (ψ₀ y) = f y)
    (hcomm' : ∀ y ∈ O', p (φ₀ y) = g y) (hψO : ∀ y ∈ O, ψ₀ y ∈ O') (hφO : ∀ y ∈ O', φ₀ y ∈ O)
    (hφψ : ∀ y ∈ O, φ₀ (ψ₀ y) = y) (hψφ : ∀ y ∈ O', ψ₀ (φ₀ y) = y)
    (hub : ∀ x ∉ O, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O))
    (hub' : ∀ x ∉ O', ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V ∩ O')) :
    ∃ e : X ≃ₜ X', (∀ y ∈ O, e y = ψ₀ y) ∧ (∀ x, p' (e x) = f x) ∧ ∀ x', p (e.symm x') = g x' := by
  obtain ⟨ψ, hψc, hψe, hψp⟩ := exists_continuous_extension hp' hfin hf hOd hψ hcomm hub
  obtain ⟨φ, hφc, hφe, hφp⟩ := exists_continuous_extension hp hfinp hg hO'd hφ hcomm' hub'
  have h1 : φ ∘ ψ = id := Continuous.ext_on hOd (hφc.comp hψc) continuous_id fun y hy => by
    simp only [Function.comp_apply, hψe y hy, hφe _ (hψO y hy), hφψ y hy, id]
  have h2 : ψ ∘ φ = id := Continuous.ext_on hO'd (hψc.comp hφc) continuous_id fun y hy => by
    simp only [Function.comp_apply, hφe y hy, hψe _ (hφO y hy), hψφ y hy, id]
  exact ⟨⟨⟨ψ, φ, fun x => congrFun h1 x, fun x => congrFun h2 x⟩, hψc, hφc⟩, hψe, hψp, hφp⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
