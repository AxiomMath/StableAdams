module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Fibration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.Composition
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.SourceLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice

namespace StableAdams.PicardGammaSpace.CoCartesianCancellation

universe u

private lemma d1s1 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 1)
private lemma d2s1 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1)
private lemma d0s1 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)

theorem three_faces {E B : SSet.{u}} (p : E ⟶ B)
    (a b c : (Δ[2] : SSet.{u}) ⟶ E)
    (h12 : stdSimplex.δ 1 ≫ a = stdSimplex.δ 1 ≫ b)
    (h13 : stdSimplex.δ 2 ≫ a = stdSimplex.δ 1 ≫ c)
    (h23 : stdSimplex.δ 2 ≫ b = stdSimplex.δ 2 ≫ c)
    (τ : (Δ[3] : SSet.{u}) ⟶ B)
    (ha : a ≫ p = stdSimplex.δ 1 ≫ τ)
    (hb : b ≫ p = stdSimplex.δ 2 ≫ τ)
    (hc : c ≫ p = stdSimplex.δ 3 ≫ τ)
    (he : IsCoCartesian p (stdSimplex.δ 2 ≫ c)) :
    ∃ φ : (Δ[3] : SSet.{u}) ⟶ E,
      stdSimplex.δ 1 ≫ φ = a ∧ stdSimplex.δ 2 ≫ φ = b ∧
      stdSimplex.δ 3 ≫ φ = c ∧ φ ≫ p = τ := by
  let f : ∀ j : Fin 4, j ≠ 0 → ((Δ[2] : SSet.{u}) ⟶ E) :=
    fun j _ => if j = 1 then a else if j = 2 then b else c
  have hf : horn.IsCompatible f := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp only [f]
    · exact h12
    · exact h13
    · exact h23
  have hab : hf.desc ≫ p = (horn 3 0).ι ≫ τ := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hf.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j <;> simp at hj <;> simp only [f]
    · exact ha
    · exact hb
    · exact hc
  have hedge : hornEdge 3 (by decide) =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
    rw [← cancel_mono (horn 3 0).ι, Category.assoc, horn.ι_ι, hornEdge_ι]
    change SSet.stdSimplex.map (preI 1 1) =
      SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ SSet.stdSimplex.map (SimplexCategory.δ 3)
    rw [← Functor.map_comp]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨φ, hφ, hφp⟩ := (isCoCartesian_iff p _).1 he 3 (by decide) hf.desc τ hab
    (by rw [hedge, Category.assoc, hf.ι_desc]; rfl)
  have hh : ∀ j : Fin 4, ∀ hj : j ≠ 0, stdSimplex.δ j ≫ φ = f j hj := by
    intro j hj
    rw [← horn.ι_ι 0 j hj, Category.assoc, hφ, hf.ι_desc]
  exact ⟨φ, hh 1 (by decide), hh 2 (by decide), hh 3 (by decide), hφp⟩

private lemma tail_face (k : Fin 4) (hk : k ≠ 0) :
    stdSimplex.δ k ≫ stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ (1 : Fin 2) := by
  change SSet.stdSimplex.map (SimplexCategory.δ k) ≫
    SSet.stdSimplex.map (SimplexCategory.σ 2) ≫ SSet.stdSimplex.map (SimplexCategory.σ 1) =
    SSet.stdSimplex.map (SimplexCategory.σ 1)
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  fin_cases k <;> simp at hk
  all_goals ext i : 3; fin_cases i <;> rfl

private lemma d2d0 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)).symm
private lemma d0d0 : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide)).symm
private lemma d1d0 : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) =
    stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)).symm

theorem same_base_comparison {E B : SSet.{u}} (p : E ⟶ B)
    [InnerFibration p] [B.Quasicategory]
    (σ : (Δ[2] : SSet.{u}) ⟶ E) (β : (Δ[1] : SSet.{u}) ⟶ B)
    (hσp : σ ≫ p = stdSimplex.σ 1 ≫ β)
    (hf : IsCoCartesian p (stdSimplex.δ 2 ≫ σ))
    (hh : IsCoCartesian p (stdSimplex.δ 1 ≫ σ)) :
    IsCoCartesian p (stdSimplex.δ 0 ≫ σ) := by
  let f := stdSimplex.δ (2 : Fin 3) ≫ σ
  let h := stdSimplex.δ (1 : Fin 3) ≫ σ
  have hfp : f ≫ p = β := by
    rw [Category.assoc, hσp, ← Category.assoc, d2s1, Category.id_comp]
  have hhp : h ≫ p = β := by
    rw [Category.assoc, hσp, ← Category.assoc, d1s1, Category.id_comp]
  let fs : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ E) :=
    fun j _ => if j = 1 then f else h
  have hfs : horn.IsCompatible fs := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    change stdSimplex.δ (1 : Fin 2) ≫ f = stdSimplex.δ (1 : Fin 2) ≫ h
    dsimp [f, h]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
  have hab : hfs.desc ≫ p = (horn 2 0).ι ≫ stdSimplex.σ 1 ≫ β := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hfs.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j <;> simp at hj <;> simp only [fs]
    · change f ≫ p = stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ β
      rw [hfp, ← Category.assoc, d1s1, Category.id_comp]
    · change h ≫ p = stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ β
      rw [hhp, ← Category.assoc, d2s1, Category.id_comp]
  have hedge : hornEdge 2 (by decide) = horn.ι (0 : Fin 3) 2 (by decide) := by
    rw [← cancel_mono (horn 2 0).ι, horn.ι_ι, hornEdge_ι]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨r, hr, hrp⟩ := (isCoCartesian_iff p h).1 hh 2 (by decide)
    hfs.desc (stdSimplex.σ 1 ≫ β) hab (by rw [hedge, hfs.ι_desc]; rfl)
  have hr1 : stdSimplex.δ 1 ≫ r = f := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hr, hfs.ι_desc]; rfl
  have hr2 : stdSimplex.δ 2 ≫ r = h := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hr, hfs.ι_desc]; rfl
  let τ := stdSimplex.σ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) ≫ β
  have ht : ∀ j : Fin 4, ∀ hj : j ≠ 0, stdSimplex.δ j ≫ τ = stdSimplex.σ 1 ≫ β := by
    intro j hj
    dsimp [τ]
    simpa only [Category.assoc] using congrArg (fun m => m ≫ β) (tail_face j hj)
  obtain ⟨φ, hφ1, hφ2, hφ3, -⟩ := three_faces p r (stdSimplex.σ 1 ≫ f) σ
    (by rw [hr1, ← Category.assoc, d1s1, Category.id_comp])
    hr2
    (by rw [← Category.assoc, d2s1, Category.id_comp])
    τ (by rw [hrp, ht 1 (by decide)])
    (by rw [Category.assoc, hfp, ht 2 (by decide)])
    (by rw [hσp, ht 3 (by decide)]) hf
  obtain ⟨ψ, hψ1, hψ2, hψ3, -⟩ := three_faces p σ (stdSimplex.σ 1 ≫ h) r
    (by rw [← Category.assoc, d1s1, Category.id_comp])
    hr1.symm
    (by rw [← Category.assoc, d2s1, Category.id_comp, hr2])
    τ (by rw [hσp, ht 1 (by decide)])
    (by rw [Category.assoc, hhp, ht 2 (by decide)])
    (by rw [hrp, ht 3 (by decide)]) (by rw [hr2]; exact hh)
  have hsrc : stdSimplex.δ (0 : Fin 2) ≫ f =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    dsimp [f]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    exact stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
  have htgt : stdSimplex.δ (0 : Fin 2) ≫ h =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ := by
    dsimp [h]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  apply CompFilt.isCoCartesian_of_inverse' p (stdSimplex.δ 0 ≫ σ)
    (stdSimplex.δ 0 ≫ r) (stdSimplex.δ 0 ≫ φ) (stdSimplex.δ 0 ≫ ψ)
  · rw [← Category.assoc, d2d0, Category.assoc, hφ3]
  · rw [← Category.assoc, d0d0, Category.assoc, hφ1]
  · rw [← Category.assoc, d1d0, Category.assoc, hφ2, ← Category.assoc, d0s1,
      Category.assoc, hsrc]
  · rw [← Category.assoc, d2d0, Category.assoc, hψ3]
  · rw [← Category.assoc, d0d0, Category.assoc, hψ1]
  · rw [← Category.assoc, d1d0, Category.assoc, hψ2, ← Category.assoc, d0s1,
      Category.assoc, htgt]


private lemma d1d1 : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
private lemma d0d2 : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
private lemma d1s2 : stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) =
    stdSimplex.σ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma d2s2 : stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 2)
private lemma d3s2 : stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 2)

theorem cancel_of_coCartesianFibration {E B : SSet.{u}} (p : E ⟶ B)
    [B.Quasicategory] (hp : CoCart.IsCoCartesianFibration p)
    (σ : (Δ[2] : SSet.{u}) ⟶ E)
    (hf : IsCoCartesian p (stdSimplex.δ 2 ≫ σ))
    (hh : IsCoCartesian p (stdSimplex.δ 1 ≫ σ)) :
    IsCoCartesian p (stdSimplex.δ 0 ≫ σ) := by
  let := hp.1
  let f := stdSimplex.δ (2 : Fin 3) ≫ σ
  let h := stdSimplex.δ (1 : Fin 3) ≫ σ
  obtain ⟨g', hgsrc, hgp, hgc⟩ := hp.2 (stdSimplex.δ 0 ≫ σ ≫ p)
    (stdSimplex.δ 0 ≫ f) (by
      dsimp [f]
      rw [← Category.assoc, ← Category.assoc, d0d2, Category.assoc, Category.assoc])
  let fs : ∀ j : Fin 3, j ≠ 1 → ((Δ[1] : SSet.{u}) ⟶ E) :=
    fun j _ => if j = 0 then g' else f
  have hfs : horn.IsCompatible fs := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    exact hgsrc
  have hbase : hfs.desc ≫ p = (horn 2 1).ι ≫ σ ≫ p := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hfs.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j <;> simp at hj
    · change g' ≫ p = stdSimplex.δ 0 ≫ σ ≫ p
      exact hgp
    · rfl
  have := (mem_innerFibrations p) _ ⟨(1 : Fin 3), by decide, by decide⟩
  have sq : CommSq hfs.desc (horn 2 1).ι p (σ ≫ p) := ⟨hbase⟩
  let σ' := sq.lift
  have hs0 : stdSimplex.δ 0 ≫ σ' = g' := by
    rw [← horn.ι_ι (1 : Fin 3) 0 (by decide), Category.assoc, sq.fac_left, hfs.ι_desc]; rfl
  have hs2 : stdSimplex.δ 2 ≫ σ' = f := by
    rw [← horn.ι_ι (1 : Fin 3) 2 (by decide), Category.assoc, sq.fac_left, hfs.ι_desc]; rfl
  have hsp : σ' ≫ p = σ ≫ p := sq.fac_right
  let h' := stdSimplex.δ (1 : Fin 3) ≫ σ'
  have hhc : IsCoCartesian p h' := CompFilt.isCoCartesian_comp p σ'
    (by rw [hs2]; exact hf) (by rw [hs0]; exact hgc)
  have hhp : h' ≫ p = h ≫ p := by
    rw [Category.assoc, hsp]
    rfl
  have hsource : stdSimplex.δ (1 : Fin 2) ≫ h =
      stdSimplex.δ (1 : Fin 2) ≫ h' := by
    calc
      _ = stdSimplex.δ 1 ≫ f := by
        dsimp [h, f]
        rw [← Category.assoc, d1d1, Category.assoc]
      _ = _ := by
        symm
        change stdSimplex.δ 1 ≫ stdSimplex.δ 1 ≫ σ' = stdSimplex.δ 1 ≫ f
        rw [← Category.assoc, d1d1, Category.assoc, hs2]
  let cs : ∀ j : Fin 3, j ≠ 0 → ((Δ[1] : SSet.{u}) ⟶ E) :=
    fun j _ => if j = 1 then h else h'
  have hcs : horn.IsCompatible cs := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    exact hsource
  have hcb : hcs.desc ≫ p = (horn 2 0).ι ≫ stdSimplex.σ 1 ≫ h ≫ p := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hcs.ι_desc, ← Category.assoc, horn.ι_ι]
    fin_cases j <;> simp at hj
    · change h ≫ p = stdSimplex.δ 1 ≫ stdSimplex.σ 1 ≫ h ≫ p
      rw [← Category.assoc, d1s1, Category.id_comp]
    · change h' ≫ p = stdSimplex.δ 2 ≫ stdSimplex.σ 1 ≫ h ≫ p
      rw [hhp, ← Category.assoc, d2s1, Category.id_comp]
  have hedge : hornEdge 2 (by decide) = horn.ι (0 : Fin 3) 2 (by decide) := by
    rw [← cancel_mono (horn 2 0).ι, horn.ι_ι, hornEdge_ι]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨α, hα, hαp⟩ := (isCoCartesian_iff p h').1 hhc 2 (by decide)
    hcs.desc (stdSimplex.σ 1 ≫ h ≫ p) hcb (by rw [hedge, hcs.ι_desc]; rfl)
  have ha1 : stdSimplex.δ 1 ≫ α = h := by
    rw [← horn.ι_ι (0 : Fin 3) 1 (by decide), Category.assoc, hα, hcs.ι_desc]; rfl
  have ha2 : stdSimplex.δ 2 ≫ α = h' := by
    rw [← horn.ι_ι (0 : Fin 3) 2 (by decide), Category.assoc, hα, hcs.ι_desc]; rfl
  have hαc : IsCoCartesian p (stdSimplex.δ 0 ≫ α) :=
    same_base_comparison p α (h ≫ p) hαp (by rw [ha2]; exact hhc) (by rw [ha1]; exact hh)
  obtain ⟨φ, hφ1, hφ2, hφ3, -⟩ := three_faces p α σ σ'
    ha1 ha2 hs2.symm (stdSimplex.σ 2 ≫ σ ≫ p)
    (by
      rw [hαp]
      simpa only [Category.assoc, h] using
        (congrArg (fun m => m ≫ σ ≫ p) d1s2).symm)
    (by rw [← Category.assoc, d2s2, Category.id_comp])
    (by rw [hsp, ← Category.assoc, d3s2, Category.id_comp])
    (by rw [hs2]; exact hf)
  have H := CompFilt.isCoCartesian_comp p (stdSimplex.δ 0 ≫ φ)
    (by rw [← Category.assoc, d2d0, Category.assoc, hφ3, hs0]; exact hgc)
    (by rw [← Category.assoc, d0d0, Category.assoc, hφ1]; exact hαc)
  rwa [← Category.assoc, d1d0, Category.assoc, hφ2] at H


end StableAdams.PicardGammaSpace.CoCartesianCancellation
