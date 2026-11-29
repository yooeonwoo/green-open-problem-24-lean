/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Green24HL.Defs
public import Mathlib

@[expose] public section

/-!
# Green's Open Problem 24: Hardy–Littlewood Upper Bound

Proves `Green24.variants.upper_HL : Green24.variants.gamma ≤ 3 / 4` via the discrete
Hardy–Littlewood inequality using disjoint monotone L-hook chains in `Fin n × Fin n`.
-/

open Filter Topology

namespace Green24HLUpper

private lemma sum_hook_inj {n : ℕ} (x y : Fin n ↪o ℤ) {p q : Fin n × Fin n}
    (hsum : x p.1 + y p.2 = x q.1 + y q.2)
    (hhook : min p.2.val (n - 1 - p.1.val) = min q.2.val (n - 1 - q.1.val)) :
    p = q := by
  have hp1 : p.1.val < n := p.1.isLt
  have hq1 : q.1.val < n := q.1.isLt
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · have hk : p.2 ≤ q.2 := by
      have : p.1.val < q.1.val := hlt
      exact show p.2.val ≤ q.2.val by omega
    have h1 : x p.1 < x q.1 := x.strictMono hlt
    have h2 : y p.2 ≤ y q.2 := y.monotone hk
    omega
  · have hy : y p.2 = y q.2 := by rw [heq] at hsum; omega
    exact Prod.ext heq (y.injective hy)
  · have hk : q.2 ≤ p.2 := by
      have : q.1.val < p.1.val := hgt
      exact show q.2.val ≤ p.2.val by omega
    have h1 : x q.1 < x p.1 := x.strictMono hgt
    have h2 : y q.2 ≤ y p.2 := y.monotone hk
    omega

private lemma sum_mem_card_le {n : ℕ} (X Y Z : Finset ℤ)
    (hX : X.card = n) (hY : Y.card = n) (hZ : Z.card = n) (t : ℕ) (ht : t ≤ n) :
    ((X ×ˢ Y).filter (fun p => p.1 + p.2 ∈ Z)).card ≤ n * t + (n - t) * (n - t) := by
  let x : Fin n ↪o ℤ := X.orderEmbOfFin hX
  let y : Fin n ↪o ℤ := Y.orderEmbOfFin hY
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => x p.1 + y p.2 ∈ Z)
  have hXS : ((X ×ˢ Y).filter (fun p => p.1 + p.2 ∈ Z)).card ≤ S.card := by
    apply Finset.card_le_card_of_surjOn (fun p : Fin n × Fin n => (x p.1, y p.2))
    intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨hq1, hq2⟩, hqz⟩ := hq
    have hx : q.1 ∈ Set.range x := by
      rw [Finset.range_orderEmbOfFin X hX]
      exact hq1
    have hy : q.2 ∈ Set.range y := by
      rw [Finset.range_orderEmbOfFin Y hY]
      exact hq2
    obtain ⟨i, hi⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨(i, k), ?_, Prod.ext hi hk⟩
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hi, hk, hqz]
  let h : Fin n × Fin n → ℕ := fun p => min p.2.val (n - 1 - p.1.val)
  have hsplit : S.card = (S.filter (fun p => h p < t)).card +
      (S.filter (fun p => ¬ h p < t)).card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => h p < t)).symm
  have h1 : (S.filter (fun p => h p < t)).card ≤ n * t := by
    calc (S.filter (fun p => h p < t)).card
        ≤ (Z ×ˢ Finset.range t).card := by
          apply Finset.card_le_card_of_injOn (fun p => (x p.1 + y p.2, h p))
          · intro p hp
            simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            exact ⟨hp.1, hp.2⟩
          · intro p _ q _ hpq
            simp only [Prod.mk.injEq] at hpq
            exact sum_hook_inj x y hpq.1 hpq.2
      _ = n * t := by rw [Finset.card_product, hZ, Finset.card_range]
  have h2 : (S.filter (fun p => ¬ h p < t)).card ≤ (n - t) * (n - t) := by
    calc (S.filter (fun p => ¬ h p < t)).card
        ≤ (Finset.range (n - t) ×ˢ Finset.range (n - t)).card := by
          apply Finset.card_le_card_of_injOn (fun p : Fin n × Fin n => (p.1.val, p.2.val - t))
          · intro p hp
            simp only [Finset.mem_coe, Finset.mem_filter, h] at hp
            have hp1 := p.1.isLt
            have hp2 := p.2.isLt
            simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
            omega
          · intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter, h] at hp hq
            simp only [Prod.mk.injEq] at hpq
            exact Prod.ext (Fin.ext hpq.1) (Fin.ext (by omega))
      _ = (n - t) * (n - t) := by rw [Finset.card_product, Finset.card_range]
  omega

private lemma max013AffineTranslates_bound (n : ℕ) :
    4 * Green24.max013AffineTranslates n ≤ 3 * n ^ 2 + 1 := by
  have hle : Green24.max013AffineTranslates n ≤ n * (n / 2) + (n - n / 2) * (n - n / 2) := by
    apply csSup_le
    · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
        rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
    · rintro k ⟨A, hA, rfl⟩
      let X : Finset ℤ := A.image (fun a => -2 * a)
      let Y : Finset ℤ := A.image (fun b => 3 * b)
      have hX : X.card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), hA]
      have hY : Y.card = n := by
        rw [Finset.card_image_of_injective _ (fun a b h => by omega), hA]
      have hmap : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A)).card ≤
          ((X ×ˢ Y).filter (fun q => q.1 + q.2 ∈ A)).card := by
        apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (-2 * p.1, 3 * p.2))
        · intro p hp
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
          refine ⟨⟨Finset.mem_image_of_mem _ hp.1.1, Finset.mem_image_of_mem _ hp.1.2⟩, ?_⟩
          have : -2 * p.1 + 3 * p.2 = p.1 + 3 * (p.2 - p.1) := by ring
          rw [this]
          exact hp.2.2
        · intro p _ q _ hpq
          simp only [Prod.mk.injEq] at hpq
          exact Prod.ext (by omega) (by omega)
      exact hmap.trans (sum_mem_card_le X Y A hX hY hA (n / 2) (Nat.div_le_self n 2))
  have halg : 4 * (n * (n / 2) + (n - n / 2) * (n - n / 2)) ≤ 3 * n ^ 2 + 1 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have h1 : (2 * k) / 2 = k := by omega
      have h2 : 2 * k - k = k := by omega
      rw [h1, h2]
      nlinarith
    · have h1 : (2 * k + 1) / 2 = k := by omega
      have h2 : 2 * k + 1 - k = k + 1 := by omega
      rw [h1, h2]
      nlinarith
  omega

end Green24HLUpper

theorem Green24HLProof.upper_HL_proof : Green24.variants.gamma ≤ 3/4 := by
  change Filter.limsup
    (fun n : ℕ => (Green24.max013AffineTranslates n : ℝ) / (n : ℝ) ^ 2) atTop ≤ 3 / 4
  let g : ℕ → ℝ := fun n => (3 : ℝ) / 4 + 1 / (4 * (n : ℝ) ^ 2)
  have hlim : Tendsto g atTop (𝓝 ((3 : ℝ) / 4)) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (4 * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => (4 : ℝ) * (n : ℝ) ^ 2) atTop atTop := by
        have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
        exact Filter.Tendsto.const_mul_atTop (by norm_num)
          (hnat.atTop_mul_atTop₀ hnat |>.congr fun n => (sq (n : ℝ)).symm)
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hsq
    simpa [g] using tendsto_const_nhds.add h0
  calc Filter.limsup (fun n : ℕ => (Green24.max013AffineTranslates n : ℝ) / (n : ℝ) ^ 2) atTop
      ≤ Filter.limsup g atTop := by
        apply Filter.limsup_le_limsup
        · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnat : (4 : ℝ) * (Green24.max013AffineTranslates n : ℝ) ≤ 3 * (n : ℝ) ^ 2 + 1 := by
            exact_mod_cast Green24HLUpper.max013AffineTranslates_bound n
          have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
          have hdiv : (Green24.max013AffineTranslates n : ℝ) / (n : ℝ) ^ 2 ≤
              (3 * (n : ℝ) ^ 2 + 1) / (4 * (n : ℝ) ^ 2) := by
            rw [div_le_div_iff₀ hn_pos (by positivity)]
            nlinarith
          have heq : (3 * (n : ℝ) ^ 2 + 1) / (4 * (n : ℝ) ^ 2) = g n := by
            dsimp [g]
            field_simp
          exact heq ▸ hdiv
        · exact Filter.isCoboundedUnder_le_of_le atTop (fun n => by positivity)
        · exact hlim.isBoundedUnder_le
    _ = 3 / 4 := hlim.limsup_eq


private lemma Green24HLLower.upper_trivial_helper (n : ℕ) :
    Green24.max013AffineTranslates n ≤ n ^ 2 := by
  apply csSup_le
  · exact ⟨_, ⟨(Finset.range n).image Int.ofNat, by
      rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range], rfl⟩⟩
  · rintro k ⟨A, hA, rfl⟩
    apply le_trans (Finset.card_filter_le _ _)
    rw [Finset.card_product, hA, pow_two]


/-!
# Green's Open Problem 24: Hardy–Littlewood Lower Bound

Proves `Green24.variants.lower_HL : Green24.variants.gamma ≥ 1 / 12` by constructing an explicit
sheared grid inside `{0, 1, ..., n - 1}` of size `(n / 3)^2 - (n / 3) = (1/9 - o(1)) n^2`.
-/

open Filter

namespace Green24HLLower

private lemma max013AffineTranslates_ge_quad (n : ℕ) :
    (n / 3) * (n / 3) - (n / 3) ≤ Green24.max013AffineTranslates n := by
  let m := n / 3
  let A : Finset ℤ := (Finset.range n).image Int.ofNat
  have hAcard : A.card = n := by
    rw [Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
  let S : Finset (ℤ × ℤ) :=
    (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.1 + 3 * (p.2 - p.1) ∈ A)
  have hS_le : S.card ≤ Green24.max013AffineTranslates n := by
    apply le_csSup
    · refine ⟨n ^ 2, ?_⟩
      rintro k ⟨B, hB, rfl⟩
      calc ((B ×ˢ B).filter _).card ≤ (B ×ˢ B).card := Finset.card_filter_le _ _
        _ = n ^ 2 := by rw [Finset.card_product, hB, pow_two]
    · exact ⟨A, hAcard, rfl⟩
  let f : ℕ × ℕ → ℤ × ℤ := fun p => (3 * (p.1 : ℤ), 2 * (p.1 : ℤ) + (p.2 : ℤ))
  have hcard : (Finset.range m).offDiag.card ≤ S.card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_offDiag, Finset.mem_range] at hp
      obtain ⟨hu, hv, hne⟩ := hp
      have hm : 3 * m ≤ n := Nat.mul_div_le n 3
      have hmem : ∀ k : ℕ, k < n → (k : ℤ) ∈ A := fun k hk =>
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, f]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simpa [Nat.cast_mul] using hmem (3 * p.1) (by omega)
      · simpa [Nat.cast_add, Nat.cast_mul] using hmem (2 * p.1 + p.2) (by omega)
      · intro heq
        apply hne
        omega
      · have heq : 3 * (p.1 : ℤ) + 3 * (2 * (p.1 : ℤ) + (p.2 : ℤ) - 3 * (p.1 : ℤ)) =
            ((3 * p.2 : ℕ) : ℤ) := by push_cast; ring
        rw [heq]
        exact hmem (3 * p.2) (by omega)
    · intro p _ q _ hpq
      simp only [f, Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
  have hoff : (Finset.range m).offDiag.card = m * m - m := by
    rw [Finset.offDiag_card, Finset.card_range]
  exact hoff ▸ hcard.trans hS_le

end Green24HLLower

theorem Green24HLProof.lower_HL_proof : Green24.variants.gamma ≥ 1/12 := by
  change (1 : ℝ) / 12 ≤ Filter.limsup
    (fun n : ℕ => (Green24.max013AffineTranslates n : ℝ) / (n : ℝ) ^ 2) atTop
  apply Filter.le_limsup_of_frequently_le
  · refine Filter.Eventually.frequently ?_
    filter_upwards [Filter.eventually_ge_atTop 27] with n hn
    have h1 := Green24HLLower.max013AffineTranslates_ge_quad n
    have hnat : n ^ 2 ≤ 12 * ((n / 3) * (n / 3) - (n / 3)) := by
      have hm1 : 9 ≤ n / 3 := by omega
      have hm2 : n ≤ 3 * (n / 3) + 2 := by omega
      zify [Nat.le_mul_self (n / 3)] at *
      nlinarith
    have hreal : (n : ℝ) ^ 2 ≤ 12 * (Green24.max013AffineTranslates n : ℝ) := by
      have h2 : n ^ 2 ≤ 12 * Green24.max013AffineTranslates n :=
        hnat.trans (Nat.mul_le_mul_left 12 h1)
      exact_mod_cast h2
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ (by norm_num) hn_pos]
    linarith
  · refine Filter.isBoundedUnder_of ⟨1, fun n => ?_⟩
    by_cases hn : n = 0
    · simp [hn]
    · have htriv : (Green24.max013AffineTranslates n : ℝ) ≤ (n : ℝ) ^ 2 := by
        exact_mod_cast Green24HLLower.upper_trivial_helper n
      have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
      exact (div_le_one hn_pos).mpr htriv
