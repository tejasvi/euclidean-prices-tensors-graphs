import SharpSupport
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 50000
noncomputable def arms0 (i : Fin 3) : ℝ := if i = 0 then (143 / 288 : ℝ) else if i = 1 then (143 / 288 : ℝ) else (13 / 288 : ℝ)
theorem shape0 : Bounds (tripod arms0) 1 := by
  apply tripod_bounds arms0
  · intro i; fin_cases i <;> norm_num [arms0]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms0,tripod]
  · intro A B C T hs
    change 4*((143 / 288 : ℝ)*A*(T-A)+(143 / 288 : ℝ)*B*(T-B)+(13 / 288 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(143 / 288 : ℝ)*(A-(6 / 13 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(143 / 288 : ℝ)*(B-(6 / 13 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(13 / 288 : ℝ)*(C-(1 / 13 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((143 / 288 : ℝ)*A*(T-A)+(143 / 288 : ℝ)*B*(T-B)+(13 / 288 : ℝ)*C*(T-C)) = 4*(143 / 288 : ℝ)*(A-(6 / 13 : ℝ)*T)^2 + 4*(143 / 288 : ℝ)*(B-(6 / 13 : ℝ)*T)^2 + 4*(13 / 288 : ℝ)*(C-(1 / 13 : ℝ)*T)^2 := by
      linear_combination ((-11 / 72 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms1 (i : Fin 3) : ℝ := if i = 0 then (91 / 200 : ℝ) else if i = 1 then (91 / 200 : ℝ) else (39 / 200 : ℝ)
theorem shape1 : Bounds (tripod arms1) 1 := by
  apply tripod_bounds arms1
  · intro i; fin_cases i <;> norm_num [arms1]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms1,tripod]
  · intro A B C T hs
    change 4*((91 / 200 : ℝ)*A*(T-A)+(91 / 200 : ℝ)*B*(T-B)+(39 / 200 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(91 / 200 : ℝ)*(A-(5 / 13 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(91 / 200 : ℝ)*(B-(5 / 13 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(39 / 200 : ℝ)*(C-(3 / 13 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((91 / 200 : ℝ)*A*(T-A)+(91 / 200 : ℝ)*B*(T-B)+(39 / 200 : ℝ)*C*(T-C)) = 4*(91 / 200 : ℝ)*(A-(5 / 13 : ℝ)*T)^2 + 4*(91 / 200 : ℝ)*(B-(5 / 13 : ℝ)*T)^2 + 4*(39 / 200 : ℝ)*(C-(3 / 13 : ℝ)*T)^2 := by
      linear_combination ((-21 / 50 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms2 (i : Fin 3) : ℝ := if i = 0 then (1 / 2 : ℝ) else if i = 1 then (1 / 2 : ℝ) else (0 : ℝ)
theorem shape2 : Bounds (tripod arms2) 1 := by
  apply tripod_bounds arms2
  · intro i; fin_cases i <;> norm_num [arms2]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms2,tripod]
  · intro A B C T hs
    change 4*((1 / 2 : ℝ)*A*(T-A)+(1 / 2 : ℝ)*B*(T-B)+(0 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(1 / 2 : ℝ)*(A-(1 / 2 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(1 / 2 : ℝ)*(B-(1 / 2 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(0 : ℝ)*(C-(0 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((1 / 2 : ℝ)*A*(T-A)+(1 / 2 : ℝ)*B*(T-B)+(0 : ℝ)*C*(T-C)) = 4*(1 / 2 : ℝ)*(A-(1 / 2 : ℝ)*T)^2 + 4*(1 / 2 : ℝ)*(B-(1 / 2 : ℝ)*T)^2 + 4*(0 : ℝ)*(C-(0 : ℝ)*T)^2 := by
      linear_combination ((0 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms3 (i : Fin 3) : ℝ := if i = 0 then (5 / 9 : ℝ) else if i = 1 then (5 / 18 : ℝ) else (5 / 18 : ℝ)
theorem shape3 : Bounds (tripod arms3) 1 := by
  apply tripod_bounds arms3
  · intro i; fin_cases i <;> norm_num [arms3]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms3,tripod]
  · intro A B C T hs
    change 4*((5 / 9 : ℝ)*A*(T-A)+(5 / 18 : ℝ)*B*(T-B)+(5 / 18 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(5 / 9 : ℝ)*(A-(2 / 5 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(5 / 18 : ℝ)*(B-(3 / 10 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(5 / 18 : ℝ)*(C-(3 / 10 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((5 / 9 : ℝ)*A*(T-A)+(5 / 18 : ℝ)*B*(T-B)+(5 / 18 : ℝ)*C*(T-C)) = 4*(5 / 9 : ℝ)*(A-(2 / 5 : ℝ)*T)^2 + 4*(5 / 18 : ℝ)*(B-(3 / 10 : ℝ)*T)^2 + 4*(5 / 18 : ℝ)*(C-(3 / 10 : ℝ)*T)^2 := by
      linear_combination ((-4 / 9 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms4 (i : Fin 3) : ℝ := if i = 0 then (35 / 72 : ℝ) else if i = 1 then (35 / 72 : ℝ) else (7 / 72 : ℝ)
theorem shape4 : Bounds (tripod arms4) 1 := by
  apply tripod_bounds arms4
  · intro i; fin_cases i <;> norm_num [arms4]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms4,tripod]
  · intro A B C T hs
    change 4*((35 / 72 : ℝ)*A*(T-A)+(35 / 72 : ℝ)*B*(T-B)+(7 / 72 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(35 / 72 : ℝ)*(A-(3 / 7 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(35 / 72 : ℝ)*(B-(3 / 7 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(7 / 72 : ℝ)*(C-(1 / 7 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((35 / 72 : ℝ)*A*(T-A)+(35 / 72 : ℝ)*B*(T-B)+(7 / 72 : ℝ)*C*(T-C)) = 4*(35 / 72 : ℝ)*(A-(3 / 7 : ℝ)*T)^2 + 4*(35 / 72 : ℝ)*(B-(3 / 7 : ℝ)*T)^2 + 4*(7 / 72 : ℝ)*(C-(1 / 7 : ℝ)*T)^2 := by
      linear_combination ((-5 / 18 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms5 (i : Fin 3) : ℝ := if i = 0 then (18377 / 28800 : ℝ) else if i = 1 then (7567 / 28800 : ℝ) else (5593 / 28800 : ℝ)
theorem shape5 : Bounds (tripod arms5) 1 := by
  apply tripod_bounds arms5
  · intro i; fin_cases i <;> norm_num [arms5]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms5,tripod]
  · intro A B C T hs
    change 4*((18377 / 28800 : ℝ)*A*(T-A)+(7567 / 28800 : ℝ)*B*(T-B)+(5593 / 28800 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(18377 / 28800 : ℝ)*(A-(20 / 47 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(7567 / 28800 : ℝ)*(B-(15 / 47 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(5593 / 28800 : ℝ)*(C-(12 / 47 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((18377 / 28800 : ℝ)*A*(T-A)+(7567 / 28800 : ℝ)*B*(T-B)+(5593 / 28800 : ℝ)*C*(T-C)) = 4*(18377 / 28800 : ℝ)*(A-(20 / 47 : ℝ)*T)^2 + 4*(7567 / 28800 : ℝ)*(B-(15 / 47 : ℝ)*T)^2 + 4*(5593 / 28800 : ℝ)*(C-(12 / 47 : ℝ)*T)^2 := by
      linear_combination ((-2737 / 7200 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms6 (i : Fin 3) : ℝ := if i = 0 then (24 / 49 : ℝ) else if i = 1 then (24 / 49 : ℝ) else (4 / 49 : ℝ)
theorem shape6 : Bounds (tripod arms6) 1 := by
  apply tripod_bounds arms6
  · intro i; fin_cases i <;> norm_num [arms6]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms6,tripod]
  · intro A B C T hs
    change 4*((24 / 49 : ℝ)*A*(T-A)+(24 / 49 : ℝ)*B*(T-B)+(4 / 49 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(24 / 49 : ℝ)*(A-(7 / 16 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(24 / 49 : ℝ)*(B-(7 / 16 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(4 / 49 : ℝ)*(C-(1 / 8 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((24 / 49 : ℝ)*A*(T-A)+(24 / 49 : ℝ)*B*(T-B)+(4 / 49 : ℝ)*C*(T-C)) = 4*(24 / 49 : ℝ)*(A-(7 / 16 : ℝ)*T)^2 + 4*(24 / 49 : ℝ)*(B-(7 / 16 : ℝ)*T)^2 + 4*(4 / 49 : ℝ)*(C-(1 / 8 : ℝ)*T)^2 := by
      linear_combination ((-12 / 49 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
noncomputable def arms7 (i : Fin 3) : ℝ := if i = 0 then (63 / 128 : ℝ) else if i = 1 then (63 / 128 : ℝ) else (9 / 128 : ℝ)
theorem shape7 : Bounds (tripod arms7) 1 := by
  apply tripod_bounds arms7
  · intro i; fin_cases i <;> norm_num [arms7]
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [arms7,tripod]
  · intro A B C T hs
    change 4*((63 / 128 : ℝ)*A*(T-A)+(63 / 128 : ℝ)*B*(T-B)+(9 / 128 : ℝ)*C*(T-C)) ≤ T^2
    have h0 : 0 ≤ 4*(63 / 128 : ℝ)*(A-(4 / 9 : ℝ)*T)^2 := by positivity
    have h1 : 0 ≤ 4*(63 / 128 : ℝ)*(B-(4 / 9 : ℝ)*T)^2 := by positivity
    have h2 : 0 ≤ 4*(9 / 128 : ℝ)*(C-(1 / 9 : ℝ)*T)^2 := by positivity
    have he : T^2-4*((63 / 128 : ℝ)*A*(T-A)+(63 / 128 : ℝ)*B*(T-B)+(9 / 128 : ℝ)*C*(T-C)) = 4*(63 / 128 : ℝ)*(A-(4 / 9 : ℝ)*T)^2 + 4*(63 / 128 : ℝ)*(B-(4 / 9 : ℝ)*T)^2 + 4*(9 / 128 : ℝ)*(C-(1 / 9 : ℝ)*T)^2 := by
      linear_combination ((-7 / 32 : ℝ)*T)*hs
    linarith only [he,h0,h1,h2]
end G
