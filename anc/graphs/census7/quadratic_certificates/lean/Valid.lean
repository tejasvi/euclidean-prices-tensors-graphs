import Forms
namespace G
set_option maxHeartbeats 0
set_option maxRecDepth 50000
def fullMass (a b c d e f g : ℕ) : Lin := [(21,↑((a + b + c + d + e + f + g)^2)),
(0,-↑(4*a*b)),
(1,-↑(4*a*c)),
(2,-↑(4*a*d)),
(3,-↑(4*a*e)),
(4,-↑(4*a*f)),
(5,-↑(4*a*g)),
(6,-↑(4*b*c)),
(7,-↑(4*b*d)),
(8,-↑(4*b*e)),
(9,-↑(4*b*f)),
(10,-↑(4*b*g)),
(11,-↑(4*c*d)),
(12,-↑(4*c*e)),
(13,-↑(4*c*f)),
(14,-↑(4*c*g)),
(15,-↑(4*d*e)),
(16,-↑(4*d*f)),
(17,-↑(4*d*g)),
(18,-↑(4*e*f)),
(19,-↑(4*e*g)),
(20,-↑(4*f*g))]
def trim (l : Lin) := l.filter (fun t => t.2 != 0)
theorem trim_ok (x : ℕ → ℝ) (l : Lin) : ev x (trim l) = ev x l := by
  unfold trim
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,a⟩
    by_cases h : a = 0 <;> simp [h, ev, ih]
structure Valid (x : ℕ → ℝ) : Prop where
  hz : 0 < x 21
  hm : ∀ a b c d e f g, 0 ≤ ev x (fullMass a b c d e f g)
  hf57 : 0 ≤ ev x f57
  hf20 : 0 ≤ ev x f20
  hf139 : 0 ≤ ev x f139
  hf68 : 0 ≤ ev x f68
  hf71 : 0 ≤ ev x f71
  hf45 : 0 ≤ ev x f45
  hf9 : 0 ≤ ev x f9
  hf30 : 0 ≤ ev x f30
  hf38 : 0 ≤ ev x f38
  hf36 : 0 ≤ ev x f36
  hf87 : 0 ≤ ev x f87
  hf21 : 0 ≤ ev x f21
  hf23 : 0 ≤ ev x f23
  hf77 : 0 ≤ ev x f77
  hf34 : 0 ≤ ev x f34
  hf31 : 0 ≤ ev x f31
  hf27 : 0 ≤ ev x f27
  hf3 : 0 ≤ ev x f3
  hf47 : 0 ≤ ev x f47
  hf90 : 0 ≤ ev x f90
  hf42 : 0 ≤ ev x f42
  hf7 : 0 ≤ ev x f7
  hf41 : 0 ≤ ev x f41
  hf40 : 0 ≤ ev x f40
  hf67 : 0 ≤ ev x f67
  hf2 : 0 ≤ ev x f2
  hf26 : 0 ≤ ev x f26
  hf4 : 0 ≤ ev x f4
  hf75 : 0 ≤ ev x f75
  hf56 : 0 ≤ ev x f56
  hf72 : 0 ≤ ev x f72
  hf85 : 0 ≤ ev x f85
  hf55 : 0 ≤ ev x f55
  hf18 : 0 ≤ ev x f18
  hf37 : 0 ≤ ev x f37
  hf83 : 0 ≤ ev x f83
  hf44 : 0 ≤ ev x f44
  hf78 : 0 ≤ ev x f78
  hf94 : 0 ≤ ev x f94
  hf61 : 0 ≤ ev x f61
  hf13 : 0 ≤ ev x f13
  hf24 : 0 ≤ ev x f24
  hf92 : 0 ≤ ev x f92
  hf88 : 0 ≤ ev x f88
  hf25 : 0 ≤ ev x f25
  hf145 : 0 ≤ ev x f145
  hf66 : 0 ≤ ev x f66
  hf150 : 0 ≤ ev x f150
  hf63 : 0 ≤ ev x f63
  hf35 : 0 ≤ ev x f35
  hf48 : 0 ≤ ev x f48
  hf32 : 0 ≤ ev x f32
  hf39 : 0 ≤ ev x f39
  hf91 : 0 ≤ ev x f91
  hf10 : 0 ≤ ev x f10
  hf58 : 0 ≤ ev x f58
  hf98 : 0 ≤ ev x f98
  hf101 : 0 ≤ ev x f101
  hf104 : 0 ≤ ev x f104
  hf108 : 0 ≤ ev x f108
  hf11 : 0 ≤ ev x f11
  hf14 : 0 ≤ ev x f14
  hf64 : 0 ≤ ev x f64
  hf147 : 0 ≤ ev x f147
  hf43 : 0 ≤ ev x f43
  hf86 : 0 ≤ ev x f86
  hf99 : 0 ≤ ev x f99
  hf82 : 0 ≤ ev x f82
  hf74 : 0 ≤ ev x f74
  hf0 : 0 ≤ ev x f0
  hf107 : 0 ≤ ev x f107
  hf115 : 0 ≤ ev x f115
  hf89 : 0 ≤ ev x f89
  hf70 : 0 ≤ ev x f70
  hf81 : 0 ≤ ev x f81
  hf97 : 0 ≤ ev x f97
  hf106 : 0 ≤ ev x f106
  hf151 : 0 ≤ ev x f151
  hf141 : 0 ≤ ev x f141
  hf8 : 0 ≤ ev x f8
  hf19 : 0 ≤ ev x f19
  hf138 : 0 ≤ ev x f138
  hf16 : 0 ≤ ev x f16
  hf76 : 0 ≤ ev x f76
  hf117 : 0 ≤ ev x f117
  hf128 : 0 ≤ ev x f128
  hf102 : 0 ≤ ev x f102
  hf135 : 0 ≤ ev x f135
  hf133 : 0 ≤ ev x f133
  hf5 : 0 ≤ ev x f5
  hf95 : 0 ≤ ev x f95
  p13 : x 2 * x 8 ≤ x 0 * x 15 + x 3 * x 7
  p19 : x 2 * x 10 ≤ x 0 * x 17 + x 5 * x 7
  p23 : x 4 * x 8 ≤ x 0 * x 18 + x 3 * x 9
  p28 : x 4 * x 10 ≤ x 0 * x 20 + x 5 * x 9
  p37 : x 2 * x 14 ≤ x 1 * x 17 + x 5 * x 11
  p46 : x 4 * x 14 ≤ x 1 * x 20 + x 5 * x 13
  p51 : x 2 * x 19 ≤ x 3 * x 17 + x 5 * x 15
  p58 : x 4 * x 19 ≤ x 3 * x 20 + x 5 * x 18
  p73 : x 8 * x 14 ≤ x 6 * x 19 + x 10 * x 12
  p79 : x 8 * x 16 ≤ x 7 * x 18 + x 9 * x 15
  p98 : x 14 * x 16 ≤ x 11 * x 20 + x 13 * x 17
  p87 : x 8 * x 20 ≤ x 9 * x 19 + x 10 * x 18
  p86 : x 10 * x 16 ≤ x 7 * x 20 + x 9 * x 17
  p103 : x 16 * x 19 ≤ x 15 * x 20 + x 17 * x 18

end G
