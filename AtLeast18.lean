/-
Every program of the 60-bit puzzle has at least 18 instructions.
The imported pieces are made by run_search.py: each one is an answer of the compiled search for
10 helpers, as a theorem of its own, for example `run 5 1 192 0 = false`.
-/
import S10_000
import S10_001
import S10_002
import S10_003
import S10_004
import S10_005
import S10_006
import S10_007
import S10_008
import S10_009
import S10_010
import S10_011
import S10_012
import S10_013
import S10_014
import S10_015
import S10_016
import S10_017
import S10_018
import S10_019
import S10_020
import S10_021
import S10_022
import S10_023
import S10_024
import S10_025
import S10_026
import S10_027
import S10_028
import S10_029
import S10_030
import S10_031
import S10_032
import S10_033
import S10_034
import S10_035
import S10_036
import S10_037
import S10_038
import S10_039
import S10_040
import S10_041
import S10_042
import S10_043
import S10_044
import S10_045
import S10_046
import S10_047
import S10_048
import S10_049
import S10_050
import S10_051
import S10_052
import S10_053
import S10_054
import S10_055
import S10_056
import S10_057
import S10_058
import S10_059
import S10_060
import S10_061
import S10_062
import S10_063
import S10_064
import S10_065
import S10_066
import S10_067
import S10_068
import S10_069
import S10_070
import S10_071
import S10_072
import S10_073
import S10_074
import S10_075
import S10_076
import S10_077
import S10_078
import S10_079
import S10_080
import S10_081
import S10_082
import S10_083
import S10_084
import S10_085
import S10_086
import S10_087
import S10_088
import S10_089
import S10_090
import S10_091
import S10_092
import S10_093
import S10_094
import S10_095
import S10_096
import S10_097
import S10_098
import S10_099
import S10_100
import S10_101
import S10_102
import S10_103
import S10_104
import S10_105
import S10_106
import S10_107
import S10_108
import S10_109
import S10_110
import S10_111
import S10_112
import S10_113
import S10_114
import S10_115
import S10_116
import S10_117
import S10_118
import S10_119
import S10_120
import S10_121
import S10_122
import S10_123
import S10_124
import S10_125
import S10_126
import S10_127
import S10_128
import S10_129
import S10_130
import S10_131
import S10_132
import S10_133
import S10_134
import S10_135
import S10_136
import S10_137
import S10_138
import S10_139
import S10_140
import S10_141
import S10_142
import S10_143
import S10_144
import S10_145
import S10_146
import S10_147
import S10_148
import S10_149
import S10_150
import S10_151
import S10_152
import S10_153
import S10_154
import S10_155
import S10_156
import S10_157
import S10_158
import S10_159
import S10_160
import S10_161
import S10_162
import S10_163
import S10_164
import S10_165
import S10_166
import S10_167
import S10_168
import S10_169
import S10_170
import S10_171
import S10_172
import S10_173
import S10_174
import S10_175
import S10_176
import S10_177
import S10_178
import S10_179
import S10_180
import S10_181
import S10_182
import S10_183
import S10_184
import S10_185
import S10_186
import S10_187
import S10_188
import S10_189
import S10_190
import S10_191

namespace Search18
open DoubleLilyPad

/-- All 192 parts say "no". -/
theorem all_parts_10 : Upto 5 1 192 192 := by
  have h0 : Upto 5 1 192 0 := no_part _ _ _
  have h1 : Upto 5 1 192 1 := one_more h0 S10_000
  have h2 : Upto 5 1 192 2 := one_more h1 S10_001
  have h3 : Upto 5 1 192 3 := one_more h2 S10_002
  have h4 : Upto 5 1 192 4 := one_more h3 S10_003
  have h5 : Upto 5 1 192 5 := one_more h4 S10_004
  have h6 : Upto 5 1 192 6 := one_more h5 S10_005
  have h7 : Upto 5 1 192 7 := one_more h6 S10_006
  have h8 : Upto 5 1 192 8 := one_more h7 S10_007
  have h9 : Upto 5 1 192 9 := one_more h8 S10_008
  have h10 : Upto 5 1 192 10 := one_more h9 S10_009
  have h11 : Upto 5 1 192 11 := one_more h10 S10_010
  have h12 : Upto 5 1 192 12 := one_more h11 S10_011
  have h13 : Upto 5 1 192 13 := one_more h12 S10_012
  have h14 : Upto 5 1 192 14 := one_more h13 S10_013
  have h15 : Upto 5 1 192 15 := one_more h14 S10_014
  have h16 : Upto 5 1 192 16 := one_more h15 S10_015
  have h17 : Upto 5 1 192 17 := one_more h16 S10_016
  have h18 : Upto 5 1 192 18 := one_more h17 S10_017
  have h19 : Upto 5 1 192 19 := one_more h18 S10_018
  have h20 : Upto 5 1 192 20 := one_more h19 S10_019
  have h21 : Upto 5 1 192 21 := one_more h20 S10_020
  have h22 : Upto 5 1 192 22 := one_more h21 S10_021
  have h23 : Upto 5 1 192 23 := one_more h22 S10_022
  have h24 : Upto 5 1 192 24 := one_more h23 S10_023
  have h25 : Upto 5 1 192 25 := one_more h24 S10_024
  have h26 : Upto 5 1 192 26 := one_more h25 S10_025
  have h27 : Upto 5 1 192 27 := one_more h26 S10_026
  have h28 : Upto 5 1 192 28 := one_more h27 S10_027
  have h29 : Upto 5 1 192 29 := one_more h28 S10_028
  have h30 : Upto 5 1 192 30 := one_more h29 S10_029
  have h31 : Upto 5 1 192 31 := one_more h30 S10_030
  have h32 : Upto 5 1 192 32 := one_more h31 S10_031
  have h33 : Upto 5 1 192 33 := one_more h32 S10_032
  have h34 : Upto 5 1 192 34 := one_more h33 S10_033
  have h35 : Upto 5 1 192 35 := one_more h34 S10_034
  have h36 : Upto 5 1 192 36 := one_more h35 S10_035
  have h37 : Upto 5 1 192 37 := one_more h36 S10_036
  have h38 : Upto 5 1 192 38 := one_more h37 S10_037
  have h39 : Upto 5 1 192 39 := one_more h38 S10_038
  have h40 : Upto 5 1 192 40 := one_more h39 S10_039
  have h41 : Upto 5 1 192 41 := one_more h40 S10_040
  have h42 : Upto 5 1 192 42 := one_more h41 S10_041
  have h43 : Upto 5 1 192 43 := one_more h42 S10_042
  have h44 : Upto 5 1 192 44 := one_more h43 S10_043
  have h45 : Upto 5 1 192 45 := one_more h44 S10_044
  have h46 : Upto 5 1 192 46 := one_more h45 S10_045
  have h47 : Upto 5 1 192 47 := one_more h46 S10_046
  have h48 : Upto 5 1 192 48 := one_more h47 S10_047
  have h49 : Upto 5 1 192 49 := one_more h48 S10_048
  have h50 : Upto 5 1 192 50 := one_more h49 S10_049
  have h51 : Upto 5 1 192 51 := one_more h50 S10_050
  have h52 : Upto 5 1 192 52 := one_more h51 S10_051
  have h53 : Upto 5 1 192 53 := one_more h52 S10_052
  have h54 : Upto 5 1 192 54 := one_more h53 S10_053
  have h55 : Upto 5 1 192 55 := one_more h54 S10_054
  have h56 : Upto 5 1 192 56 := one_more h55 S10_055
  have h57 : Upto 5 1 192 57 := one_more h56 S10_056
  have h58 : Upto 5 1 192 58 := one_more h57 S10_057
  have h59 : Upto 5 1 192 59 := one_more h58 S10_058
  have h60 : Upto 5 1 192 60 := one_more h59 S10_059
  have h61 : Upto 5 1 192 61 := one_more h60 S10_060
  have h62 : Upto 5 1 192 62 := one_more h61 S10_061
  have h63 : Upto 5 1 192 63 := one_more h62 S10_062
  have h64 : Upto 5 1 192 64 := one_more h63 S10_063
  have h65 : Upto 5 1 192 65 := one_more h64 S10_064
  have h66 : Upto 5 1 192 66 := one_more h65 S10_065
  have h67 : Upto 5 1 192 67 := one_more h66 S10_066
  have h68 : Upto 5 1 192 68 := one_more h67 S10_067
  have h69 : Upto 5 1 192 69 := one_more h68 S10_068
  have h70 : Upto 5 1 192 70 := one_more h69 S10_069
  have h71 : Upto 5 1 192 71 := one_more h70 S10_070
  have h72 : Upto 5 1 192 72 := one_more h71 S10_071
  have h73 : Upto 5 1 192 73 := one_more h72 S10_072
  have h74 : Upto 5 1 192 74 := one_more h73 S10_073
  have h75 : Upto 5 1 192 75 := one_more h74 S10_074
  have h76 : Upto 5 1 192 76 := one_more h75 S10_075
  have h77 : Upto 5 1 192 77 := one_more h76 S10_076
  have h78 : Upto 5 1 192 78 := one_more h77 S10_077
  have h79 : Upto 5 1 192 79 := one_more h78 S10_078
  have h80 : Upto 5 1 192 80 := one_more h79 S10_079
  have h81 : Upto 5 1 192 81 := one_more h80 S10_080
  have h82 : Upto 5 1 192 82 := one_more h81 S10_081
  have h83 : Upto 5 1 192 83 := one_more h82 S10_082
  have h84 : Upto 5 1 192 84 := one_more h83 S10_083
  have h85 : Upto 5 1 192 85 := one_more h84 S10_084
  have h86 : Upto 5 1 192 86 := one_more h85 S10_085
  have h87 : Upto 5 1 192 87 := one_more h86 S10_086
  have h88 : Upto 5 1 192 88 := one_more h87 S10_087
  have h89 : Upto 5 1 192 89 := one_more h88 S10_088
  have h90 : Upto 5 1 192 90 := one_more h89 S10_089
  have h91 : Upto 5 1 192 91 := one_more h90 S10_090
  have h92 : Upto 5 1 192 92 := one_more h91 S10_091
  have h93 : Upto 5 1 192 93 := one_more h92 S10_092
  have h94 : Upto 5 1 192 94 := one_more h93 S10_093
  have h95 : Upto 5 1 192 95 := one_more h94 S10_094
  have h96 : Upto 5 1 192 96 := one_more h95 S10_095
  have h97 : Upto 5 1 192 97 := one_more h96 S10_096
  have h98 : Upto 5 1 192 98 := one_more h97 S10_097
  have h99 : Upto 5 1 192 99 := one_more h98 S10_098
  have h100 : Upto 5 1 192 100 := one_more h99 S10_099
  have h101 : Upto 5 1 192 101 := one_more h100 S10_100
  have h102 : Upto 5 1 192 102 := one_more h101 S10_101
  have h103 : Upto 5 1 192 103 := one_more h102 S10_102
  have h104 : Upto 5 1 192 104 := one_more h103 S10_103
  have h105 : Upto 5 1 192 105 := one_more h104 S10_104
  have h106 : Upto 5 1 192 106 := one_more h105 S10_105
  have h107 : Upto 5 1 192 107 := one_more h106 S10_106
  have h108 : Upto 5 1 192 108 := one_more h107 S10_107
  have h109 : Upto 5 1 192 109 := one_more h108 S10_108
  have h110 : Upto 5 1 192 110 := one_more h109 S10_109
  have h111 : Upto 5 1 192 111 := one_more h110 S10_110
  have h112 : Upto 5 1 192 112 := one_more h111 S10_111
  have h113 : Upto 5 1 192 113 := one_more h112 S10_112
  have h114 : Upto 5 1 192 114 := one_more h113 S10_113
  have h115 : Upto 5 1 192 115 := one_more h114 S10_114
  have h116 : Upto 5 1 192 116 := one_more h115 S10_115
  have h117 : Upto 5 1 192 117 := one_more h116 S10_116
  have h118 : Upto 5 1 192 118 := one_more h117 S10_117
  have h119 : Upto 5 1 192 119 := one_more h118 S10_118
  have h120 : Upto 5 1 192 120 := one_more h119 S10_119
  have h121 : Upto 5 1 192 121 := one_more h120 S10_120
  have h122 : Upto 5 1 192 122 := one_more h121 S10_121
  have h123 : Upto 5 1 192 123 := one_more h122 S10_122
  have h124 : Upto 5 1 192 124 := one_more h123 S10_123
  have h125 : Upto 5 1 192 125 := one_more h124 S10_124
  have h126 : Upto 5 1 192 126 := one_more h125 S10_125
  have h127 : Upto 5 1 192 127 := one_more h126 S10_126
  have h128 : Upto 5 1 192 128 := one_more h127 S10_127
  have h129 : Upto 5 1 192 129 := one_more h128 S10_128
  have h130 : Upto 5 1 192 130 := one_more h129 S10_129
  have h131 : Upto 5 1 192 131 := one_more h130 S10_130
  have h132 : Upto 5 1 192 132 := one_more h131 S10_131
  have h133 : Upto 5 1 192 133 := one_more h132 S10_132
  have h134 : Upto 5 1 192 134 := one_more h133 S10_133
  have h135 : Upto 5 1 192 135 := one_more h134 S10_134
  have h136 : Upto 5 1 192 136 := one_more h135 S10_135
  have h137 : Upto 5 1 192 137 := one_more h136 S10_136
  have h138 : Upto 5 1 192 138 := one_more h137 S10_137
  have h139 : Upto 5 1 192 139 := one_more h138 S10_138
  have h140 : Upto 5 1 192 140 := one_more h139 S10_139
  have h141 : Upto 5 1 192 141 := one_more h140 S10_140
  have h142 : Upto 5 1 192 142 := one_more h141 S10_141
  have h143 : Upto 5 1 192 143 := one_more h142 S10_142
  have h144 : Upto 5 1 192 144 := one_more h143 S10_143
  have h145 : Upto 5 1 192 145 := one_more h144 S10_144
  have h146 : Upto 5 1 192 146 := one_more h145 S10_145
  have h147 : Upto 5 1 192 147 := one_more h146 S10_146
  have h148 : Upto 5 1 192 148 := one_more h147 S10_147
  have h149 : Upto 5 1 192 149 := one_more h148 S10_148
  have h150 : Upto 5 1 192 150 := one_more h149 S10_149
  have h151 : Upto 5 1 192 151 := one_more h150 S10_150
  have h152 : Upto 5 1 192 152 := one_more h151 S10_151
  have h153 : Upto 5 1 192 153 := one_more h152 S10_152
  have h154 : Upto 5 1 192 154 := one_more h153 S10_153
  have h155 : Upto 5 1 192 155 := one_more h154 S10_154
  have h156 : Upto 5 1 192 156 := one_more h155 S10_155
  have h157 : Upto 5 1 192 157 := one_more h156 S10_156
  have h158 : Upto 5 1 192 158 := one_more h157 S10_157
  have h159 : Upto 5 1 192 159 := one_more h158 S10_158
  have h160 : Upto 5 1 192 160 := one_more h159 S10_159
  have h161 : Upto 5 1 192 161 := one_more h160 S10_160
  have h162 : Upto 5 1 192 162 := one_more h161 S10_161
  have h163 : Upto 5 1 192 163 := one_more h162 S10_162
  have h164 : Upto 5 1 192 164 := one_more h163 S10_163
  have h165 : Upto 5 1 192 165 := one_more h164 S10_164
  have h166 : Upto 5 1 192 166 := one_more h165 S10_165
  have h167 : Upto 5 1 192 167 := one_more h166 S10_166
  have h168 : Upto 5 1 192 168 := one_more h167 S10_167
  have h169 : Upto 5 1 192 169 := one_more h168 S10_168
  have h170 : Upto 5 1 192 170 := one_more h169 S10_169
  have h171 : Upto 5 1 192 171 := one_more h170 S10_170
  have h172 : Upto 5 1 192 172 := one_more h171 S10_171
  have h173 : Upto 5 1 192 173 := one_more h172 S10_172
  have h174 : Upto 5 1 192 174 := one_more h173 S10_173
  have h175 : Upto 5 1 192 175 := one_more h174 S10_174
  have h176 : Upto 5 1 192 176 := one_more h175 S10_175
  have h177 : Upto 5 1 192 177 := one_more h176 S10_176
  have h178 : Upto 5 1 192 178 := one_more h177 S10_177
  have h179 : Upto 5 1 192 179 := one_more h178 S10_178
  have h180 : Upto 5 1 192 180 := one_more h179 S10_179
  have h181 : Upto 5 1 192 181 := one_more h180 S10_180
  have h182 : Upto 5 1 192 182 := one_more h181 S10_181
  have h183 : Upto 5 1 192 183 := one_more h182 S10_182
  have h184 : Upto 5 1 192 184 := one_more h183 S10_183
  have h185 : Upto 5 1 192 185 := one_more h184 S10_184
  have h186 : Upto 5 1 192 186 := one_more h185 S10_185
  have h187 : Upto 5 1 192 187 := one_more h186 S10_186
  have h188 : Upto 5 1 192 188 := one_more h187 S10_187
  have h189 : Upto 5 1 192 189 := one_more h188 S10_188
  have h190 : Upto 5 1 192 190 := one_more h189 S10_189
  have h191 : Upto 5 1 192 191 := one_more h190 S10_190
  have h192 : Upto 5 1 192 192 := one_more h191 S10_191
  exact h192

/-- **Every program of the real 6-register puzzle (start values 3 and 5, one number per instruction,
values up to 10^18) that makes all seven targets has at least 18 instructions.** -/
theorem at_least_18 {R : Regs} {seen : VSet} {m : Nat} (hm : Machine lim60 regs60 R seen m)
    (hall : ∀ t, T60 t → seen t) : 18 ≤ m :=
  bound_of_runs (j := 5) (k := 1) (n := 192) (by decide) all_parts_10 hm hall

#print axioms at_least_18

end Search18
