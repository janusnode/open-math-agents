import DuoCheck22_0
import DuoCheck22_1
import DuoCheck22_2
import DuoCheck22_3
import DuoCheck22_4
import DuoCheck22_5
import DuoCanon22
namespace TwentyTwo.Double.Cert
set_option maxHeartbeats 5200000
set_option maxRecDepth 8400
private theorem branch7 : Checked (terminal false) [false,false,true,false,false,false,false,true,false] := .branch branch8 branch9
private theorem branch6 : Checked (terminal false) [false,false,true,false,false,false,false,true] := .branch branch7 branch10
private theorem branch4 : Checked (terminal false) [false,false,true,false,false,false,false] := .branch branch5 branch6
private theorem branch14 : Checked (terminal false) [false,false,true,false,false,false,true,false,true] := .branch branch15 branch16
private theorem branch12 : Checked (terminal false) [false,false,true,false,false,false,true,false] := .branch branch13 branch14
private theorem branch19 : Checked (terminal false) [false,false,true,false,false,false,true,true,true] := .branch branch20 branch21
private theorem branch17 : Checked (terminal false) [false,false,true,false,false,false,true,true] := .branch branch18 branch19
private theorem branch11 : Checked (terminal false) [false,false,true,false,false,false,true] := .branch branch12 branch17
private theorem branch3 : Checked (terminal false) [false,false,true,false,false,false] := .branch branch4 branch11
private theorem branch25 : Checked (terminal false) [false,false,true,false,false,true,false,false,false] := .branch branch26 branch27
private theorem branch29 : Checked (terminal false) [false,false,true,false,false,true,false,false,true,false] := .branch branch30 branch31
private theorem branch28 : Checked (terminal false) [false,false,true,false,false,true,false,false,true] := .branch branch29 branch32
private theorem branch24 : Checked (terminal false) [false,false,true,false,false,true,false,false] := .branch branch25 branch28
private theorem branch33 : Checked (terminal false) [false,false,true,false,false,true,false,true] := .branch branch34 branch35
private theorem branch23 : Checked (terminal false) [false,false,true,false,false,true,false] := .branch branch24 branch33
private theorem branch22 : Checked (terminal false) [false,false,true,false,false,true] := .branch branch23 branch36
private theorem branch2 : Checked (terminal false) [false,false,true,false,false] := .branch branch3 branch22
private theorem branch42 : Checked (terminal false) [false,false,true,false,true,false,false,false,true] := .branch branch43 branch44
private theorem branch40 : Checked (terminal false) [false,false,true,false,true,false,false,false] := .branch branch41 branch42
private theorem branch39 : Checked (terminal false) [false,false,true,false,true,false,false] := .branch branch40 branch45
private theorem branch48 : Checked (terminal false) [false,false,true,false,true,false,true,false,false] := .branch branch49 branch50
private theorem branch47 : Checked (terminal false) [false,false,true,false,true,false,true,false] := .branch branch48 branch51
private theorem branch46 : Checked (terminal false) [false,false,true,false,true,false,true] := .branch branch47 branch52
private theorem branch38 : Checked (terminal false) [false,false,true,false,true,false] := .branch branch39 branch46
private theorem branch57 : Checked (terminal false) [false,false,true,false,true,true,false,true,false] := .branch branch58 branch59
private theorem branch56 : Checked (terminal false) [false,false,true,false,true,true,false,true] := .branch branch57 branch60
private theorem branch54 : Checked (terminal false) [false,false,true,false,true,true,false] := .branch branch55 branch56
private theorem branch64 : Checked (terminal false) [false,false,true,false,true,true,true,false,true] := .branch branch65 branch66
private theorem branch62 : Checked (terminal false) [false,false,true,false,true,true,true,false] := .branch branch63 branch64
private theorem branch68 : Checked (terminal false) [false,false,true,false,true,true,true,true,false] := .branch branch69 branch70
private theorem branch67 : Checked (terminal false) [false,false,true,false,true,true,true,true] := .branch branch68 branch71
private theorem branch61 : Checked (terminal false) [false,false,true,false,true,true,true] := .branch branch62 branch67
private theorem branch53 : Checked (terminal false) [false,false,true,false,true,true] := .branch branch54 branch61
private theorem branch37 : Checked (terminal false) [false,false,true,false,true] := .branch branch38 branch53
private theorem branch1 : Checked (terminal false) [false,false,true,false] := .branch branch2 branch37
private theorem branch78 : Checked (terminal false) [false,false,true,true,false,false,false,false,true] := .branch branch79 branch80
private theorem branch76 : Checked (terminal false) [false,false,true,true,false,false,false,false] := .branch branch77 branch78
private theorem branch82 : Checked (terminal false) [false,false,true,true,false,false,false,true,false] := .branch branch83 branch84
private theorem branch81 : Checked (terminal false) [false,false,true,true,false,false,false,true] := .branch branch82 branch85
private theorem branch75 : Checked (terminal false) [false,false,true,true,false,false,false] := .branch branch76 branch81
private theorem branch88 : Checked (terminal false) [false,false,true,true,false,false,true,true] := .branch branch89 branch90
private theorem branch86 : Checked (terminal false) [false,false,true,true,false,false,true] := .branch branch87 branch88
private theorem branch74 : Checked (terminal false) [false,false,true,true,false,false] := .branch branch75 branch86
private theorem branch73 : Checked (terminal false) [false,false,true,true,false] := .branch branch74 branch91
private theorem branch97 : Checked (terminal false) [false,false,true,true,true,false,false,false,true] := .branch branch98 branch99
private theorem branch95 : Checked (terminal false) [false,false,true,true,true,false,false,false] := .branch branch96 branch97
private theorem branch94 : Checked (terminal false) [false,false,true,true,true,false,false] := .branch branch95 branch100
private theorem branch103 : Checked (terminal false) [false,false,true,true,true,false,true,false,false] := .branch branch104 branch105
private theorem branch102 : Checked (terminal false) [false,false,true,true,true,false,true,false] := .branch branch103 branch106
private theorem branch110 : Checked (terminal false) [false,false,true,true,true,false,true,true,true,false] := .branch branch111 branch112
private theorem branch109 : Checked (terminal false) [false,false,true,true,true,false,true,true,true] := .branch branch110 branch113
private theorem branch107 : Checked (terminal false) [false,false,true,true,true,false,true,true] := .branch branch108 branch109
private theorem branch101 : Checked (terminal false) [false,false,true,true,true,false,true] := .branch branch102 branch107
private theorem branch93 : Checked (terminal false) [false,false,true,true,true,false] := .branch branch94 branch101
private theorem branch117 : Checked (terminal false) [false,false,true,true,true,true,false,false,false] := .branch branch118 branch119
private theorem branch116 : Checked (terminal false) [false,false,true,true,true,true,false,false] := .branch branch117 branch120
private theorem branch122 : Checked (terminal false) [false,false,true,true,true,true,false,true,false] := .branch branch123 branch124
private theorem branch121 : Checked (terminal false) [false,false,true,true,true,true,false,true] := .branch branch122 branch125
private theorem branch115 : Checked (terminal false) [false,false,true,true,true,true,false] := .branch branch116 branch121
private theorem branch114 : Checked (terminal false) [false,false,true,true,true,true] := .branch branch115 branch126
private theorem branch92 : Checked (terminal false) [false,false,true,true,true] := .branch branch93 branch114
private theorem branch72 : Checked (terminal false) [false,false,true,true] := .branch branch73 branch92
private theorem branch0 : Checked (terminal false) [false,false,true] := .branch branch1 branch72
private theorem branch133 : Checked (terminal true) [false,false,true,false,false,false,false,true] := .branch branch134 branch135
private theorem branch131 : Checked (terminal true) [false,false,true,false,false,false,false] := .branch branch132 branch133
private theorem branch138 : Checked (terminal true) [false,false,true,false,false,false,true,false,false] := .branch branch139 branch140
private theorem branch137 : Checked (terminal true) [false,false,true,false,false,false,true,false] := .branch branch138 branch141
private theorem branch136 : Checked (terminal true) [false,false,true,false,false,false,true] := .branch branch137 branch142
private theorem branch130 : Checked (terminal true) [false,false,true,false,false,false] := .branch branch131 branch136
private theorem branch145 : Checked (terminal true) [false,false,true,false,false,true,false,false] := .branch branch146 branch147
private theorem branch144 : Checked (terminal true) [false,false,true,false,false,true,false] := .branch branch145 branch148
private theorem branch152 : Checked (terminal true) [false,false,true,false,false,true,true,false,true] := .branch branch153 branch154
private theorem branch150 : Checked (terminal true) [false,false,true,false,false,true,true,false] := .branch branch151 branch152
private theorem branch149 : Checked (terminal true) [false,false,true,false,false,true,true] := .branch branch150 branch155
private theorem branch143 : Checked (terminal true) [false,false,true,false,false,true] := .branch branch144 branch149
private theorem branch129 : Checked (terminal true) [false,false,true,false,false] := .branch branch130 branch143
private theorem branch161 : Checked (terminal true) [false,false,true,false,true,true,false,true] := .branch branch162 branch163
private theorem branch159 : Checked (terminal true) [false,false,true,false,true,true,false] := .branch branch160 branch161
private theorem branch165 : Checked (terminal true) [false,false,true,false,true,true,true,false] := .branch branch166 branch167
private theorem branch164 : Checked (terminal true) [false,false,true,false,true,true,true] := .branch branch165 branch168
private theorem branch158 : Checked (terminal true) [false,false,true,false,true,true] := .branch branch159 branch164
private theorem branch156 : Checked (terminal true) [false,false,true,false,true] := .branch branch157 branch158
private theorem branch128 : Checked (terminal true) [false,false,true,false] := .branch branch129 branch156
private theorem branch173 : Checked (terminal true) [false,false,true,true,false,false,true] := .branch branch174 branch175
private theorem branch171 : Checked (terminal true) [false,false,true,true,false,false] := .branch branch172 branch173
private theorem branch178 : Checked (terminal true) [false,false,true,true,false,true,false,false] := .branch branch179 branch180
private theorem branch177 : Checked (terminal true) [false,false,true,true,false,true,false] := .branch branch178 branch181
private theorem branch185 : Checked (terminal true) [false,false,true,true,false,true,true,false,true] := .branch branch186 branch187
private theorem branch183 : Checked (terminal true) [false,false,true,true,false,true,true,false] := .branch branch184 branch185
private theorem branch188 : Checked (terminal true) [false,false,true,true,false,true,true,true] := .branch branch189 branch190
private theorem branch182 : Checked (terminal true) [false,false,true,true,false,true,true] := .branch branch183 branch188
private theorem branch176 : Checked (terminal true) [false,false,true,true,false,true] := .branch branch177 branch182
private theorem branch170 : Checked (terminal true) [false,false,true,true,false] := .branch branch171 branch176
private theorem branch194 : Checked (terminal true) [false,false,true,true,true,false,false,false] := .branch branch195 branch196
private theorem branch193 : Checked (terminal true) [false,false,true,true,true,false,false] := .branch branch194 branch197
private theorem branch198 : Checked (terminal true) [false,false,true,true,true,false,true] := .branch branch199 branch200
private theorem branch192 : Checked (terminal true) [false,false,true,true,true,false] := .branch branch193 branch198
private theorem branch202 : Checked (terminal true) [false,false,true,true,true,true,false] := .branch branch203 branch204
private theorem branch201 : Checked (terminal true) [false,false,true,true,true,true] := .branch branch202 branch205
private theorem branch191 : Checked (terminal true) [false,false,true,true,true] := .branch branch192 branch201
private theorem branch169 : Checked (terminal true) [false,false,true,true] := .branch branch170 branch191
private theorem branch127 : Checked (terminal true) [false,false,true] := .branch branch128 branch169
theorem no001 : No001 := by
  intro k
  cases k
  · exact branch0
  · exact branch127

end TwentyTwo.Double.Cert
