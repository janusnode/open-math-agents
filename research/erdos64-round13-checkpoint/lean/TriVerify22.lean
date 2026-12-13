import TriCheck22_0
import TriCheck22_1
import TriCheck22_2
import TriCheck22_3
import TriCanon22
namespace TwentyTwo.Triple.Cert
set_option maxHeartbeats 5200000
set_option maxRecDepth 8400
private theorem branch7 : Checked terminal [false,false,true,false,false,false,true,false,false] := .branch branch8 branch9
private theorem branch6 : Checked terminal [false,false,true,false,false,false,true,false] := .branch branch7 branch10
private theorem branch12 : Checked terminal [false,false,true,false,false,false,true,true,false] := .branch branch13 branch14
private theorem branch11 : Checked terminal [false,false,true,false,false,false,true,true] := .branch branch12 branch15
private theorem branch5 : Checked terminal [false,false,true,false,false,false,true] := .branch branch6 branch11
private theorem branch3 : Checked terminal [false,false,true,false,false,false] := .branch branch4 branch5
private theorem branch22 : Checked terminal [false,false,true,false,false,true,false,false,true,true] := .branch branch23 branch24
private theorem branch20 : Checked terminal [false,false,true,false,false,true,false,false,true] := .branch branch21 branch22
private theorem branch18 : Checked terminal [false,false,true,false,false,true,false,false] := .branch branch19 branch20
private theorem branch27 : Checked terminal [false,false,true,false,false,true,false,true,true] := .branch branch28 branch29
private theorem branch25 : Checked terminal [false,false,true,false,false,true,false,true] := .branch branch26 branch27
private theorem branch17 : Checked terminal [false,false,true,false,false,true,false] := .branch branch18 branch25
private theorem branch34 : Checked terminal [false,false,true,false,false,true,true,false,false,true] := .branch branch35 branch36
private theorem branch32 : Checked terminal [false,false,true,false,false,true,true,false,false] := .branch branch33 branch34
private theorem branch37 : Checked terminal [false,false,true,false,false,true,true,false,true] := .branch branch38 branch39
private theorem branch31 : Checked terminal [false,false,true,false,false,true,true,false] := .branch branch32 branch37
private theorem branch41 : Checked terminal [false,false,true,false,false,true,true,true,false] := .branch branch42 branch43
private theorem branch40 : Checked terminal [false,false,true,false,false,true,true,true] := .branch branch41 branch44
private theorem branch30 : Checked terminal [false,false,true,false,false,true,true] := .branch branch31 branch40
private theorem branch16 : Checked terminal [false,false,true,false,false,true] := .branch branch17 branch30
private theorem branch2 : Checked terminal [false,false,true,false,false] := .branch branch3 branch16
private theorem branch51 : Checked terminal [false,false,true,false,true,false,true,false,true] := .branch branch52 branch53
private theorem branch49 : Checked terminal [false,false,true,false,true,false,true,false] := .branch branch50 branch51
private theorem branch54 : Checked terminal [false,false,true,false,true,false,true,true] := .branch branch55 branch56
private theorem branch48 : Checked terminal [false,false,true,false,true,false,true] := .branch branch49 branch54
private theorem branch46 : Checked terminal [false,false,true,false,true,false] := .branch branch47 branch48
private theorem branch62 : Checked terminal [false,false,true,false,true,true,false,false,false,true] := .branch branch63 branch64
private theorem branch60 : Checked terminal [false,false,true,false,true,true,false,false,false] := .branch branch61 branch62
private theorem branch66 : Checked terminal [false,false,true,false,true,true,false,false,true,false] := .branch branch67 branch68
private theorem branch65 : Checked terminal [false,false,true,false,true,true,false,false,true] := .branch branch66 branch69
private theorem branch59 : Checked terminal [false,false,true,false,true,true,false,false] := .branch branch60 branch65
private theorem branch73 : Checked terminal [false,false,true,false,true,true,false,true,true,false] := .branch branch74 branch75
private theorem branch72 : Checked terminal [false,false,true,false,true,true,false,true,true] := .branch branch73 branch76
private theorem branch70 : Checked terminal [false,false,true,false,true,true,false,true] := .branch branch71 branch72
private theorem branch58 : Checked terminal [false,false,true,false,true,true,false] := .branch branch59 branch70
private theorem branch79 : Checked terminal [false,false,true,false,true,true,true,false,false] := .branch branch80 branch81
private theorem branch78 : Checked terminal [false,false,true,false,true,true,true,false] := .branch branch79 branch82
private theorem branch77 : Checked terminal [false,false,true,false,true,true,true] := .branch branch78 branch83
private theorem branch57 : Checked terminal [false,false,true,false,true,true] := .branch branch58 branch77
private theorem branch45 : Checked terminal [false,false,true,false,true] := .branch branch46 branch57
private theorem branch1 : Checked terminal [false,false,true,false] := .branch branch2 branch45
private theorem branch92 : Checked terminal [false,false,true,true,false,false,false,true,true,false] := .branch branch93 branch94
private theorem branch91 : Checked terminal [false,false,true,true,false,false,false,true,true] := .branch branch92 branch95
private theorem branch89 : Checked terminal [false,false,true,true,false,false,false,true] := .branch branch90 branch91
private theorem branch87 : Checked terminal [false,false,true,true,false,false,false] := .branch branch88 branch89
private theorem branch100 : Checked terminal [false,false,true,true,false,false,true,false,false,true] := .branch branch101 branch102
private theorem branch98 : Checked terminal [false,false,true,true,false,false,true,false,false] := .branch branch99 branch100
private theorem branch97 : Checked terminal [false,false,true,true,false,false,true,false] := .branch branch98 branch103
private theorem branch106 : Checked terminal [false,false,true,true,false,false,true,true,false,false] := .branch branch107 branch108
private theorem branch109 : Checked terminal [false,false,true,true,false,false,true,true,false,true] := .branch branch110 branch111
private theorem branch105 : Checked terminal [false,false,true,true,false,false,true,true,false] := .branch branch106 branch109
private theorem branch104 : Checked terminal [false,false,true,true,false,false,true,true] := .branch branch105 branch112
private theorem branch96 : Checked terminal [false,false,true,true,false,false,true] := .branch branch97 branch104
private theorem branch86 : Checked terminal [false,false,true,true,false,false] := .branch branch87 branch96
private theorem branch119 : Checked terminal [false,false,true,true,false,true,false,false,true,true] := .branch branch120 branch121
private theorem branch117 : Checked terminal [false,false,true,true,false,true,false,false,true] := .branch branch118 branch119
private theorem branch115 : Checked terminal [false,false,true,true,false,true,false,false] := .branch branch116 branch117
private theorem branch123 : Checked terminal [false,false,true,true,false,true,false,true,false] := .branch branch124 branch125
private theorem branch122 : Checked terminal [false,false,true,true,false,true,false,true] := .branch branch123 branch126
private theorem branch114 : Checked terminal [false,false,true,true,false,true,false] := .branch branch115 branch122
private theorem branch129 : Checked terminal [false,false,true,true,false,true,true,false,false] := .branch branch130 branch131
private theorem branch132 : Checked terminal [false,false,true,true,false,true,true,false,true] := .branch branch133 branch134
private theorem branch128 : Checked terminal [false,false,true,true,false,true,true,false] := .branch branch129 branch132
private theorem branch127 : Checked terminal [false,false,true,true,false,true,true] := .branch branch128 branch135
private theorem branch113 : Checked terminal [false,false,true,true,false,true] := .branch branch114 branch127
private theorem branch85 : Checked terminal [false,false,true,true,false] := .branch branch86 branch113
private theorem branch141 : Checked terminal [false,false,true,true,true,false,false,false,true] := .branch branch142 branch143
private theorem branch139 : Checked terminal [false,false,true,true,true,false,false,false] := .branch branch140 branch141
private theorem branch145 : Checked terminal [false,false,true,true,true,false,false,true,false] := .branch branch146 branch147
private theorem branch148 : Checked terminal [false,false,true,true,true,false,false,true,true] := .branch branch149 branch150
private theorem branch144 : Checked terminal [false,false,true,true,true,false,false,true] := .branch branch145 branch148
private theorem branch138 : Checked terminal [false,false,true,true,true,false,false] := .branch branch139 branch144
private theorem branch153 : Checked terminal [false,false,true,true,true,false,true,false,false] := .branch branch154 branch155
private theorem branch152 : Checked terminal [false,false,true,true,true,false,true,false] := .branch branch153 branch156
private theorem branch151 : Checked terminal [false,false,true,true,true,false,true] := .branch branch152 branch157
private theorem branch137 : Checked terminal [false,false,true,true,true,false] := .branch branch138 branch151
private theorem branch136 : Checked terminal [false,false,true,true,true] := .branch branch137 branch158
private theorem branch84 : Checked terminal [false,false,true,true] := .branch branch85 branch136
private theorem branch0 : Checked terminal [false,false,true] := .branch branch1 branch84
theorem no001 : No001 := branch0

end TwentyTwo.Triple.Cert
