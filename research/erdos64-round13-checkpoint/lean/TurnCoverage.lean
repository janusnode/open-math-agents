import TurnGroup0
import TurnGroup1
import TurnGroup2
import TurnGroup3
import TurnGroup4
import TurnGroup5
import TurnGroup6
import TurnGroup7
import TurnGroup8
import TurnGroup9
import TurnGroup10
import TurnGroup11
import TurnGroup12
import TurnGroup13
import TurnGroup14
import TurnGroup15
import TurnGroup16
import TurnGroup17
import TurnGroup18
import TurnGroup19
import TurnGroup20
import TurnGroup21
import TurnGroup22
import TurnGroup23
import TurnGroup24
import TurnGroup25
import TurnGroup26
import TurnGroup27
import TurnGroup28
import TurnGroup29
import TurnGroup30
import TurnGroup31
import TurnGroup32
import TurnGroup33
import TurnGroup34
import TurnGroup35
import TurnGroup36
import TurnGroup37
import TurnGroup38
import TurnGroup39
import TurnGroup40
import TurnGroup41
import TurnGroup42
import TurnGroup43
import TurnGroup44
import TurnGroup45
import TurnGroup46
import TurnGroup47
import TurnGroup48
import TurnGroup49
import TurnGroup50
import TurnGroup51
import TurnGroup52
import TurnGroup53
import TurnGroup54
import TurnGroup55
import TurnGroup56
import TurnGroup57
import TurnGroup58
import TurnGroup59
import TurnGroup60
import TurnGroup61
import TurnGroup62
import TurnGroup63
import TurnGroup64
import TurnGroup65
import TurnGroup66
namespace TwentyTwo.Dial.Turn
private theorem inner0 : Covered [false,false,false,false,false,false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false,false,true]) (by decide) sub1 sub2

private theorem inner1 : Covered [false,false,false,false,false,false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false,false]) (by decide) sub0 inner0

private theorem inner2 : Covered [false,false,false,false,false,false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false,true,false]) (by decide) sub3 sub4

private theorem inner3 : Covered [false,false,false,false,false,false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false,true,true]) (by decide) sub5 sub6

private theorem inner4 : Covered [false,false,false,false,false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false,true]) (by decide) inner2 inner3

private theorem inner5 : Covered [false,false,false,false,false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,false]) (by decide) inner1 inner4

private theorem inner6 : Covered [false,false,false,false,false,false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,false,false]) (by decide) sub7 sub8

private theorem inner7 : Covered [false,false,false,false,false,false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,false,true]) (by decide) sub9 sub10

private theorem inner8 : Covered [false,false,false,false,false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,false]) (by decide) inner6 inner7

private theorem inner9 : Covered [false,false,false,false,false,false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,true,false]) (by decide) sub11 sub12

private theorem inner10 : Covered [false,false,false,false,false,false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,true,true]) (by decide) sub13 sub14

private theorem inner11 : Covered [false,false,false,false,false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true,true]) (by decide) inner9 inner10

private theorem inner12 : Covered [false,false,false,false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,false,true]) (by decide) inner8 inner11

private theorem inner13 : Covered [false,false,false,false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,false]) (by decide) inner5 inner12

private theorem inner14 : Covered [false,false,false,false,false,false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false,false,true]) (by decide) sub16 sub17

private theorem inner15 : Covered [false,false,false,false,false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false,false]) (by decide) sub15 inner14

private theorem inner16 : Covered [false,false,false,false,false,false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false,true,false]) (by decide) sub18 sub19

private theorem inner17 : Covered [false,false,false,false,false,false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false,true,true]) (by decide) sub20 sub21

private theorem inner18 : Covered [false,false,false,false,false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false,true]) (by decide) inner16 inner17

private theorem inner19 : Covered [false,false,false,false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,false]) (by decide) inner15 inner18

private theorem inner20 : Covered [false,false,false,false,false,false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true,false,false]) (by decide) sub22 sub23

private theorem inner21 : Covered [false,false,false,false,false,false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true,false,true]) (by decide) sub24 sub25

private theorem inner22 : Covered [false,false,false,false,false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true,false]) (by decide) inner20 inner21

private theorem inner23 : Covered [false,false,false,false,false,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true,true,false]) (by decide) sub26 sub27

private theorem inner24 : Covered [false,false,false,false,false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true,true]) (by decide) inner23 sub28

private theorem inner25 : Covered [false,false,false,false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true,true]) (by decide) inner22 inner24

private theorem inner26 : Covered [false,false,false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,false,true]) (by decide) inner19 inner25

private theorem inner27 : Covered [false,false,false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false,false]) (by decide) inner13 inner26

private theorem inner28 : Covered [false,false,false,false,false,false,false,true,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false,true,false,false,false]) (by decide) sub29 sub30

private theorem inner29 : Covered [false,false,false,false,false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,true,false,false,true]) (by decide) sub31 sub32

private theorem inner30 : Covered [false,false,false,false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,false,false,false,true,false,false]) (by decide) inner28 inner29

private theorem inner31 : Covered [false,false,false,false,false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,true,false,true,false]) (by decide) sub33 sub34

private theorem inner32 : Covered [false,false,false,false,false,false,false,true,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,false,true,false,true,true,true]) (by decide) sub36 sub37

private theorem inner33 : Covered [false,false,false,false,false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,true,false,true,true]) (by decide) sub35 inner32

private theorem inner34 : Covered [false,false,false,false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,true,false,true]) (by decide) inner31 inner33

private theorem inner35 : Covered [false,false,false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,false,true,false]) (by decide) inner30 inner34

private theorem inner36 : Covered [false,false,false,false,false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,false,false,false,false,true,true,false,false]) (by decide) sub38 sub39

private theorem inner37 : Covered [false,false,false,false,false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,true,true,false,true]) (by decide) sub40 sub41

private theorem inner38 : Covered [false,false,false,false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,true,true,false]) (by decide) inner36 inner37

private theorem inner39 : Covered [false,false,false,false,false,false,false,true,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,false,true,true,true,false,true]) (by decide) sub43 sub44

private theorem inner40 : Covered [false,false,false,false,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,true,true,true,false]) (by decide) sub42 inner39

private theorem inner41 : Covered [false,false,false,false,false,false,false,true,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,false,true,true,true,true,false]) (by decide) sub45 sub46

private theorem inner42 : Covered [false,false,false,false,false,false,false,true,true,true,true] :=
  join (s:=[false,false,false,false,false,false,false,true,true,true,true]) (by decide) inner41 sub47

private theorem inner43 : Covered [false,false,false,false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,false,true,true,true]) (by decide) inner40 inner42

private theorem inner44 : Covered [false,false,false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,false,true,true]) (by decide) inner38 inner43

private theorem inner45 : Covered [false,false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,false,true]) (by decide) inner35 inner44

private theorem inner46 : Covered [false,false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,false]) (by decide) inner27 inner45

private theorem inner47 : Covered [false,false,false,false,false,false,true,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false,true,false,false,false,false]) (by decide) sub48 sub49

private theorem inner48 : Covered [false,false,false,false,false,false,true,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,false,false,false,true,true]) (by decide) sub51 sub52

private theorem inner49 : Covered [false,false,false,false,false,false,true,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,true,false,false,false,true]) (by decide) sub50 inner48

private theorem inner50 : Covered [false,false,false,false,false,false,true,false,false,false] :=
  join (s:=[false,false,false,false,false,false,true,false,false,false]) (by decide) inner47 inner49

private theorem inner51 : Covered [false,false,false,false,false,false,true,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,true,false,false,true,false]) (by decide) sub53 sub54

private theorem inner52 : Covered [false,false,false,false,false,false,true,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,false,false,true,true]) (by decide) sub55 sub56

private theorem inner53 : Covered [false,false,false,false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,false,true,false,false,true]) (by decide) inner51 inner52

private theorem inner54 : Covered [false,false,false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,false,false,true,false,false]) (by decide) inner50 inner53

private theorem inner55 : Covered [false,false,false,false,false,false,true,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true,false,false,true]) (by decide) sub58 sub59

private theorem inner56 : Covered [false,false,false,false,false,false,true,false,true,false,false] :=
  join (s:=[false,false,false,false,false,false,true,false,true,false,false]) (by decide) sub57 inner55

private theorem inner57 : Covered [false,false,false,false,false,false,true,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true,false,true,true]) (by decide) sub61 sub62

private theorem inner58 : Covered [false,false,false,false,false,false,true,false,true,false,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true,false,true]) (by decide) sub60 inner57

private theorem inner59 : Covered [false,false,false,false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,false,false,true,false,true,false]) (by decide) inner56 inner58

private theorem inner60 : Covered [false,false,false,false,false,false,true,false,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,false,true,true,false]) (by decide) sub63 sub64

private theorem inner61 : Covered [false,false,false,false,false,false,true,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,false,true,true,true,false]) (by decide) sub65 sub66

private theorem inner62 : Covered [false,false,false,false,false,false,true,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true,true,true]) (by decide) inner61 sub67

private theorem inner63 : Covered [false,false,false,false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true,true]) (by decide) inner60 inner62

private theorem inner64 : Covered [false,false,false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,false,true,false,true]) (by decide) inner59 inner63

private theorem inner65 : Covered [false,false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,true,false]) (by decide) inner54 inner64

private theorem inner66 : Covered [false,false,false,false,false,false,true,true,false,false,false] :=
  join (s:=[false,false,false,false,false,false,true,true,false,false,false]) (by decide) sub68 sub69

private theorem inner67 : Covered [false,false,false,false,false,false,true,true,false,false,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,false,false,true,false]) (by decide) sub70 sub71

private theorem inner68 : Covered [false,false,false,false,false,false,true,true,false,false,true] :=
  join (s:=[false,false,false,false,false,false,true,true,false,false,true]) (by decide) inner67 sub72

private theorem inner69 : Covered [false,false,false,false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,false,false,false,true,true,false,false]) (by decide) inner66 inner68

private theorem inner70 : Covered [false,false,false,false,false,false,true,true,false,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,false,true,false]) (by decide) sub73 sub74

private theorem inner71 : Covered [false,false,false,false,false,false,true,true,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,true,false,true,true]) (by decide) sub75 sub76

private theorem inner72 : Covered [false,false,false,false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,true,true,false,true]) (by decide) inner70 inner71

private theorem inner73 : Covered [false,false,false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,false]) (by decide) inner69 inner72

private theorem inner74 : Covered [false,false,false,false,false,false,true,true,true,false,false] :=
  join (s:=[false,false,false,false,false,false,true,true,true,false,false]) (by decide) sub77 sub78

private theorem inner75 : Covered [false,false,false,false,false,false,true,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,true,true,true,false,true]) (by decide) sub79 sub80

private theorem inner76 : Covered [false,false,false,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,true,false]) (by decide) inner74 inner75

private theorem inner77 : Covered [false,false,false,false,false,false,true,true,true,true,false,false] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true,false,false]) (by decide) sub81 sub82

private theorem inner78 : Covered [false,false,false,false,false,false,true,true,true,true,false,true] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true,false,true]) (by decide) sub83 sub84

private theorem inner79 : Covered [false,false,false,false,false,false,true,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true,false]) (by decide) inner77 inner78

private theorem inner80 : Covered [false,false,false,false,false,false,true,true,true,true,true,false] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true,true,false]) (by decide) sub85 sub86

private theorem inner81 : Covered [false,false,false,false,false,false,true,true,true,true,true] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true,true]) (by decide) inner80 sub87

private theorem inner82 : Covered [false,false,false,false,false,false,true,true,true,true] :=
  join (s:=[false,false,false,false,false,false,true,true,true,true]) (by decide) inner79 inner81

private theorem inner83 : Covered [false,false,false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,false,true,true,true]) (by decide) inner76 inner82

private theorem inner84 : Covered [false,false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,false,true,true]) (by decide) inner73 inner83

private theorem inner85 : Covered [false,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,false,true]) (by decide) inner65 inner84

private theorem inner86 : Covered [false,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,false]) (by decide) inner46 inner85

private theorem inner87 : Covered [false,false,false,false,false,true,false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,true,false,false,false,false,false,true]) (by decide) sub89 sub90

private theorem inner88 : Covered [false,false,false,false,false,true,false,false,false,false,false] :=
  join (s:=[false,false,false,false,false,true,false,false,false,false,false]) (by decide) sub88 inner87

private theorem inner89 : Covered [false,false,false,false,false,true,false,false,false,false] :=
  join (s:=[false,false,false,false,false,true,false,false,false,false]) (by decide) inner88 sub91

private theorem inner90 : Covered [false,false,false,false,false,true,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,true,false,false,false,true,true]) (by decide) sub93 sub94

private theorem inner91 : Covered [false,false,false,false,false,true,false,false,false,true] :=
  join (s:=[false,false,false,false,false,true,false,false,false,true]) (by decide) sub92 inner90

private theorem inner92 : Covered [false,false,false,false,false,true,false,false,false] :=
  join (s:=[false,false,false,false,false,true,false,false,false]) (by decide) inner89 inner91

private theorem inner93 : Covered [false,false,false,false,false,true,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,true,false,false,true,false,true]) (by decide) sub96 sub97

private theorem inner94 : Covered [false,false,false,false,false,true,false,false,true,false] :=
  join (s:=[false,false,false,false,false,true,false,false,true,false]) (by decide) sub95 inner93

private theorem inner95 : Covered [false,false,false,false,false,true,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,true,false,false,true,true,false]) (by decide) sub98 sub99

private theorem inner96 : Covered [false,false,false,false,false,true,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,true,false,false,true,true,true]) (by decide) sub100 sub101

private theorem inner97 : Covered [false,false,false,false,false,true,false,false,true,true] :=
  join (s:=[false,false,false,false,false,true,false,false,true,true]) (by decide) inner95 inner96

private theorem inner98 : Covered [false,false,false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,true,false,false,true]) (by decide) inner94 inner97

private theorem inner99 : Covered [false,false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,false,true,false,false]) (by decide) inner92 inner98

private theorem inner100 : Covered [false,false,false,false,false,true,false,true,false,false,false] :=
  join (s:=[false,false,false,false,false,true,false,true,false,false,false]) (by decide) sub102 sub103

private theorem inner101 : Covered [false,false,false,false,false,true,false,true,false,false,true] :=
  join (s:=[false,false,false,false,false,true,false,true,false,false,true]) (by decide) sub104 sub105

private theorem inner102 : Covered [false,false,false,false,false,true,false,true,false,false] :=
  join (s:=[false,false,false,false,false,true,false,true,false,false]) (by decide) inner100 inner101

private theorem inner103 : Covered [false,false,false,false,false,true,false,true,false,true,true,false] :=
  join (s:=[false,false,false,false,false,true,false,true,false,true,true,false]) (by decide) sub107 sub108

private theorem inner104 : Covered [false,false,false,false,false,true,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,true,false,true,false,true,true]) (by decide) inner103 sub109

private theorem inner105 : Covered [false,false,false,false,false,true,false,true,false,true] :=
  join (s:=[false,false,false,false,false,true,false,true,false,true]) (by decide) sub106 inner104

private theorem inner106 : Covered [false,false,false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,false,true,false,true,false]) (by decide) inner102 inner105

private theorem inner107 : Covered [false,false,false,false,false,true,false,true,true,false,false] :=
  join (s:=[false,false,false,false,false,true,false,true,true,false,false]) (by decide) sub110 sub111

private theorem inner108 : Covered [false,false,false,false,false,true,false,true,true,false,true] :=
  join (s:=[false,false,false,false,false,true,false,true,true,false,true]) (by decide) sub112 sub113

private theorem inner109 : Covered [false,false,false,false,false,true,false,true,true,false] :=
  join (s:=[false,false,false,false,false,true,false,true,true,false]) (by decide) inner107 inner108

private theorem inner110 : Covered [false,false,false,false,false,true,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,true,false,true,true,true,false]) (by decide) sub114 sub115

private theorem inner111 : Covered [false,false,false,false,false,true,false,true,true,true,true,false] :=
  join (s:=[false,false,false,false,false,true,false,true,true,true,true,false]) (by decide) sub116 sub117

private theorem inner112 : Covered [false,false,false,false,false,true,false,true,true,true,true] :=
  join (s:=[false,false,false,false,false,true,false,true,true,true,true]) (by decide) inner111 sub118

private theorem inner113 : Covered [false,false,false,false,false,true,false,true,true,true] :=
  join (s:=[false,false,false,false,false,true,false,true,true,true]) (by decide) inner110 inner112

private theorem inner114 : Covered [false,false,false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,false,true,false,true,true]) (by decide) inner109 inner113

private theorem inner115 : Covered [false,false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,false,true,false,true]) (by decide) inner106 inner114

private theorem inner116 : Covered [false,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,false,true,false]) (by decide) inner99 inner115

private theorem inner117 : Covered [false,false,false,false,false,true,true,false,false,false,true] :=
  join (s:=[false,false,false,false,false,true,true,false,false,false,true]) (by decide) sub120 sub121

private theorem inner118 : Covered [false,false,false,false,false,true,true,false,false,false] :=
  join (s:=[false,false,false,false,false,true,true,false,false,false]) (by decide) sub119 inner117

private theorem inner119 : Covered [false,false,false,false,false,true,true,false,false,true,false] :=
  join (s:=[false,false,false,false,false,true,true,false,false,true,false]) (by decide) sub122 sub123

private theorem inner120 : Covered [false,false,false,false,false,true,true,false,false,true,true] :=
  join (s:=[false,false,false,false,false,true,true,false,false,true,true]) (by decide) sub124 sub125

private theorem inner121 : Covered [false,false,false,false,false,true,true,false,false,true] :=
  join (s:=[false,false,false,false,false,true,true,false,false,true]) (by decide) inner119 inner120

private theorem inner122 : Covered [false,false,false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,false,false,true,true,false,false]) (by decide) inner118 inner121

private theorem inner123 : Covered [false,false,false,false,false,true,true,false,true,false,false] :=
  join (s:=[false,false,false,false,false,true,true,false,true,false,false]) (by decide) sub126 sub127

private theorem inner124 : Covered [false,false,false,false,false,true,true,false,true,false,true] :=
  join (s:=[false,false,false,false,false,true,true,false,true,false,true]) (by decide) sub128 sub129

private theorem inner125 : Covered [false,false,false,false,false,true,true,false,true,false] :=
  join (s:=[false,false,false,false,false,true,true,false,true,false]) (by decide) inner123 inner124

private theorem inner126 : Covered [false,false,false,false,false,true,true,false,true,true,false] :=
  join (s:=[false,false,false,false,false,true,true,false,true,true,false]) (by decide) sub130 sub131

private theorem inner127 : Covered [false,false,false,false,false,true,true,false,true,true] :=
  join (s:=[false,false,false,false,false,true,true,false,true,true]) (by decide) inner126 sub132

private theorem inner128 : Covered [false,false,false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,false,true,true,false,true]) (by decide) inner125 inner127

private theorem inner129 : Covered [false,false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,false,true,true,false]) (by decide) inner122 inner128

private theorem inner130 : Covered [false,false,false,false,false,true,true,true,false,false,true] :=
  join (s:=[false,false,false,false,false,true,true,true,false,false,true]) (by decide) sub134 sub135

private theorem inner131 : Covered [false,false,false,false,false,true,true,true,false,false] :=
  join (s:=[false,false,false,false,false,true,true,true,false,false]) (by decide) sub133 inner130

private theorem inner132 : Covered [false,false,false,false,false,true,true,true,false,true,false] :=
  join (s:=[false,false,false,false,false,true,true,true,false,true,false]) (by decide) sub136 sub137

private theorem inner133 : Covered [false,false,false,false,false,true,true,true,false,true,true] :=
  join (s:=[false,false,false,false,false,true,true,true,false,true,true]) (by decide) sub138 sub139

private theorem inner134 : Covered [false,false,false,false,false,true,true,true,false,true] :=
  join (s:=[false,false,false,false,false,true,true,true,false,true]) (by decide) inner132 inner133

private theorem inner135 : Covered [false,false,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,false,true,true,true,false]) (by decide) inner131 inner134

private theorem inner136 : Covered [false,false,false,false,false,true,true,true,true,false,false,true] :=
  join (s:=[false,false,false,false,false,true,true,true,true,false,false,true]) (by decide) sub141 sub142

private theorem inner137 : Covered [false,false,false,false,false,true,true,true,true,false,false] :=
  join (s:=[false,false,false,false,false,true,true,true,true,false,false]) (by decide) sub140 inner136

private theorem inner138 : Covered [false,false,false,false,false,true,true,true,true,false,true,false] :=
  join (s:=[false,false,false,false,false,true,true,true,true,false,true,false]) (by decide) sub143 sub144

private theorem inner139 : Covered [false,false,false,false,false,true,true,true,true,false,true] :=
  join (s:=[false,false,false,false,false,true,true,true,true,false,true]) (by decide) inner138 sub145

private theorem inner140 : Covered [false,false,false,false,false,true,true,true,true,false] :=
  join (s:=[false,false,false,false,false,true,true,true,true,false]) (by decide) inner137 inner139

private theorem inner141 : Covered [false,false,false,false,false,true,true,true,true] :=
  join (s:=[false,false,false,false,false,true,true,true,true]) (by decide) inner140 sub146

private theorem inner142 : Covered [false,false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,false,true,true,true]) (by decide) inner135 inner141

private theorem inner143 : Covered [false,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,false,true,true]) (by decide) inner129 inner142

private theorem inner144 : Covered [false,false,false,false,false,true] :=
  join (s:=[false,false,false,false,false,true]) (by decide) inner116 inner143

private theorem inner145 : Covered [false,false,false,false,false] :=
  join (s:=[false,false,false,false,false]) (by decide) inner86 inner144

private theorem inner146 : Covered [false,false,false,false,true,false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,true,false,false,false,false,true,false]) (by decide) sub148 sub149

private theorem inner147 : Covered [false,false,false,false,true,false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,true,false,false,false,false,true,true]) (by decide) sub150 sub151

private theorem inner148 : Covered [false,false,false,false,true,false,false,false,false,true] :=
  join (s:=[false,false,false,false,true,false,false,false,false,true]) (by decide) inner146 inner147

private theorem inner149 : Covered [false,false,false,false,true,false,false,false,false] :=
  join (s:=[false,false,false,false,true,false,false,false,false]) (by decide) sub147 inner148

private theorem inner150 : Covered [false,false,false,false,true,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,true,false,false,false,true,false,false]) (by decide) sub152 sub153

private theorem inner151 : Covered [false,false,false,false,true,false,false,false,true,false] :=
  join (s:=[false,false,false,false,true,false,false,false,true,false]) (by decide) inner150 sub154

private theorem inner152 : Covered [false,false,false,false,true,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,true,false,false,false,true,true,false]) (by decide) sub155 sub156

private theorem inner153 : Covered [false,false,false,false,true,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,true,false,false,false,true,true,true]) (by decide) sub157 sub158

private theorem inner154 : Covered [false,false,false,false,true,false,false,false,true,true] :=
  join (s:=[false,false,false,false,true,false,false,false,true,true]) (by decide) inner152 inner153

private theorem inner155 : Covered [false,false,false,false,true,false,false,false,true] :=
  join (s:=[false,false,false,false,true,false,false,false,true]) (by decide) inner151 inner154

private theorem inner156 : Covered [false,false,false,false,true,false,false,false] :=
  join (s:=[false,false,false,false,true,false,false,false]) (by decide) inner149 inner155

private theorem inner157 : Covered [false,false,false,false,true,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,true,false,false,true,false,false,true]) (by decide) sub160 sub161

private theorem inner158 : Covered [false,false,false,false,true,false,false,true,false,false] :=
  join (s:=[false,false,false,false,true,false,false,true,false,false]) (by decide) sub159 inner157

private theorem inner159 : Covered [false,false,false,false,true,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,true,false,false,true,false,true,false]) (by decide) sub162 sub163

private theorem inner160 : Covered [false,false,false,false,true,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,true,false,false,true,false,true,true]) (by decide) sub164 sub165

private theorem inner161 : Covered [false,false,false,false,true,false,false,true,false,true] :=
  join (s:=[false,false,false,false,true,false,false,true,false,true]) (by decide) inner159 inner160

private theorem inner162 : Covered [false,false,false,false,true,false,false,true,false] :=
  join (s:=[false,false,false,false,true,false,false,true,false]) (by decide) inner158 inner161

private theorem inner163 : Covered [false,false,false,false,true,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,true,false,false,true,true,false,true]) (by decide) sub167 sub168

private theorem inner164 : Covered [false,false,false,false,true,false,false,true,true,false] :=
  join (s:=[false,false,false,false,true,false,false,true,true,false]) (by decide) sub166 inner163

private theorem inner165 : Covered [false,false,false,false,true,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,true,false,false,true,true,true,false]) (by decide) sub169 sub170

private theorem inner166 : Covered [false,false,false,false,true,false,false,true,true,true] :=
  join (s:=[false,false,false,false,true,false,false,true,true,true]) (by decide) inner165 sub171

private theorem inner167 : Covered [false,false,false,false,true,false,false,true,true] :=
  join (s:=[false,false,false,false,true,false,false,true,true]) (by decide) inner164 inner166

private theorem inner168 : Covered [false,false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,false,true,false,false,true]) (by decide) inner162 inner167

private theorem inner169 : Covered [false,false,false,false,true,false,false] :=
  join (s:=[false,false,false,false,true,false,false]) (by decide) inner156 inner168

private theorem inner170 : Covered [false,false,false,false,true,false,true,false,false,false,true] :=
  join (s:=[false,false,false,false,true,false,true,false,false,false,true]) (by decide) sub173 sub174

private theorem inner171 : Covered [false,false,false,false,true,false,true,false,false,false] :=
  join (s:=[false,false,false,false,true,false,true,false,false,false]) (by decide) sub172 inner170

private theorem inner172 : Covered [false,false,false,false,true,false,true,false,false,true,true] :=
  join (s:=[false,false,false,false,true,false,true,false,false,true,true]) (by decide) sub176 sub177

private theorem inner173 : Covered [false,false,false,false,true,false,true,false,false,true] :=
  join (s:=[false,false,false,false,true,false,true,false,false,true]) (by decide) sub175 inner172

private theorem inner174 : Covered [false,false,false,false,true,false,true,false,false] :=
  join (s:=[false,false,false,false,true,false,true,false,false]) (by decide) inner171 inner173

private theorem inner175 : Covered [false,false,false,false,true,false,true,false,true,true,false] :=
  join (s:=[false,false,false,false,true,false,true,false,true,true,false]) (by decide) sub179 sub180

private theorem inner176 : Covered [false,false,false,false,true,false,true,false,true,true,true] :=
  join (s:=[false,false,false,false,true,false,true,false,true,true,true]) (by decide) sub181 sub182

private theorem inner177 : Covered [false,false,false,false,true,false,true,false,true,true] :=
  join (s:=[false,false,false,false,true,false,true,false,true,true]) (by decide) inner175 inner176

private theorem inner178 : Covered [false,false,false,false,true,false,true,false,true] :=
  join (s:=[false,false,false,false,true,false,true,false,true]) (by decide) sub178 inner177

private theorem inner179 : Covered [false,false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,false,true,false,true,false]) (by decide) inner174 inner178

private theorem inner180 : Covered [false,false,false,false,true,false,true,true,false,false] :=
  join (s:=[false,false,false,false,true,false,true,true,false,false]) (by decide) sub183 sub184

private theorem inner181 : Covered [false,false,false,false,true,false,true,true,false,true,false] :=
  join (s:=[false,false,false,false,true,false,true,true,false,true,false]) (by decide) sub185 sub186

private theorem inner182 : Covered [false,false,false,false,true,false,true,true,false,true] :=
  join (s:=[false,false,false,false,true,false,true,true,false,true]) (by decide) inner181 sub187

private theorem inner183 : Covered [false,false,false,false,true,false,true,true,false] :=
  join (s:=[false,false,false,false,true,false,true,true,false]) (by decide) inner180 inner182

private theorem inner184 : Covered [false,false,false,false,true,false,true,true,true,false,false] :=
  join (s:=[false,false,false,false,true,false,true,true,true,false,false]) (by decide) sub188 sub189

private theorem inner185 : Covered [false,false,false,false,true,false,true,true,true,false,true] :=
  join (s:=[false,false,false,false,true,false,true,true,true,false,true]) (by decide) sub190 sub191

private theorem inner186 : Covered [false,false,false,false,true,false,true,true,true,false] :=
  join (s:=[false,false,false,false,true,false,true,true,true,false]) (by decide) inner184 inner185

private theorem inner187 : Covered [false,false,false,false,true,false,true,true,true] :=
  join (s:=[false,false,false,false,true,false,true,true,true]) (by decide) inner186 sub192

private theorem inner188 : Covered [false,false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,false,true,false,true,true]) (by decide) inner183 inner187

private theorem inner189 : Covered [false,false,false,false,true,false,true] :=
  join (s:=[false,false,false,false,true,false,true]) (by decide) inner179 inner188

private theorem inner190 : Covered [false,false,false,false,true,false] :=
  join (s:=[false,false,false,false,true,false]) (by decide) inner169 inner189

private theorem inner191 : Covered [false,false,false,false,true,true,false,false,false,true,false] :=
  join (s:=[false,false,false,false,true,true,false,false,false,true,false]) (by decide) sub194 sub195

private theorem inner192 : Covered [false,false,false,false,true,true,false,false,false,true] :=
  join (s:=[false,false,false,false,true,true,false,false,false,true]) (by decide) inner191 sub196

private theorem inner193 : Covered [false,false,false,false,true,true,false,false,false] :=
  join (s:=[false,false,false,false,true,true,false,false,false]) (by decide) sub193 inner192

private theorem inner194 : Covered [false,false,false,false,true,true,false,false,true,false] :=
  join (s:=[false,false,false,false,true,true,false,false,true,false]) (by decide) sub197 sub198

private theorem inner195 : Covered [false,false,false,false,true,true,false,false,true,true] :=
  join (s:=[false,false,false,false,true,true,false,false,true,true]) (by decide) sub199 sub200

private theorem inner196 : Covered [false,false,false,false,true,true,false,false,true] :=
  join (s:=[false,false,false,false,true,true,false,false,true]) (by decide) inner194 inner195

private theorem inner197 : Covered [false,false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,false,true,true,false,false]) (by decide) inner193 inner196

private theorem inner198 : Covered [false,false,false,false,true,true,false,true,false,false] :=
  join (s:=[false,false,false,false,true,true,false,true,false,false]) (by decide) sub201 sub202

private theorem inner199 : Covered [false,false,false,false,true,true,false,true,false,true] :=
  join (s:=[false,false,false,false,true,true,false,true,false,true]) (by decide) sub203 sub204

private theorem inner200 : Covered [false,false,false,false,true,true,false,true,false] :=
  join (s:=[false,false,false,false,true,true,false,true,false]) (by decide) inner198 inner199

private theorem inner201 : Covered [false,false,false,false,true,true,false,true,true,false] :=
  join (s:=[false,false,false,false,true,true,false,true,true,false]) (by decide) sub205 sub206

private theorem inner202 : Covered [false,false,false,false,true,true,false,true,true,true] :=
  join (s:=[false,false,false,false,true,true,false,true,true,true]) (by decide) sub207 sub208

private theorem inner203 : Covered [false,false,false,false,true,true,false,true,true] :=
  join (s:=[false,false,false,false,true,true,false,true,true]) (by decide) inner201 inner202

private theorem inner204 : Covered [false,false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,false,true,true,false,true]) (by decide) inner200 inner203

private theorem inner205 : Covered [false,false,false,false,true,true,false] :=
  join (s:=[false,false,false,false,true,true,false]) (by decide) inner197 inner204

private theorem inner206 : Covered [false,false,false,false,true,true,true,false,false,true] :=
  join (s:=[false,false,false,false,true,true,true,false,false,true]) (by decide) sub210 sub211

private theorem inner207 : Covered [false,false,false,false,true,true,true,false,false] :=
  join (s:=[false,false,false,false,true,true,true,false,false]) (by decide) sub209 inner206

private theorem inner208 : Covered [false,false,false,false,true,true,true,false,true,false] :=
  join (s:=[false,false,false,false,true,true,true,false,true,false]) (by decide) sub212 sub213

private theorem inner209 : Covered [false,false,false,false,true,true,true,false,true,true,false] :=
  join (s:=[false,false,false,false,true,true,true,false,true,true,false]) (by decide) sub214 sub215

private theorem inner210 : Covered [false,false,false,false,true,true,true,false,true,true] :=
  join (s:=[false,false,false,false,true,true,true,false,true,true]) (by decide) inner209 sub216

private theorem inner211 : Covered [false,false,false,false,true,true,true,false,true] :=
  join (s:=[false,false,false,false,true,true,true,false,true]) (by decide) inner208 inner210

private theorem inner212 : Covered [false,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,false,true,true,true,false]) (by decide) inner207 inner211

private theorem inner213 : Covered [false,false,false,false,true,true,true] :=
  join (s:=[false,false,false,false,true,true,true]) (by decide) inner212 sub217

private theorem inner214 : Covered [false,false,false,false,true,true] :=
  join (s:=[false,false,false,false,true,true]) (by decide) inner205 inner213

private theorem inner215 : Covered [false,false,false,false,true] :=
  join (s:=[false,false,false,false,true]) (by decide) inner190 inner214

private theorem inner216 : Covered [false,false,false,false] :=
  join (s:=[false,false,false,false]) (by decide) inner145 inner215

private theorem inner217 : Covered [false,false,false,true,false,false,false,true,false,false] :=
  join (s:=[false,false,false,true,false,false,false,true,false,false]) (by decide) sub219 sub220

private theorem inner218 : Covered [false,false,false,true,false,false,false,true,false,true] :=
  join (s:=[false,false,false,true,false,false,false,true,false,true]) (by decide) sub221 sub222

private theorem inner219 : Covered [false,false,false,true,false,false,false,true,false] :=
  join (s:=[false,false,false,true,false,false,false,true,false]) (by decide) inner217 inner218

private theorem inner220 : Covered [false,false,false,true,false,false,false,true,true,false] :=
  join (s:=[false,false,false,true,false,false,false,true,true,false]) (by decide) sub223 sub224

private theorem inner221 : Covered [false,false,false,true,false,false,false,true,true,true,false] :=
  join (s:=[false,false,false,true,false,false,false,true,true,true,false]) (by decide) sub225 sub226

private theorem inner222 : Covered [false,false,false,true,false,false,false,true,true,true] :=
  join (s:=[false,false,false,true,false,false,false,true,true,true]) (by decide) inner221 sub227

private theorem inner223 : Covered [false,false,false,true,false,false,false,true,true] :=
  join (s:=[false,false,false,true,false,false,false,true,true]) (by decide) inner220 inner222

private theorem inner224 : Covered [false,false,false,true,false,false,false,true] :=
  join (s:=[false,false,false,true,false,false,false,true]) (by decide) inner219 inner223

private theorem inner225 : Covered [false,false,false,true,false,false,false] :=
  join (s:=[false,false,false,true,false,false,false]) (by decide) sub218 inner224

private theorem inner226 : Covered [false,false,false,true,false,false,true,false,false,true] :=
  join (s:=[false,false,false,true,false,false,true,false,false,true]) (by decide) sub229 sub230

private theorem inner227 : Covered [false,false,false,true,false,false,true,false,false] :=
  join (s:=[false,false,false,true,false,false,true,false,false]) (by decide) sub228 inner226

private theorem inner228 : Covered [false,false,false,true,false,false,true,false,true,false] :=
  join (s:=[false,false,false,true,false,false,true,false,true,false]) (by decide) sub231 sub232

private theorem inner229 : Covered [false,false,false,true,false,false,true,false,true,true] :=
  join (s:=[false,false,false,true,false,false,true,false,true,true]) (by decide) sub233 sub234

private theorem inner230 : Covered [false,false,false,true,false,false,true,false,true] :=
  join (s:=[false,false,false,true,false,false,true,false,true]) (by decide) inner228 inner229

private theorem inner231 : Covered [false,false,false,true,false,false,true,false] :=
  join (s:=[false,false,false,true,false,false,true,false]) (by decide) inner227 inner230

private theorem inner232 : Covered [false,false,false,true,false,false,true,true,false,true] :=
  join (s:=[false,false,false,true,false,false,true,true,false,true]) (by decide) sub236 sub237

private theorem inner233 : Covered [false,false,false,true,false,false,true,true,false] :=
  join (s:=[false,false,false,true,false,false,true,true,false]) (by decide) sub235 inner232

private theorem inner234 : Covered [false,false,false,true,false,false,true,true,true,false] :=
  join (s:=[false,false,false,true,false,false,true,true,true,false]) (by decide) sub238 sub239

private theorem inner235 : Covered [false,false,false,true,false,false,true,true,true] :=
  join (s:=[false,false,false,true,false,false,true,true,true]) (by decide) inner234 sub240

private theorem inner236 : Covered [false,false,false,true,false,false,true,true] :=
  join (s:=[false,false,false,true,false,false,true,true]) (by decide) inner233 inner235

private theorem inner237 : Covered [false,false,false,true,false,false,true] :=
  join (s:=[false,false,false,true,false,false,true]) (by decide) inner231 inner236

private theorem inner238 : Covered [false,false,false,true,false,false] :=
  join (s:=[false,false,false,true,false,false]) (by decide) inner225 inner237

private theorem inner239 : Covered [false,false,false,true,false,true,false,false,true] :=
  join (s:=[false,false,false,true,false,true,false,false,true]) (by decide) sub242 sub243

private theorem inner240 : Covered [false,false,false,true,false,true,false,false] :=
  join (s:=[false,false,false,true,false,true,false,false]) (by decide) sub241 inner239

private theorem inner241 : Covered [false,false,false,true,false,true,false,true,true,false] :=
  join (s:=[false,false,false,true,false,true,false,true,true,false]) (by decide) sub245 sub246

private theorem inner242 : Covered [false,false,false,true,false,true,false,true,true] :=
  join (s:=[false,false,false,true,false,true,false,true,true]) (by decide) inner241 sub247

private theorem inner243 : Covered [false,false,false,true,false,true,false,true] :=
  join (s:=[false,false,false,true,false,true,false,true]) (by decide) sub244 inner242

private theorem inner244 : Covered [false,false,false,true,false,true,false] :=
  join (s:=[false,false,false,true,false,true,false]) (by decide) inner240 inner243

private theorem inner245 : Covered [false,false,false,true,false,true,true,false,false] :=
  join (s:=[false,false,false,true,false,true,true,false,false]) (by decide) sub248 sub249

private theorem inner246 : Covered [false,false,false,true,false,true,true,false] :=
  join (s:=[false,false,false,true,false,true,true,false]) (by decide) inner245 sub250

private theorem inner247 : Covered [false,false,false,true,false,true,true] :=
  join (s:=[false,false,false,true,false,true,true]) (by decide) inner246 sub251

private theorem inner248 : Covered [false,false,false,true,false,true] :=
  join (s:=[false,false,false,true,false,true]) (by decide) inner244 inner247

private theorem inner249 : Covered [false,false,false,true,false] :=
  join (s:=[false,false,false,true,false]) (by decide) inner238 inner248

private theorem inner250 : Covered [false,false,false,true,true,false,false] :=
  join (s:=[false,false,false,true,true,false,false]) (by decide) sub252 sub253

private theorem inner251 : Covered [false,false,false,true,true,false,true,false] :=
  join (s:=[false,false,false,true,true,false,true,false]) (by decide) sub254 sub255

private theorem inner252 : Covered [false,false,false,true,true,false,true] :=
  join (s:=[false,false,false,true,true,false,true]) (by decide) inner251 sub256

private theorem inner253 : Covered [false,false,false,true,true,false] :=
  join (s:=[false,false,false,true,true,false]) (by decide) inner250 inner252

private theorem inner254 : Covered [false,false,false,true,true] :=
  join (s:=[false,false,false,true,true]) (by decide) inner253 sub257

private theorem inner255 : Covered [false,false,false,true] :=
  join (s:=[false,false,false,true]) (by decide) inner249 inner254

private theorem inner256 : Covered [false,false,false] :=
  join (s:=[false,false,false]) (by decide) inner216 inner255

private theorem inner257 : Covered [false,false,true,false,false,true,false] :=
  join (s:=[false,false,true,false,false,true,false]) (by decide) sub259 sub260

private theorem inner258 : Covered [false,false,true,false,false,true] :=
  join (s:=[false,false,true,false,false,true]) (by decide) inner257 sub261

private theorem inner259 : Covered [false,false,true,false,false] :=
  join (s:=[false,false,true,false,false]) (by decide) sub258 inner258

private theorem inner260 : Covered [false,false,true,false,true,false] :=
  join (s:=[false,false,true,false,true,false]) (by decide) sub262 sub263

private theorem inner261 : Covered [false,false,true,false,true] :=
  join (s:=[false,false,true,false,true]) (by decide) inner260 sub264

private theorem inner262 : Covered [false,false,true,false] :=
  join (s:=[false,false,true,false]) (by decide) inner259 inner261

private theorem inner263 : Covered [false,false,true] :=
  join (s:=[false,false,true]) (by decide) inner262 sub265

private theorem inner264 : Covered [false,false] :=
  join (s:=[false,false]) (by decide) inner256 inner263

private theorem inner265 : Covered [false] :=
  join (s:=[false]) (by decide) inner264 sub266

private theorem inner266 : Covered [] :=
  join (s:=[]) (by decide) inner265 sub267

theorem exhaustive : Covered [] := inner266

end TwentyTwo.Dial.Turn
