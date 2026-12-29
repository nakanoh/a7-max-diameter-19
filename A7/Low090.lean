module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData015
public import A7.LData017

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_78_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls78, ls636]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls640]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1168 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1168]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1170 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1170]) (d := 7)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1177]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1179 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1179]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1183 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1183]) (d := 7)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1216 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1216]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1218]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1225]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1227 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 4 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1227]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1227_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1231 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1231]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1236 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1236]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1242]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1275 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 4 1 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1275]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1275_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1279 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1279]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1288 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 4 2 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1288]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1288_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1338]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1345]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1345_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
