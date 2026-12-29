module

public import A7.LData000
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


theorem low_3_148_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls984]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls990]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls997]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls148, ls999]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1168 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1168]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1170 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1170]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1177]) (d := 11)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1179 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1179]) (d := 7)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1183 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1183]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1216 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1216]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1218]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1225]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1227 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 4 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1227]) (d := 7)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1227_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1231 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1231]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1236 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1236]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1242]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1275 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 4 1 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1275]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1275_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1279 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1279]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1290 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 4 2 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1290]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1290_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
