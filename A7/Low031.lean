module

public import A7.LData000
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData013
public import A7.LData015
public import A7.LData016
public import A7.LData020
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_63_1181 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls1181]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1182 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1182]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1183 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1183]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1184 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 4 6 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1184]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1184_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1185 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 6 0 2 4]) 16 :=
  lowBound (l := [ls1, ls63, ls1185]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1185_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1186 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1186]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1224 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 2 4 0 1 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls1224]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1224_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1225 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1225]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1237 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 2 5 0 4 6 1]) 16 :=
  lowBound (l := [ls1, ls63, ls1237]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1237_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1238 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 2 5 0 6 1 4]) 16 :=
  lowBound (l := [ls1, ls63, ls1238]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1238_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1297 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 4 5 0 2 1 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1297]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1297_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls1, ls63, ls1370]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1530 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 3 5 0 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1530]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1530_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1531 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 3 5 2 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1531]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1532 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1532]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1540 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 5 2 3 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1540]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1541 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1541]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1546 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 5 6 2 0 3]) 16 :=
  lowBound (l := [ls1, ls63, ls1546]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1546_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1547 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 1 5 6 3 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls1547]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1547_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1587 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 4 2 3 1 0 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls1587]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1587_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
