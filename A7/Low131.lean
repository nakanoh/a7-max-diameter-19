module

public import A7.LData000
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData015
public import A7.LData018
public import A7.LData021
public import A7.LData022
public import A7.LData023
public import A7.LData028
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_1055 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 3 5 4 0 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1055]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1055_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 4 1 0 5 3]) 16 :=
  lowBound (l := [ls3, ls505, ls1059]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1062 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 4 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls505, ls1062]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1062_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1066 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 4 5 1 0 3]) 16 :=
  lowBound (l := [ls3, ls505, ls1066]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1066_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1070 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 5 0 4 3 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1070]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1070_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1072 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 5 1 3 4 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1072]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1072_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1078 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 5 4 1 3 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1078]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1078_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1225]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1227 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 4 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1227]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1227_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1233 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 4 6 0 1 5]) 16 :=
  lowBound (l := [ls3, ls505, ls1233]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1233_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1236 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1236]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1239 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 5 1 0 6 4]) 16 :=
  lowBound (l := [ls3, ls505, ls1239]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1239_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1242]) (d := 10)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1249 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 6 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls505, ls1249]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1249_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls505, ls1254]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1275 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 4 1 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1275]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1275_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1335 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 5 1 2 0 6 4]) 16 :=
  lowBound (l := [ls3, ls505, ls1335]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1335_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls505, ls1338]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1340 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 3 5 1 4 6 0 2]) 16 :=
  lowBound (l := [ls3, ls505, ls1340]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1340_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
