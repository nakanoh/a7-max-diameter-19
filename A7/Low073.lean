module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData016
public import A7.LData021
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_61_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1194]) (d := 14)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1196 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 4 5 0 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1196]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1196_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1197 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 5 0 4 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1197]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1197_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls61, ls1198]) (d := 12)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1224 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 4 0 1 6 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1224]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1224_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1226 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 4 0 6 5 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1226]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1226_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1227 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 4 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1227]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1227_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1231 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1231]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 5 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1237]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1237_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1242]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1254]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1259 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1259]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 4 5 0 1 6 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1296]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1299]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 4 6 1 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1311]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls61, ls1370]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1529]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1531 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1531]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1533 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 6 0 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1533]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1533_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1535_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 6 5 0 2, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls61, ls1535, ls1553]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1535_ok (lowCons ls1553_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
