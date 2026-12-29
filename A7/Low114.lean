module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData018
public import A7.LData020
public import A7.LData022
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_160_710 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 5 0 4 2 3]) 16 :=
  lowBound (l := [ls3, ls160, ls710]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls710_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_713 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 5 2 4 3 0]) 16 :=
  lowBound (l := [ls3, ls160, ls713]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls713_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_716 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 5 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls160, ls716]) (d := 7)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls716_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1180 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 1 5 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1180]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1180_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1192 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 1 6 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls160, ls1192]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1192_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1219 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 2 1 5 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1219]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1219_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 2 5 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1237]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1237_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1247 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 2 5 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1247]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1247_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1249 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 2 6 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls160, ls1249]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1249_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1259 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1259]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1370]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls160, ls1575]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1578 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 1 5 0 6 3]) 16 :=
  lowBound (l := [ls3, ls160, ls1578]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1578_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1587 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 3 1 0 6 5]) 16 :=
  lowBound (l := [ls3, ls160, ls1587]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1587_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls160, ls1590]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1593 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 3 6 0 5 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1593]) (d := 10)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1593_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1602 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 5 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1602]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1602_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 2 6 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls160, ls1614]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1659 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 3 5 1 0 6 2]) 16 :=
  lowBound (l := [ls3, ls160, ls1659]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1659_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1737]) (d := 10)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
