module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_67_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls360]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls367]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls370]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls420]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_787 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls787]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_790 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls790]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1159 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 1 2 5 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1159]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1159_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1162 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 1 2 6 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1162]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1162_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1518]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1521 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1521]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1575]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1883]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls1936]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls2243]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_67_2296 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls67, ls2296]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_87_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls360]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_87_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls1212]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_87_1284 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls1284]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_87_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls1903]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
