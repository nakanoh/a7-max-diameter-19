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
public import A7.LData014

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_67_1521 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1521]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1575]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1647]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1710 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1710]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1883]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1916 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1916]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1936]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2132]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2243 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2243]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2248]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2276 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2276]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2296]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2368]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_2492 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls2492]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_132_1153 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 3 1 2 0 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls132, ls1153]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1153_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_132_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls132, ls1877]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_132_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls12, ls132, ls1883]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls360]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls361]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 1 0 2 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls362]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls362_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
