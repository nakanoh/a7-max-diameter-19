module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_63_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls1518]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls1879]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls2239]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls2243]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls363]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls367]) (d := 12)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls370]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_787 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls787]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_790 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls790]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls1518]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_1521 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls1521]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls1879]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls1883]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls2239]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_67_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 5 4 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls67, ls2243]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls363]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls367]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls370]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_790 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls790]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls1518]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
