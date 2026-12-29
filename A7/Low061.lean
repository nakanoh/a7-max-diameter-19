module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData011
public import A7.LData014

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_67_1164 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 5 4 3 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls67, ls1164]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls67_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_67_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 5 4 3 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls67, ls1903]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls67_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_67_2243 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 5 4 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls3, ls13, ls67, ls2243]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls67_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_67_2276 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 5 4 3 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls13, ls67, ls2276]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls67_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls361]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_363 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls363]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls367]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1154 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 3 1 2 0 6 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1154]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1154_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1521 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1521]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1535 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1535]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1535_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1553]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1553_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1883]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_1916 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls1916]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_70_2276 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 1 6 4 5 3, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls13, ls70, ls2276]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls70_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_115_1182 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 6 4 3 1 5, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls3, ls13, ls115, ls1182]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls115_ok (lowCons ls1182_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_115_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 6 4 3 1 5, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls115, ls1189]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls115_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_115_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 6 4 3 1 5, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls115, ls1194]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls115_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_115_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 2 6 4 3 1 5, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls115, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls115_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_152_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 4 5 6 1 2, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls152, ls367]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls152_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
