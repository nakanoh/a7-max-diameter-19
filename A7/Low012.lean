module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData010
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_60_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1883]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1903]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1916]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls367]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls412]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_783 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 2 1 0 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls783]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls783_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls1518]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls1554]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_61_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls61, ls1879]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls360]) (d := 13)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls363]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls367]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls420]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_783 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 2 1 0 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls783]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls783_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1155 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 3 1 2 4 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1155]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1155_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1518]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1575]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1879]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_63_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls63, ls1936]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
