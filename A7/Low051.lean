module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_61_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2296]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_2492 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2492]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls367]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls400]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls964]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_1153 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 3 1 2 0 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls1153]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1153_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls1345]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_63_1518 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 4 3 5 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls63, ls1518]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls63_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls360]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls367]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls370]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_688 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls688]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls688_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_787 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls787]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_790 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 2 1 0 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls790]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls790_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1045 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1045]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1045_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1152 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 1 2 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1152]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1152_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1189]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1212]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1405 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1405]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_67_1518 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 5 4 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls67, ls1518]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls67_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
