module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_263_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls964]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1024]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1345]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1405 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1405]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1647 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1647]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1710]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1770]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls1883]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_2008 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls2008]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls2243]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_2368 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls2368]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls2492]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_363_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 4 3 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls363, ls420]) (d := 14)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls363_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_363_1284 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 4 3 5 6, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls363, ls1284]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls363_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_363_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 4 3 5 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls363, ls2132]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls363_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_367_1285 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 3 4 2 0 5 6 1]) 16 :=
  lowBound (l := [ls1, ls12, ls367, ls1285]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls1285_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_367_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls367, ls1345]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_367_1405 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls367, ls1405]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_367_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls367, ls2132]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
