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
public import A7.LData011
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_283_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 4 3 2 1 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls283, ls367]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls283_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_283_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 4 3 2 1 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls283, ls2008]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls283_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_360_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 3 4 6 5, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls360, ls964]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls360_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_360_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 3 4 6 5, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls360, ls1345]) (d := 14)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls360_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_361_1770 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 3 5 4 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls361, ls1770]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls361_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_361_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 3 5 4 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls361, ls2132]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls361_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_367_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls12, ls367, ls985]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls985_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_367_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls367, ls990]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls990_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_367_1405 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls367, ls1405]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_367_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 0 2 5 4 3 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls367, ls2132]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls367_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls12, ls421]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls424]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_427 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls3, ls12, ls427]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_460 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls460]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls463]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_493 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls12, ls493]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_499 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 2 5 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls499]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls499_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_500 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 2 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls500]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls500_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls12, ls505]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls511]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
