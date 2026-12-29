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
public import A7.LData015

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_2311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 6 2 3 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2311]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_2320 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 6 2 4 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls505, ls2320]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls2320_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls507, ls522]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls507, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls631]) (d := 9)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls640]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls868]) (d := 9)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls507, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls883]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls931]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls507, ls936]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls507, ls940]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls507, ls990]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls507, ls997]) (d := 9)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls507, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_507_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 0 5 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls507, ls1362]) (d := 9)
    (lowCons ls3_ok (lowCons ls507_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls508, ls517]) (d := 9)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls508, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
