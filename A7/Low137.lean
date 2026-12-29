module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData015
public import A7.LData016
public import A7.LData021
public import A7.LData023
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_517_895 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 3 6 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls517, ls895]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls895_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_957 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 4 6 5 0 1 3]) 16 :=
  lowBound (l := [ls3, ls517, ls957]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls957_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls517, ls985]) (d := 10)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls517, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1001 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 5 4 1 6 0 3]) 16 :=
  lowBound (l := [ls3, ls517, ls1001]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1001_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1002 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls517, ls1002]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1045 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls517, ls1045]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1045_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1049 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 6 3 1 5 0 4]) 16 :=
  lowBound (l := [ls3, ls517, ls1049]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1049_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1062 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 6 4 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls517, ls1062]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1062_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls517, ls1370]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_1422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 3 6 4 2 0 5 1]) 16 :=
  lowBound (l := [ls3, ls517, ls1422]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls1422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_2144 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 5 6 3 2 4 1 0]) 16 :=
  lowBound (l := [ls3, ls517, ls2144]) (d := 11)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls2144_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_2159 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 5 6 4 3 2 1 0]) 16 :=
  lowBound (l := [ls3, ls517, ls2159]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls2159_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_518 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 6 2 4]) 16 :=
  lowBound (l := [ls3, ls518]) (d := 16)
    (lowCons ls3_ok (lowCons ls518_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_521_1006 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 2 6 4 0, perm7 2 5 4 6 1 3 0]) 16 :=
  lowBound (l := [ls3, ls521, ls1006]) (d := 7)
    (lowCons ls3_ok (lowCons ls521_ok (lowCons ls1006_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_521_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 2 6 4 0, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls521, ls1951]) (d := 8)
    (lowCons ls3_ok (lowCons ls521_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_521_2383 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 2 6 4 0, perm7 6 3 4 2 1 5 0]) 16 :=
  lowBound (l := [ls3, ls521, ls2383]) (d := 8)
    (lowCons ls3_ok (lowCons ls521_ok (lowCons ls2383_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_522_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 4 0 2 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls522, ls990]) (d := 11)
    (lowCons ls3_ok (lowCons ls522_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_522_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 4 0 2 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls522, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls522_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_522_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 4 0 2 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls522, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls522_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
