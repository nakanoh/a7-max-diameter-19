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
public import A7.LData013
public import A7.LData015
public import A7.LData016
public import A7.LData020
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_63_375 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls375]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls375_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_376 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls376]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_378 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls378]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_379 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls379]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls63, ls387]) (d := 12)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_388 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls388]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_391 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls391]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls400]) (d := 11)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_403 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 5 4 3 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls403]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls403_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_404 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 5 4 6 2 3]) 16 :=
  lowBound (l := [ls1, ls63, ls404]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls404_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls432]) (d := 11)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls433]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls447]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls448]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_459 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 5 3 0 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls459]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls459_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_460 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls460]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_461 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 2 5 3 6 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls461]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls461_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_480 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls480]) (d := 11)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_481 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 0 2 5 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls481]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls481_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_493 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls1, ls63, ls493]) (d := 10)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
