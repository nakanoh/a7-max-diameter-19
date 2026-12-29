module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_412 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls412]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls412_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls73, ls421]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls3, ls73, ls422]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_425 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls3, ls73, ls425]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_430 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 0 6 4 3 5]) 16 :=
  lowBound (l := [ls3, ls73, ls430]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls430_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls73, ls432]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_475 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 2 6 4 3 5 0]) 16 :=
  lowBound (l := [ls3, ls73, ls475]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls475_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_480 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls3, ls73, ls480]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_493 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls73, ls493]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_494 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls3, ls73, ls494]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls494_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_510 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 4 5 0 6 2]) 16 :=
  lowBound (l := [ls3, ls73, ls510]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls510_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls73, ls517]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_526 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 5 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls73, ls526]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls526_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 5 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls527]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls527_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls73, ls528]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_534 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 6 4 0 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls534]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls534_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_536 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 3 6 4 5 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls536]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls536_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_543 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 0 3 2 6 5]) 16 :=
  lowBound (l := [ls3, ls73, ls543]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls543_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
