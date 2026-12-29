module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData013
public import A7.LData014

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_90_378 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls1, ls90, ls378]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_390 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 4 5 2 6 3]) 16 :=
  lowBound (l := [ls1, ls90, ls390]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls390_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_394 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 4 6 3 5 2]) 16 :=
  lowBound (l := [ls1, ls90, ls394]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls394_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls90, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_427 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls1, ls90, ls427]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_430 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 2 0 6 4 3 5]) 16 :=
  lowBound (l := [ls1, ls90, ls430]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls430_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls90, ls433]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_480 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls1, ls90, ls480]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls90, ls505]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_506 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls1, ls90, ls506]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls90, ls516]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_517 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls1, ls90, ls517]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_528 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls1, ls90, ls528]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_529 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls1, ls90, ls529]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls90, ls558]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_561 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 4 2 6 0 3 5]) 16 :=
  lowBound (l := [ls1, ls90, ls561]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls561_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls90, ls568]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls1, ls90, ls582]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_584 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls1, ls90, ls584]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_619 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 2 4 3 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls619]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls619_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
