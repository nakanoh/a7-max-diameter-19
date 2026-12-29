module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_90_2059 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 4 1 3 2 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls2059]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls2059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_2098 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 5 4 6 3 1 2 0]) 16 :=
  lowBound (l := [ls1, ls90, ls2098]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls2098_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls91, ls372]) (d := 10)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_376 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls1, ls91, ls376]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_378 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls378]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_391 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls1, ls91, ls391]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls91, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_426 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls426]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls433]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_481 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 3 0 2 5 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls481]) (d := 9)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls481_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls91, ls505]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls516]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls559]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls568]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_583 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 4 5 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls583]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls583_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_618 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 5 2 4 0 3 6]) 16 :=
  lowBound (l := [ls1, ls91, ls618]) (d := 9)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls618_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_627 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls627]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_642 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 1 5 4 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls91, ls642]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls642_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1170 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1170]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1183 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1183]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
