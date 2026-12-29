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
public import A7.LData013
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_63_495 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 2 4 0 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls495]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls495_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_496 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 2 4 5 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls496]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls496_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_498 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls498]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_500 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 2 5 6 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls500]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls500_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_504 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls504]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls505]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls516]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_517 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls517]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_543 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 0 3 2 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls543]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_544 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 0 3 5 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls544]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls544_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_552 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 2 0 3 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls552]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls552_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_553 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 2 0 5 3 6]) 16 :=
  lowBound (l := [ls1, ls63, ls553]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls63, ls558]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls559]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_560 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls1, ls63, ls560]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls567]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls568]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls582]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_583 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 5 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls583]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls583_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_584 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls584]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
