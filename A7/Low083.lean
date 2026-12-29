module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData016
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_496 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 2 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls496]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls496_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_498 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls498]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls507]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls516]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls522]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_540 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 0 2 3 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls540]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 2 0 5 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls553]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_559 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls559]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_564 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 3 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls564]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls564_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls570]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls579]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_607 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 0 4 3 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls607]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls607_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_612 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 2 0 3 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls612]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls612_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_618 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 2 4 0 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls618]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls618_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls631]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
