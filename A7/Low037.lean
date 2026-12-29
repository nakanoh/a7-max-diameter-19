module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_76_498 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 3 2 5 0 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls498]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls498_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls76, ls505]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls516]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_553 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 4 2 0 5 3 6]) 16 :=
  lowBound (l := [ls1, ls76, ls553]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls559]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls568]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_583 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 4 5 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls583]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls583_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_612 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 5 2 0 3 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls612]) (d := 9)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls612_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_618 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 5 2 4 0 3 6]) 16 :=
  lowBound (l := [ls1, ls76, ls618]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls618_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_627 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls627]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_642 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 1 5 4 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls76, ls642]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls642_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_796 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 1 3 4 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls796]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls796_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_798 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 1 3 5 0 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls798]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls798_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_811 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 1 4 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls811]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls811_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_822 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 1 5 4 0 3 6]) 16 :=
  lowBound (l := [ls1, ls76, ls822]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls822_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls76, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_844 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls1, ls76, ls844]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_846 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls1, ls76, ls846]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_868 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls868]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls76, ls907]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
