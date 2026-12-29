module

public import A7.LData000
public import A7.LData001
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData014
public import A7.LData016
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_76_1531 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 1 3 5 2 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1531]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1540 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 1 5 2 3 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1540]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1540_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1579 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1579]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1588 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1588]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1636 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 3 1 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1636]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1651 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 3 2 5 1 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1651]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1651_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1660 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 3 5 1 2 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1660]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1660_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_1708 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 4 5 2 1 3 0 6]) 16 :=
  lowBound (l := [ls1, ls76, ls1708]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls1708_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2252 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 1 3 4 5 2 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2252]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2252_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2254 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 1 3 5 2 4 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2254]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2267 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 1 4 5 3 2 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2267]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2267_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2300 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 2 1 4 5 3 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2300]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2300_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2309 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 2 3 1 5 4 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2309]) (d := 8)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2309_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 3 2 4 5 1 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2372]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2374 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 3 2 5 1 4 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2374]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2374_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2381 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 3 4 1 5 2 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2381]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_76_2435 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 5 1 6, perm7 6 4 2 5 3 1 0]) 16 :=
  lowBound (l := [ls1, ls76, ls2435]) (d := 7)
    (lowCons ls1_ok (lowCons ls76_ok (lowCons ls2435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls90, ls372]) (d := 10)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_376 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls1, ls90, ls376]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_377 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls1, ls90, ls377]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
