module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData006
public import A7.LData010
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData018
public import A7.LData020
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_2320 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 4 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2320]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2320_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2324 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 4 3 5 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2324]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2324_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2333 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 5 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2333]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2333_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2335 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 5 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2335]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2335_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2339 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 5 4 3 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2339]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2339_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2368]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2368_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 3 2 4 5 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2372]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2374 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 3 2 5 1 4 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2374]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2374_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2383 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 3 4 2 1 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2383]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2383_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2398 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 3 5 4 1 2 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2398]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2398_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2431 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 4 2 3 1 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2431]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2431_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 4 2 5 3 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2435]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 5 3 4 2 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2507]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls376]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls378]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls78, ls387]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_391 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls391]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls78, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls78, ls424]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_426 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls3, ls78, ls426]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
