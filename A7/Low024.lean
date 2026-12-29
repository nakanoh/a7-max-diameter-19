module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_207_1888 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 3 2 1 5 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls207, ls1888]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls207_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_207_2248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 3 2 1 5 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls207, ls2248]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls207_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_222_2263 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 5 3 1 2 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls222, ls2263]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls222_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_234_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 6 3 1 5 2, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls30, ls234, ls2276]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls234_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_328_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 6 3 2 4 5 1, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls328, ls372]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls328_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_328_2248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 6 3 2 4 5 1, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls328, ls2248]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls328_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls420]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls420_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_421 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls1, ls30, ls421]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls424]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_425 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls425]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_427 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls1, ls30, ls427]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_428 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls1, ls30, ls428]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls30, ls432]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls30, ls433]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls30, ls447]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls448]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_449 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 4 3 6 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls449]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls449_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_459 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 5 3 0 4 6]) 16 :=
  lowBound (l := [ls1, ls30, ls459]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls459_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_461 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 5 3 6 0 4]) 16 :=
  lowBound (l := [ls1, ls30, ls461]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls461_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_471 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 2 6 3 0 5 4]) 16 :=
  lowBound (l := [ls1, ls30, ls471]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls471_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
