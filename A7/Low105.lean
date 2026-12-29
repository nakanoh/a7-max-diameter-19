module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData018
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_148_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2296]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2300 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 1 4 5 3 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2300]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2300_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 3 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2311]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2315 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 3 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2315]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2315_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2320 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 4 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2320]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2320_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2324 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 4 3 5 1 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2324]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2324_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2333 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 5 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2333]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2333_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2335 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 5 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2335]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2335_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2339 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 2 5 4 3 1 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2339]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2339_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2368]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2368_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2374 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 3 2 5 1 4 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2374]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2374_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2383 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 3 4 2 1 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2383]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2383_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2398 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 3 5 4 1 2 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2398]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2398_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2431 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 4 2 3 1 5 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2431]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2431_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_2507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 6 5 3 4 2 1 0]) 16 :=
  lowBound (l := [ls3, ls148, ls2507]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls2507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_162_429 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 5 4 1 6 2, perm7 1 2 0 6 3 5 4]) 16 :=
  lowBound (l := [ls3, ls152, ls162, ls429]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls162_ok (lowCons ls429_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_162_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 5 4 1 6 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls152, ls162, ls1194]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls162_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_162_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 5 4 1 6 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls152, ls162, ls1198]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls162_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_162_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 5 4 1 6 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls162, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls162_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_169_429 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 1 4 5 2, perm7 1 2 0 6 3 5 4]) 16 :=
  lowBound (l := [ls3, ls152, ls169, ls429]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls169_ok (lowCons ls429_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
