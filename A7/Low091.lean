module

public import A7.LData000
public import A7.LData003
public import A7.LData005
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_78_1351 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 3 5 2 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1351]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1351_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1903]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1936]) (d := 12)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1951]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls1960]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls78, ls2023]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2248]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2252 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 1 3 4 5 2 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2252]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2252_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 1 3 5 2 4 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2254]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2263]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2263_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2267 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 1 4 5 3 2 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2267]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2267_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2296]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2300 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 1 4 5 3 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2300]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2300_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 3 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2311]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2315 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 3 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2315]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2315_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2320 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 4 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2320]) (d := 9)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2320_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2324 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 4 3 5 1 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2324]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2324_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2339 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 2 5 4 3 1 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2339]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2339_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2383 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 3 4 2 1 5 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2383]) (d := 10)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2383_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_78_2398 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 1 4 6, perm7 6 3 5 4 1 2 0]) 16 :=
  lowBound (l := [ls3, ls78, ls2398]) (d := 8)
    (lowCons ls3_ok (lowCons ls78_ok (lowCons ls2398_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
