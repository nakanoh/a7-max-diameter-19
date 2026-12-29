module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData018
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_1651 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 3 2 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1651]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1651_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1708 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 5 2 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1708]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1708_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1710 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1710]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1710_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1888 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1888]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1888_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1903]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1936]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1951]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1960]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls2008]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2008_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls2023]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2071 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls2071]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2071_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2248]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2252 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 1 3 4 5 2 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2252]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2252_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 1 3 5 2 4 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2254]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2263]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2263_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2267 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 1 4 5 3 2 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2267]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2267_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2296]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2300 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 1 4 5 3 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2300]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2300_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 3 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2311]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_2315 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 6 2 3 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls76, ls2315]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls2315_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
