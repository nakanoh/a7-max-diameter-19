module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData011
public import A7.LData012
public import A7.LData016
public import A7.LData018
public import A7.LData023
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_1906 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 1 4 6 2 3 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1906]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1915 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 1 6 3 2 4 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1915]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1915_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls2008]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2008_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2009 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 3 2 1 6 4 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2009]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2009_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2014 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 3 2 6 1 0 4]) 16 :=
  lowBound (l := [ls3, ls145, ls2014]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2014_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2020 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 3 4 1 2 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2020]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2020_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2033 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 3 6 1 4 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2033]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2033_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 4 1 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2059]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2071 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls2071]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2071_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2159 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 6 4 3 2 1 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2159]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2159_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2248 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2248]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2263]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2263_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2296]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2296_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2333 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 6 2 5 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2333]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2333_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls2368]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls2368_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls376]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls378]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls387]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_391 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls391]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls148, ls400]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
