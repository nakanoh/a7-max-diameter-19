module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData013
public import A7.LData015
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_70_1521 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls1521]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls1883]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls2239]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_70_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 6 4 5 3, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls70, ls2243]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_73_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 5 6 4, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls73, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls73_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_73_794 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 5 6 4, perm7 2 1 3 0 6 4 5]) 16 :=
  lowBound (l := [ls1, ls30, ls73, ls794]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls73_ok (lowCons ls794_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_73_1529 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 5 6 4, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls1, ls30, ls73, ls1529]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls73_ok (lowCons ls1529_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_73_2248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 5 6 4, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls73, ls2248]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls73_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_74_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 6 4 5, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls74, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls74_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_74_1529 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 6 4 5, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls1, ls30, ls74, ls1529]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls74_ok (lowCons ls1529_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_74_2248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 3 1 6 4 5, perm7 6 1 3 2 4 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls74, ls2248]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls74_ok (lowCons ls2248_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls1518]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_1521 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls1521]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls1879]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls1883]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls2239]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_198_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 5 1 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls198, ls2243]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_201_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 2 6 1 5 3, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls30, ls201, ls1883]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls201_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_207_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 3 2 1 5 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls207, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls207_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_207_1527 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 4 3 2 1 5 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls207, ls1527]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls207_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
