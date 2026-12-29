module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls907]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_908 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 5 6 3 1]) 16 :=
  lowBound (l := [ls1, ls30, ls908]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls908_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_910 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 6 3 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls910]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls910_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_915 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 1 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls30, ls915]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls915_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 1 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls916]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls916_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_917 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 1 3 6 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls917]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls917_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_925 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls925]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_926 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 3 0 6 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls926]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls926_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_942 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 5 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls942]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls942_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_943 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 5 3 1 6 0]) 16 :=
  lowBound (l := [ls1, ls30, ls943]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_944 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls1, ls30, ls944]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_954 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 6 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls954]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls954_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_956 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 6 3 5 1 0]) 16 :=
  lowBound (l := [ls1, ls30, ls956]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls956_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls964]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_965 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 0 3 6 4 1]) 16 :=
  lowBound (l := [ls1, ls30, ls965]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls965_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_971 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 0 6 4 3 1]) 16 :=
  lowBound (l := [ls1, ls30, ls971]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls971_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_984 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls1, ls30, ls984]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_985 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls1, ls30, ls985]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1002 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1002]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1003 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 4 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls1003]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1003_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
