module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData018
public import A7.LData020
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_80_614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 2 0 6 3 4]) 16 :=
  lowBound (l := [ls3, ls80, ls614]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_621 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 2 6 0 4 3]) 16 :=
  lowBound (l := [ls3, ls80, ls621]) (d := 7)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls621_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls80, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls80, ls635]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 4 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls80, ls647]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls647_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_657 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 5 6 4 0 2 3]) 16 :=
  lowBound (l := [ls3, ls80, ls657]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls657_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_688 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls80, ls688]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls688_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 6 4 2 3 5 0]) 16 :=
  lowBound (l := [ls3, ls80, ls700]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_705 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 1 6 4 5 0 2 3]) 16 :=
  lowBound (l := [ls3, ls80, ls705]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls705_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1166 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 1 4 0 6 2 5]) 16 :=
  lowBound (l := [ls3, ls80, ls1166]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1166_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1177]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1178 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 1 5 0 6 4 2]) 16 :=
  lowBound (l := [ls3, ls80, ls1178]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1178_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1181 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls3, ls80, ls1181]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls80, ls1189]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1189_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1212]) (d := 11)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1216 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls80, ls1216]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1220 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls80, ls1220]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls80, ls1234]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls80, ls1254]) (d := 8)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_80_1277 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 5 6 1 4, perm7 3 4 1 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls80, ls1277]) (d := 9)
    (lowCons ls3_ok (lowCons ls80_ok (lowCons ls1277_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
