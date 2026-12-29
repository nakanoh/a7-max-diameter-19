module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData015
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_75_1165 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 1 4 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls75, ls1165]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1165_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls1177]) (d := 10)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls75, ls1218]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1247 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 2 5 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls75, ls1247]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1247_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1278 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 4 1 5 0 6 2]) 16 :=
  lowBound (l := [ls3, ls75, ls1278]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1278_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1292 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 4 2 5 6 0 1]) 16 :=
  lowBound (l := [ls3, ls75, ls1292]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1292_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls1338]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_1352 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 3 5 2 4 6 1 0]) 16 :=
  lowBound (l := [ls3, ls75, ls1352]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls1352_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls372]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls376]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls378]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls387]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_391 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls391]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls424]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_426 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls426]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls435]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_444 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 2 4 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls444]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls444_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls463]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_483 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 3 0 4 2 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls483]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls483_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
