module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls931]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls936]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls940]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls964]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_979 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 1 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls979]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls979_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls984]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls990]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls997]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls999]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1168 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1168]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1170 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1170]) (d := 7)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1177]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1179 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1179]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1183 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1183]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1216 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1216]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1218]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1225]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1227 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 4 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1227]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1227_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1231 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1231]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_1236 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls1236]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
