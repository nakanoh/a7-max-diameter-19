module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_63_604 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 0 3 4 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls604]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_605 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 0 3 6 2 4]) 16 :=
  lowBound (l := [ls1, ls63, ls605]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls605_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_612 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 2 0 3 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls612]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls612_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_618 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 2 4 0 3 6]) 16 :=
  lowBound (l := [ls1, ls63, ls618]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls618_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_619 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 2 4 3 6 0]) 16 :=
  lowBound (l := [ls1, ls63, ls619]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls619_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_620 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls1, ls63, ls620]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_622 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 2 6 3 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls622]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls622_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_627 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls627]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_642 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 4 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls642]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls642_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_644 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls644]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_655 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls1, ls63, ls655]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_656 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 5 6 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls63, ls656]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls656_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1164]) (d := 12)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1164_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1165 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 0 5 6 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1165]) (d := 9)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1165_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1167 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls63, ls1167]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1168 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1168]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1170 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1170]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1172 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls1, ls63, ls1172]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1177]) (d := 11)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_1179 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls1, ls63, ls1179]) (d := 8)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
