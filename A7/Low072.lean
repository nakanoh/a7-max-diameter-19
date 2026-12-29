module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_61_571 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 3 5 2 6 0]) 16 :=
  lowBound (l := [ls3, ls61, ls571]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls571_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_573 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls573]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls577]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls61, ls579]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls61, ls582]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls61, ls584]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_588 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 6 0 2 3 5]) 16 :=
  lowBound (l := [ls3, ls61, ls588]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls61, ls591]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_596 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 4 6 3 5 0 2]) 16 :=
  lowBound (l := [ls3, ls61, ls596]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls596_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1165 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1165]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1165_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1166 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 0 6 2 5]) 16 :=
  lowBound (l := [ls3, ls61, ls1166]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1166_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1168 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1168]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1170 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1170]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1175_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 6 5 2 0, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls1175, ls1186]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1175_ok (lowCons ls1186_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_1175_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 6 5 2 0, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1175, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1175_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_1178 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 5 0 6 4 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1178]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1178_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1179 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1179]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1183 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls61, ls1183]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls1189]) (d := 16)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1189_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_1193 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 6 2 5 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls1193]) (d := 12)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls1193_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
