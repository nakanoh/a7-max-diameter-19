module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData018
public import A7.LData023
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_152_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls152, ls570]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_573 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls573]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_581 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 5 2 6 0 3]) 16 :=
  lowBound (l := [ls3, ls152, ls581]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls581_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls152, ls582]) (d := 10)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_589 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 6 0 3 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls589]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 4 6 3 0 2 5]) 16 :=
  lowBound (l := [ls3, ls152, ls594]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1172 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls3, ls152, ls1172]) (d := 10)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1175 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls3, ls152, ls1175]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1185 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 5 6 0 2 4]) 16 :=
  lowBound (l := [ls3, ls152, ls1185]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1185_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1186_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 5 6 2 4 0, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls152, ls1186, ls1198]) (d := 7)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1186_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_1194_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 6 4 0 2 5, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls1194, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1194_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls152, ls1212]) (d := 12)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1217 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 1 4 6 5 0]) 16 :=
  lowBound (l := [ls3, ls152, ls1217]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1217_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1228 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 4 1 5 6 0]) 16 :=
  lowBound (l := [ls3, ls152, ls1228]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1228_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls152, ls1234]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1236 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls152, ls1236]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1259 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls3, ls152, ls1259]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1282 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 4 1 6 2 5 0]) 16 :=
  lowBound (l := [ls3, ls152, ls1282]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1282_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls152, ls1299]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_1338_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 5 1 4 0 2 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls152, ls1338, ls1345]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1338_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
