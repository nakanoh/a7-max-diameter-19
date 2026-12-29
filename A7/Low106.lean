module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData012
public import A7.LData016
public import A7.LData022
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_152_169_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 1 4 5 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls152, ls169, ls1194]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls169_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_169_1349 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 1 4 5 2, perm7 3 5 2 1 6 0 4]) 16 :=
  lowBound (l := [ls3, ls152, ls169, ls1349]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls169_ok (lowCons ls1349_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_169_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 1 4 5 2, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls152, ls169, ls1553]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls169_ok (lowCons ls1553_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_178_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 5 2 1 4, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls152, ls178, ls1345]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls178_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_178_1349 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 3 6 5 2 1 4, perm7 3 5 2 1 6 0 4]) 16 :=
  lowBound (l := [ls3, ls152, ls178, ls1349]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls178_ok (lowCons ls1349_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_222_422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 4 5 3 1 2 6, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls3, ls152, ls222, ls422]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls222_ok (lowCons ls422_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_222_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 0 4 5 3 1 2 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls222, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls222_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls152, ls372]) (d := 11)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls152, ls376]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls152, ls378]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls152, ls387]) (d := 11)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_392 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 4 5 6 3 2]) 16 :=
  lowBound (l := [ls3, ls152, ls392]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls392_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_422_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 6 4 5, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls422, ls1554]) (d := 7)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls422_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_422_1709 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 6 4 5, perm7 4 5 2 1 6 3 0]) 16 :=
  lowBound (l := [ls3, ls152, ls422, ls1709]) (d := 7)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls422_ok (lowCons ls1709_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_422_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 6 4 5, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls152, ls422, ls2263]) (d := 7)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls422_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_152_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls152, ls447]) (d := 8)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls152, ls506]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_509 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 3 4 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls152, ls509]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls509_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls152, ls511]) (d := 10)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_152_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls152, ls529]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
