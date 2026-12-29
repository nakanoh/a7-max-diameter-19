module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData017

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_152_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 4 5 6 1 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls152, ls1194]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls152_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_152_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 4 5 6 1 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls152, ls1198]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls152_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_152_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 4 5 6 1 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls152, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls152_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_363 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls363]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls1194]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls1198]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_1535 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls1535]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls1535_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_162_1916 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 5 4 1 6 2, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls162, ls1916]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_363 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls363]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls367]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls1194]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls1553]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls1553_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls1554]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_169_1916 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 1 4 5 2, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls169, ls1916]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_174_363 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 4 1 2 5, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls174, ls363]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls174_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_174_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 4 1 2 5, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls174, ls400]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls174_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_13_174_1553 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 0 3 6 4 1 2 5, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls174, ls1553]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls174_ok (lowCons ls1553_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
