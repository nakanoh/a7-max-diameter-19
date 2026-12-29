module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData012
public import A7.LData021
public import A7.LData022
public import A7.LData024
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_73_421_565 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 3 0 5 6 2]) 16 :=
  lowBound (l := [ls73, ls421, ls565]) (d := 9)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls565_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_570 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls73, ls421, ls570]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_573 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls73, ls421, ls573]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_574 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 3 6 2 0 5]) 16 :=
  lowBound (l := [ls73, ls421, ls574]) (d := 7)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls574_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_579 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls73, ls421, ls579]) (d := 7)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_591 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls73, ls421, ls591]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_1172 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls73, ls421, ls1172]) (d := 7)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_1231 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls73, ls421, ls1231]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_1606 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 4 2 5 6 1 3 0]) 16 :=
  lowBound (l := [ls73, ls421, ls1606]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls1606_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_422_505 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 6 4 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls73, ls422, ls505]) (d := 8)
    (lowCons ls73_ok (lowCons ls422_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_422_1172 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 6 4 5, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls73, ls422, ls1172]) (d := 8)
    (lowCons ls73_ok (lowCons ls422_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_422_1234_1343 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 6 4 5, perm7 3 2 4 6 1 5 0, perm7 3 5 1 6 4 2 0]) 16 :=
  lowBound (l := [ls73, ls422, ls1234, ls1343]) (d := 6)
    (lowCons ls73_ok (lowCons ls422_ok (lowCons ls1234_ok (lowCons ls1343_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_73_423 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls73, ls423]) (d := 14)
    (lowCons ls73_ok (lowCons ls423_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_424 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls73, ls424]) (d := 14)
    (lowCons ls73_ok (lowCons ls424_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_425_474 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 2 6 4 0 3 5]) 16 :=
  lowBound (l := [ls73, ls425, ls474]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls474_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_505 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls73, ls425, ls505]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_565 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 4 3 0 5 6 2]) 16 :=
  lowBound (l := [ls73, ls425, ls565]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls565_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_570 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls73, ls425, ls570]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_579 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls73, ls425, ls579]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_582 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls73, ls425, ls582]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
