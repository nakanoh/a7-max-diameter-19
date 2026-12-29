module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData014
public import A7.LData017
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_60_166_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 0 3 5 6 2 4 1, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls60, ls166, ls1903]) (d := 9)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls166_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_361_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 5 4 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls60, ls361, ls372]) (d := 14)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls361_ok (lowCons ls372_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_361_1350 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 5 4 6, perm7 3 5 2 4 0 6 1]) 16 :=
  lowBound (l := [ls3, ls60, ls361, ls1350]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls361_ok (lowCons ls1350_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_372_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 3 2 4 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls60, ls372, ls1903]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls372_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_373 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls3, ls60, ls373]) (d := 13)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls373_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls60, ls376]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_379 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls3, ls60, ls379]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_401 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls3, ls60, ls401]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_421_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 2 0 3 5 6 4, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls60, ls421, ls1194]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls421_ok (lowCons ls1194_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_421_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 2 0 3 5 6 4, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls60, ls421, ls1903]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls421_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_493 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls60, ls493]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_499 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 3 2 5 4 6 0]) 16 :=
  lowBound (l := [ls3, ls60, ls499]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls499_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls60, ls505]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_510 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 3 4 5 0 6 2]) 16 :=
  lowBound (l := [ls3, ls60, ls510]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls510_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_613 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 0 4 6 3]) 16 :=
  lowBound (l := [ls3, ls60, ls613]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls613_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 0 6 3 4]) 16 :=
  lowBound (l := [ls3, ls60, ls614]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_617 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 3 6 4 0]) 16 :=
  lowBound (l := [ls3, ls60, ls617]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls617_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_620 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls3, ls60, ls620]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_628 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls60, ls628]) (d := 12)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls60, ls631]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
