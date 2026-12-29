module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData014
public import A7.LData016
public import A7.LData017

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_364_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 2 4 5 6 3, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls364, ls1172]) (d := 9)
    (lowCons ls64_ok (lowCons ls364_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_364_1175 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 2 4 5 6 3, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls64, ls364, ls1175]) (d := 9)
    (lowCons ls64_ok (lowCons ls364_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_373 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls64, ls373]) (d := 12)
    (lowCons ls64_ok (lowCons ls373_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_375 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls64, ls375]) (d := 10)
    (lowCons ls64_ok (lowCons ls375_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_376 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls64, ls376]) (d := 11)
    (lowCons ls64_ok (lowCons ls376_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_377 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls64, ls377]) (d := 11)
    (lowCons ls64_ok (lowCons ls377_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_380 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 3 5 6 2 4]) 16 :=
  lowBound (l := [ls64, ls380]) (d := 14)
    (lowCons ls64_ok (lowCons ls380_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_421_573 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls64, ls421, ls573]) (d := 7)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_653 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls64, ls421, ls653]) (d := 7)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_715 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 1 6 5 3 2 4 0]) 16 :=
  lowBound (l := [ls64, ls421, ls715]) (d := 7)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1167 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls64, ls421, ls1167]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls421, ls1172]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1175 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls64, ls421, ls1175]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1213 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 3 2 1 0 5 6 4]) 16 :=
  lowBound (l := [ls64, ls421, ls1213]) (d := 10)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1213_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1259 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls64, ls421, ls1259]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1532 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls64, ls421, ls1532]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1535 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls64, ls421, ls1535]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1535_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1579 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls64, ls421, ls1579]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 2 1 6 3 5 0]) 16 :=
  lowBound (l := [ls64, ls421, ls1582]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_421_1604 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls64, ls421, ls1604]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
