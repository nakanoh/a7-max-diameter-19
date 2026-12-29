module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData011
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData020
public import A7.LData023
public import A7.LData024
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_421_1714 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 3 5 6 4, perm7 4 5 2 6 1 0 3]) 16 :=
  lowBound (l := [ls64, ls421, ls1714]) (d := 8)
    (lowCons ls64_ok (lowCons ls421_ok (lowCons ls1714_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_423_1167 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 4 3 6 5, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls64, ls423, ls1167]) (d := 8)
    (lowCons ls64_ok (lowCons ls423_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_423_1215 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 4 3 6 5, perm7 3 2 1 4 0 6 5]) 16 :=
  lowBound (l := [ls64, ls423, ls1215]) (d := 10)
    (lowCons ls64_ok (lowCons ls423_ok (lowCons ls1215_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_428_1220 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 0 5 6 3 4, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls64, ls428, ls1220]) (d := 8)
    (lowCons ls64_ok (lowCons ls428_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_432 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls64, ls432]) (d := 11)
    (lowCons ls64_ok (lowCons ls432_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_434 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 3 0 6 5 4]) 16 :=
  lowBound (l := [ls64, ls434]) (d := 12)
    (lowCons ls64_ok (lowCons ls434_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_436 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls64, ls436]) (d := 10)
    (lowCons ls64_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_437 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 3 4 6 0 5]) 16 :=
  lowBound (l := [ls64, ls437]) (d := 10)
    (lowCons ls64_ok (lowCons ls437_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_438 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 2 3 5 0 6 4]) 16 :=
  lowBound (l := [ls64, ls438]) (d := 10)
    (lowCons ls64_ok (lowCons ls438_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_482 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 0 2 6 5 4]) 16 :=
  lowBound (l := [ls64, ls482]) (d := 12)
    (lowCons ls64_ok (lowCons ls482_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_484 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 0 4 5 6 2]) 16 :=
  lowBound (l := [ls64, ls484]) (d := 15)
    (lowCons ls64_ok (lowCons ls484_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_485 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 0 4 6 2 5]) 16 :=
  lowBound (l := [ls64, ls485]) (d := 10)
    (lowCons ls64_ok (lowCons ls485_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_486 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 0 5 2 6 4]) 16 :=
  lowBound (l := [ls64, ls486]) (d := 11)
    (lowCons ls64_ok (lowCons ls486_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_493 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls64, ls493]) (d := 12)
    (lowCons ls64_ok (lowCons ls493_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_495 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 2 4 0 6 5]) 16 :=
  lowBound (l := [ls64, ls495]) (d := 11)
    (lowCons ls64_ok (lowCons ls495_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_500 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 2 5 6 0 4]) 16 :=
  lowBound (l := [ls64, ls500]) (d := 11)
    (lowCons ls64_ok (lowCons ls500_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_504 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls64, ls504]) (d := 11)
    (lowCons ls64_ok (lowCons ls504_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_505_529 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls64, ls505, ls529]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_533 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 1 3 6 2 5 0 4]) 16 :=
  lowBound (l := [ls64, ls505, ls533]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls533_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls64, ls505, ls582]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
