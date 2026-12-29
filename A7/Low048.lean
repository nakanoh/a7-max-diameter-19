module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData010
public import A7.LData011
public import A7.LData016
public import A7.LData017
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_391_925 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls391, ls925]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_1723 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 4 5 3 2 1 0 6]) 16 :=
  lowBound (l := [ls1, ls391, ls1723]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls1723_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_423_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 3 6 5, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls423, ls432]) (d := 10)
    (lowCons ls1_ok (lowCons ls423_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_423_504 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 3 6 5, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls1, ls423, ls504]) (d := 8)
    (lowCons ls1_ok (lowCons ls423_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_424_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 5 3 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls424, ls433]) (d := 9)
    (lowCons ls1_ok (lowCons ls424_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_424_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 5 3 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls424, ls505]) (d := 10)
    (lowCons ls1_ok (lowCons ls424_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_424_506 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 5 3 6, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls1, ls424, ls506]) (d := 8)
    (lowCons ls1_ok (lowCons ls424_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_424_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 5 3 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls424, ls516]) (d := 8)
    (lowCons ls1_ok (lowCons ls424_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_424_517 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 0 4 5 3 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls1, ls424, ls517]) (d := 9)
    (lowCons ls1_ok (lowCons ls424_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_435 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls1, ls435]) (d := 14)
    (lowCons ls1_ok (lowCons ls435_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_436 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls1, ls436]) (d := 12)
    (lowCons ls1_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_450 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 4 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls450]) (d := 11)
    (lowCons ls1_ok (lowCons ls450_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_451 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 2 4 5 3 6 0]) 16 :=
  lowBound (l := [ls1, ls451]) (d := 10)
    (lowCons ls1_ok (lowCons ls451_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_570 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls1, ls570]) (d := 13)
    (lowCons ls1_ok (lowCons ls570_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_571 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 4 3 5 2 6 0]) 16 :=
  lowBound (l := [ls1, ls571]) (d := 11)
    (lowCons ls1_ok (lowCons ls571_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_585 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 4 5 6 0 2 3]) 16 :=
  lowBound (l := [ls1, ls585]) (d := 14)
    (lowCons ls1_ok (lowCons ls585_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_1_586 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls1, ls586]) (d := 12)
    (lowCons ls1_ok (lowCons ls586_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_8_144_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 2 5 6 3 4, perm7 0 3 4 1 2 5 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls8, ls144, ls387]) (d := 10)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls144_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_8_144_1164 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 2 5 6 3 4, perm7 0 3 4 1 2 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls8, ls144, ls1164]) (d := 12)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls144_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_8_169_412 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 2 5 6 3 4, perm7 0 3 6 1 4 5 2, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls3, ls8, ls169, ls412]) (d := 11)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls169_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
