module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_435_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls435, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls435, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls883]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls435, ls925]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls435, ls940]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls435, ls990]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls435, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls435, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_435_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 0 5 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls435, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls435_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_436 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls3, ls436]) (d := 15)
    (lowCons ls3_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_440 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 5 6 4 0]) 16 :=
  lowBound (l := [ls3, ls440]) (d := 15)
    (lowCons ls3_ok (lowCons ls440_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_504_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls504, ls505]) (d := 9)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_504_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls504, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_504_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls504, ls517]) (d := 10)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_504_643 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls504, ls643]) (d := 10)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_504_1357 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 3 5 4 0 2 6 1]) 16 :=
  lowBound (l := [ls3, ls504, ls1357]) (d := 10)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls1357_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_504_2159 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5, perm7 5 6 4 3 2 1 0]) 16 :=
  lowBound (l := [ls3, ls504, ls2159]) (d := 8)
    (lowCons ls3_ok (lowCons ls504_ok (lowCons ls2159_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls505, ls506]) (d := 11)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls507]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls511]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
