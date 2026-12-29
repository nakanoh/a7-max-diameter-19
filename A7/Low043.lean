module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData020
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_91_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1212]) (d := 9)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1216 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1216]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1225 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1225]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1236 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 2 5 0 1 4 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1236]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1236_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1297 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 3 4 5 0 2 1 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1297]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1297_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1579 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1579]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1588 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1588]) (d := 9)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1603 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 2 5 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1603]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1603_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1636 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 3 1 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1636]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1660 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 3 5 1 2 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1660]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1660_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_1699 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 4 5 1 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls91, ls1699]) (d := 9)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls1699_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2252 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 1 3 4 5 2 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2252]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2252_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2254 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 1 3 5 2 4 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2254]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2267 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 1 4 5 3 2 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2267]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2267_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2300 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 2 1 4 5 3 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2300]) (d := 8)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2300_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2309 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 2 3 1 5 4 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2309]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2309_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2324 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 2 4 3 5 1 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2324]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2324_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2335 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 2 5 3 1 4 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2335]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2335_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2381 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 3 4 1 5 2 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2381]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_91_2459 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 3 1 6, perm7 6 4 5 3 2 1 0]) 16 :=
  lowBound (l := [ls1, ls91, ls2459]) (d := 7)
    (lowCons ls1_ok (lowCons ls91_ok (lowCons ls2459_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
