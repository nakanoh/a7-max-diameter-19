module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData016
public import A7.LData020
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_92_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls92, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_379 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls1, ls92, ls379]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_392 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 0 4 5 6 3 2]) 16 :=
  lowBound (l := [ls1, ls92, ls392]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls392_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_407 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 0 5 6 4 3 2]) 16 :=
  lowBound (l := [ls1, ls92, ls407]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls407_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_428 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls1, ls92, ls428]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_429 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 2 0 6 3 5 4]) 16 :=
  lowBound (l := [ls1, ls92, ls429]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls429_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls92, ls433]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_482 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 3 0 2 6 5 4]) 16 :=
  lowBound (l := [ls1, ls92, ls482]) (d := 9)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls482_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_516 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls1, ls92, ls516]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_560 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls1, ls92, ls560]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_643 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls1, ls92, ls643]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_679 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 6 2 4 3 0 5]) 16 :=
  lowBound (l := [ls1, ls92, ls679]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls679_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_681 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 1 6 2 5 0 3 4]) 16 :=
  lowBound (l := [ls1, ls92, ls681]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls681_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1184 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 1 5 4 6 2 0]) 16 :=
  lowBound (l := [ls1, ls92, ls1184]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1184_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls92, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1220 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls1, ls92, ls1220]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1226 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 2 4 0 6 5 1]) 16 :=
  lowBound (l := [ls1, ls92, ls1226]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1226_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1248 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 2 6 0 1 5 4]) 16 :=
  lowBound (l := [ls1, ls92, ls1248]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1309 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 3 4 6 0 2 5 1]) 16 :=
  lowBound (l := [ls1, ls92, ls1309]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1309_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1545 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 1 5 6 0 3 2]) 16 :=
  lowBound (l := [ls1, ls92, ls1545]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1545_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
