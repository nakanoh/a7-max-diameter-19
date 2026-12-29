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
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData021
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_162_421_2068 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 2 0 3 5 6 4, perm7 5 4 2 1 3 6 0]) 16 :=
  lowBound (l := [ls3, ls162, ls421, ls2068]) (d := 8)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls421_ok (lowCons ls2068_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_162_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls162, ls432]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_519 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 3 5 2 0 6 4]) 16 :=
  lowBound (l := [ls3, ls162, ls519]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls519_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls162, ls528]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls162, ls631]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls162, ls635]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_639 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 4 2 0 6 3]) 16 :=
  lowBound (l := [ls3, ls162, ls639]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls639_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls162, ls644]) (d := 11)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_650 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 6 0 4 3 2]) 16 :=
  lowBound (l := [ls3, ls162, ls650]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls650_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_655 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls3, ls162, ls655]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls162, ls1186]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls162, ls1212]) (d := 13)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1217 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 1 4 6 5 0]) 16 :=
  lowBound (l := [ls3, ls162, ls1217]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1217_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls162, ls1225]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls162, ls1234]) (d := 12)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1241 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 5 1 6 4 0]) 16 :=
  lowBound (l := [ls3, ls162, ls1241]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1241_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls162, ls1254]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_1282 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 3 4 1 6 2 5 0]) 16 :=
  lowBound (l := [ls3, ls162, ls1282]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls1282_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_178_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 0 3 6 5 2 1 4, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls166, ls178, ls424]) (d := 7)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls178_ok (lowCons ls424_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_166_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls166, ls372]) (d := 10)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
