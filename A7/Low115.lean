module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData020
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_160_1943 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 2 1 6 4 3 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1943]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1948]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1955 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 2 3 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls160, ls1955]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1955_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1973 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 2 6 1 4 0 3]) 16 :=
  lowBound (l := [ls3, ls160, ls1973]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1973_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1976 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 2 6 3 4 1 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1976]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1976_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_1996 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls1996]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls1996_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_2033 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 3 6 1 4 2 0]) 16 :=
  lowBound (l := [ls3, ls160, ls2033]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls2033_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_2120 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 5 6 1 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls160, ls2120]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls2120_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls161, ls372]) (d := 11)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_380 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 1 0 3 5 6 2 4]) 16 :=
  lowBound (l := [ls3, ls161, ls380]) (d := 8)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls380_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_428 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls3, ls161, ls428]) (d := 11)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_1181 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls3, ls161, ls1181]) (d := 9)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls161, ls1212]) (d := 11)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_1220 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls161, ls1220]) (d := 9)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls161, ls1575]) (d := 13)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_161_1580 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 6 1 4, perm7 4 2 1 5 6 3 0]) 16 :=
  lowBound (l := [ls3, ls161, ls1580]) (d := 11)
    (lowCons ls3_ok (lowCons ls161_ok (lowCons ls1580_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls162, ls372]) (d := 13)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls162, ls376]) (d := 9)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls162, ls378]) (d := 10)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_162_421_955 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 4 1 6 2, perm7 1 2 0 3 5 6 4, perm7 2 4 6 3 1 0 5]) 16 :=
  lowBound (l := [ls3, ls162, ls421, ls955]) (d := 8)
    (lowCons ls3_ok (lowCons ls162_ok (lowCons ls421_ok (lowCons ls955_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
