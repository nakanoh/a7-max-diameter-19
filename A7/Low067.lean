module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData010
public import A7.LData017
public import A7.LData019
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls984]) (d := 13)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls13, ls985]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls990]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls997]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls999]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1009 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 6 0 3 4 1]) 16 :=
  lowBound (l := [ls3, ls13, ls1009]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1009_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1010 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 6 0 4 1 3]) 16 :=
  lowBound (l := [ls3, ls13, ls1010]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1010_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1013 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 6 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls13, ls1013]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1013_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1024 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls3, ls13, ls1024]) (d := 14)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1024_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1028 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 0 4 5 3 1]) 16 :=
  lowBound (l := [ls3, ls13, ls1028]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1028_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1044 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 3 0 1 5 4]) 16 :=
  lowBound (l := [ls3, ls13, ls1044]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1044_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1045 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls13, ls1045]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1045_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 4 1 0 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls1059]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1073 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 6 5 1 4 0 3]) 16 :=
  lowBound (l := [ls3, ls13, ls1073]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1073_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1286 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 3 4 2 0 6 1 5]) 16 :=
  lowBound (l := [ls3, ls13, ls1286]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1286_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1288 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 3 4 2 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls1288]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1288_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1290 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 3 4 2 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls1290]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1290_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls1299]) (d := 13)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_166_370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls60, ls166, ls370]) (d := 9)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls166_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_60_166_422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 0 3 5 6 2 4 1, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls3, ls60, ls166, ls422]) (d := 8)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls166_ok (lowCons ls422_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
