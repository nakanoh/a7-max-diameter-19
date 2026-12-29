module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData011

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_64_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls64, ls505]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls64, ls568]) (d := 7)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls1, ls64, ls582]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_643 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls1, ls64, ls643]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1167 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls64, ls1167]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1172 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls1, ls64, ls1172]) (d := 7)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1175 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls1, ls64, ls1175]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1226 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 3 2 4 0 6 5 1]) 16 :=
  lowBound (l := [ls1, ls64, ls1226]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1226_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1532 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls1, ls64, ls1532]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1535 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls1, ls64, ls1535]) (d := 7)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1535_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1546 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 4 1 5 6 2 0 3]) 16 :=
  lowBound (l := [ls1, ls64, ls1546]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1546_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1589 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls1, ls64, ls1589]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1604 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls1, ls64, ls1604]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_64_1964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 5 6 3, perm7 5 2 4 3 6 0 1]) 16 :=
  lowBound (l := [ls1, ls64, ls1964]) (d := 8)
    (lowCons ls1_ok (lowCons ls64_ok (lowCons ls1964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_375 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls1, ls72, ls375]) (d := 9)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls375_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_376 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls1, ls72, ls376]) (d := 9)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_391 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls1, ls72, ls391]) (d := 11)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls72, ls423]) (d := 10)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls72, ls424]) (d := 10)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls72, ls447]) (d := 8)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
