module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData013
public import A7.LData018
public import A7.LData020
public import A7.LData023
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_1175_1403 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 6 1 5 4 0 2]) 16 :=
  lowBound (l := [ls64, ls1175, ls1403]) (d := 7)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1403_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1181 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls64, ls1181]) (d := 15)
    (lowCons ls64_ok (lowCons ls1181_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1182 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls64, ls1182]) (d := 14)
    (lowCons ls64_ok (lowCons ls1182_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1216_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 1 4 5 0 6, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls1216, ls1589]) (d := 7)
    (lowCons ls64_ok (lowCons ls1216_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1217_1228 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 1 4 6 5 0, perm7 3 2 4 1 5 6 0]) 16 :=
  lowBound (l := [ls64, ls1217, ls1228]) (d := 9)
    (lowCons ls64_ok (lowCons ls1217_ok (lowCons ls1228_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1220_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 1 5 6 0 4, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls1220, ls1231]) (d := 8)
    (lowCons ls64_ok (lowCons ls1220_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1224 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 0 1 6 5]) 16 :=
  lowBound (l := [ls64, ls1224]) (d := 10)
    (lowCons ls64_ok (lowCons ls1224_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1229 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 1 6 0 5]) 16 :=
  lowBound (l := [ls64, ls1229]) (d := 10)
    (lowCons ls64_ok (lowCons ls1229_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1230 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 5 0 6 1]) 16 :=
  lowBound (l := [ls64, ls1230]) (d := 10)
    (lowCons ls64_ok (lowCons ls1230_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1231_1259 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 5 1 0 6, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls64, ls1231, ls1259]) (d := 8)
    (lowCons ls64_ok (lowCons ls1231_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1231_1279 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 5 1 0 6, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls64, ls1231, ls1279]) (d := 9)
    (lowCons ls64_ok (lowCons ls1231_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1231_1604 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 5 1 0 6, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls64, ls1231, ls1604]) (d := 7)
    (lowCons ls64_ok (lowCons ls1231_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1232 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 5 6 1 0]) 16 :=
  lowBound (l := [ls64, ls1232]) (d := 11)
    (lowCons ls64_ok (lowCons ls1232_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1234 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls64, ls1234]) (d := 13)
    (lowCons ls64_ok (lowCons ls1234_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1235 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 4 6 5 0 1]) 16 :=
  lowBound (l := [ls64, ls1235]) (d := 9)
    (lowCons ls64_ok (lowCons ls1235_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1238 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 5 0 6 1 4]) 16 :=
  lowBound (l := [ls64, ls1238]) (d := 12)
    (lowCons ls64_ok (lowCons ls1238_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1243 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 2 5 4 1 6 0]) 16 :=
  lowBound (l := [ls64, ls1243]) (d := 14)
    (lowCons ls64_ok (lowCons ls1243_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1296 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 0 1 6 2]) 16 :=
  lowBound (l := [ls64, ls1296]) (d := 11)
    (lowCons ls64_ok (lowCons ls1296_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1298 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 0 6 2 1]) 16 :=
  lowBound (l := [ls64, ls1298]) (d := 11)
    (lowCons ls64_ok (lowCons ls1298_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1300 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 1 2 6 0]) 16 :=
  lowBound (l := [ls64, ls1300]) (d := 10)
    (lowCons ls64_ok (lowCons ls1300_ok lowNil))
    (by decide) (by decide +kernel)

end A7
