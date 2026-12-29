module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData010
public import A7.LData014
public import A7.LData015
public import A7.LData018
public import A7.LData022
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_505_640 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls64, ls505, ls640]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_693 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 1 6 3 5 0 4 2]) 16 :=
  lowBound (l := [ls64, ls505, ls693]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls693_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_866 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 2 3 4 0 6 1 5]) 16 :=
  lowBound (l := [ls64, ls505, ls866]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls866_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_925 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls64, ls505, ls925]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1015 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1015]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1078 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 2 6 5 4 1 3 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1078]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1078_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls505, ls1194]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1217 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 2 1 4 6 5 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1217]) (d := 9)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1217_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1222 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 2 1 6 4 0 5]) 16 :=
  lowBound (l := [ls64, ls505, ls1222]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1222_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls505, ls1231]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1233 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 2 4 6 0 1 5]) 16 :=
  lowBound (l := [ls64, ls505, ls1233]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1233_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1292 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 4 2 5 6 0 1]) 16 :=
  lowBound (l := [ls64, ls505, ls1292]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1292_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1295 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 4 2 6 5 1 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1295]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1295_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1403 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 3 6 1 5 4 0 2]) 16 :=
  lowBound (l := [ls64, ls505, ls1403]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1403_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1541 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1541]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1589]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1652 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 4 3 2 5 6 1 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1652]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1652_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1700 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 4 5 1 3 6 2 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1700]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1900 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 5 1 4 2 3 6 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1900]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1900_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_505_1937 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 5 2 1 3 6 4 0]) 16 :=
  lowBound (l := [ls64, ls505, ls1937]) (d := 8)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls1937_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
