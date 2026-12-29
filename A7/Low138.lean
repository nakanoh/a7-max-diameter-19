module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData018
public import A7.LData019
public import A7.LData023
public import A7.LData024
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_522_1437 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 4 0 2 6, perm7 3 6 5 4 0 2 1]) 16 :=
  lowBound (l := [ls3, ls522, ls1437]) (d := 10)
    (lowCons ls3_ok (lowCons ls522_ok (lowCons ls1437_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_523 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 4 2 6 0]) 16 :=
  lowBound (l := [ls3, ls523]) (d := 15)
    (lowCons ls3_ok (lowCons ls523_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_525 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 6 0 4 2]) 16 :=
  lowBound (l := [ls3, ls525]) (d := 15)
    (lowCons ls3_ok (lowCons ls525_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_1296_1357 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 0 1 6 2, perm7 3 5 4 0 2 6 1]) 16 :=
  lowBound (l := [ls3, ls1296, ls1357]) (d := 9)
    (lowCons ls3_ok (lowCons ls1296_ok (lowCons ls1357_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_1296_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 0 1 6 2, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls1296, ls1370]) (d := 10)
    (lowCons ls3_ok (lowCons ls1296_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_1298 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 0 6 2 1]) 16 :=
  lowBound (l := [ls3, ls1298]) (d := 16)
    (lowCons ls3_ok (lowCons ls1298_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_1299_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 1 0 2 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls1299, ls1362]) (d := 10)
    (lowCons ls3_ok (lowCons ls1299_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_1300 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 1 2 6 0]) 16 :=
  lowBound (l := [ls3, ls1300]) (d := 15)
    (lowCons ls3_ok (lowCons ls1300_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_1301 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 1 6 0 2]) 16 :=
  lowBound (l := [ls3, ls1301]) (d := 14)
    (lowCons ls3_ok (lowCons ls1301_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_3_1304 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 3 4 5 2 6 1 0]) 16 :=
  lowBound (l := [ls3, ls1304]) (d := 16)
    (lowCons ls3_ok (lowCons ls1304_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_64_364 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 1 0 2 4 5 6 3]) 16 :=
  lowBound (l := [ls16, ls64, ls364]) (d := 9)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls364_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_365 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 1 0 2 4 6 3 5]) 16 :=
  lowBound (l := [ls16, ls64, ls365]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls365_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_368 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 1 0 2 5 6 4 3]) 16 :=
  lowBound (l := [ls16, ls64, ls368]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls368_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_784 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 2 1 0 4 5 6 3]) 16 :=
  lowBound (l := [ls16, ls64, ls784]) (d := 9)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls784_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_785 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 2 1 0 4 6 3 5]) 16 :=
  lowBound (l := [ls16, ls64, ls785]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls785_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_788 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 2 1 0 5 6 4 3]) 16 :=
  lowBound (l := [ls16, ls64, ls788]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls788_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1156 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 4 5 6 0]) 16 :=
  lowBound (l := [ls16, ls64, ls1156]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1156_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1157 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 4 6 0 5]) 16 :=
  lowBound (l := [ls16, ls64, ls1157]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1157_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1158 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 5 0 6 4]) 16 :=
  lowBound (l := [ls16, ls64, ls1158]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1158_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1160 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 5 6 4 0]) 16 :=
  lowBound (l := [ls16, ls64, ls1160]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1160_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
