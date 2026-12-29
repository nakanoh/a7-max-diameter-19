module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData018
public import A7.LData023
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_1301 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 1 6 0 2]) 16 :=
  lowBound (l := [ls64, ls1301]) (d := 10)
    (lowCons ls64_ok (lowCons ls1301_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1302 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 2 0 6 1]) 16 :=
  lowBound (l := [ls64, ls1302]) (d := 11)
    (lowCons ls64_ok (lowCons ls1302_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1303 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 2 1 0 6]) 16 :=
  lowBound (l := [ls64, ls1303]) (d := 10)
    (lowCons ls64_ok (lowCons ls1303_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1304 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 2 6 1 0]) 16 :=
  lowBound (l := [ls64, ls1304]) (d := 10)
    (lowCons ls64_ok (lowCons ls1304_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1306 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 6 1 2 0]) 16 :=
  lowBound (l := [ls64, ls1306]) (d := 10)
    (lowCons ls64_ok (lowCons ls1306_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1307 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 5 6 2 0 1]) 16 :=
  lowBound (l := [ls64, ls1307]) (d := 10)
    (lowCons ls64_ok (lowCons ls1307_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1313 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 6 1 5 2 0]) 16 :=
  lowBound (l := [ls64, ls1313]) (d := 12)
    (lowCons ls64_ok (lowCons ls1313_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1318 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 4 6 5 1 0 2]) 16 :=
  lowBound (l := [ls64, ls1318]) (d := 11)
    (lowCons ls64_ok (lowCons ls1318_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_74_558 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 3 1 6 4 5, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls73, ls74, ls558]) (d := 9)
    (lowCons ls73_ok (lowCons ls74_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_152_558 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 0 3 4 5 6 1 2, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls73, ls90, ls152, ls558]) (d := 7)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls152_ok (lowCons ls558_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_73_90_489 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 0 6 2 4 5]) 16 :=
  lowBound (l := [ls73, ls90, ls489]) (d := 9)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls489_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_493_558 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 2 0 5 6 4, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls73, ls90, ls493, ls558]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls493_ok (lowCons ls558_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_73_90_493_813 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 2 0 5 6 4, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls73, ls90, ls493, ls813]) (d := 7)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls493_ok (lowCons ls813_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_73_90_494 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls73, ls90, ls494]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls494_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_517 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls73, ls90, ls517]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_528 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls73, ls90, ls528]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_608 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 0 4 6 3 2]) 16 :=
  lowBound (l := [ls73, ls90, ls608]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls608_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_680 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 2 4 5 3 0]) 16 :=
  lowBound (l := [ls73, ls90, ls680]) (d := 9)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls680_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_695 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls73, ls90, ls695]) (d := 7)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_90_1245 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 5 6 0 4 1]) 16 :=
  lowBound (l := [ls73, ls90, ls1245]) (d := 8)
    (lowCons ls73_ok (lowCons ls90_ok (lowCons ls1245_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
