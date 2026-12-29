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
public import A7.LData014
public import A7.LData019
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_75_1167 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls64, ls75, ls1167]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_1215 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 3 2 1 4 0 6 5]) 16 :=
  lowBound (l := [ls64, ls75, ls1215]) (d := 10)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls1215_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_1281 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 3 4 1 6 0 2 5]) 16 :=
  lowBound (l := [ls64, ls75, ls1281]) (d := 9)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls1281_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_424 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls64, ls80, ls424]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_428 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls64, ls80, ls428]) (d := 9)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_505 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls64, ls80, ls505]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_568 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls64, ls80, ls568]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1216 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls64, ls80, ls1216]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1220 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls64, ls80, ls1220]) (d := 8)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1279 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls64, ls80, ls1279]) (d := 8)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1532 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls64, ls80, ls1532]) (d := 8)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1580 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 4 2 1 5 6 3 0]) 16 :=
  lowBound (l := [ls64, ls80, ls1580]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1580_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls80, ls1589]) (d := 8)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1590 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls64, ls80, ls1590]) (d := 8)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_80_1599 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 5 6 1 4, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls64, ls80, ls1599]) (d := 7)
    (lowCons ls64_ok (lowCons ls80_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_424 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls64, ls145, ls424]) (d := 9)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_568 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls64, ls145, ls568]) (d := 7)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_868 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls64, ls145, ls868]) (d := 7)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_940 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls64, ls145, ls940]) (d := 8)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_997 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls64, ls145, ls997]) (d := 7)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
