module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData019
public import A7.LData021
public import A7.LData022
public import A7.LData023
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_508_594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 1 4 6 3 0 2 5]) 16 :=
  lowBound (l := [ls3, ls508, ls594]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls508, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_699 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 1 6 4 2 0 3 5]) 16 :=
  lowBound (l := [ls3, ls508, ls699]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls699_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls508, ls868]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_947 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 2 4 5 6 3 1 0]) 16 :=
  lowBound (l := [ls3, ls508, ls947]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls947_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_1253 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 3 2 6 1 5 0 4]) 16 :=
  lowBound (l := [ls3, ls508, ls1253]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls1253_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_1311 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 3 4 6 1 0 5 2]) 16 :=
  lowBound (l := [ls3, ls508, ls1311]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls1311_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_1590 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 4 2 3 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls508, ls1590]) (d := 8)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls1590_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_508_1963 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 2 5 6 0, perm7 5 2 4 3 1 6 0]) 16 :=
  lowBound (l := [ls3, ls508, ls1963]) (d := 9)
    (lowCons ls3_ok (lowCons ls508_ok (lowCons ls1963_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls510, ls584]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls510, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_698 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 1 6 4 0 5 3 2]) 16 :=
  lowBound (l := [ls3, ls510, ls698]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls698_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_933 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 2 4 3 6 0 1 5]) 16 :=
  lowBound (l := [ls3, ls510, ls933]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls933_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_1064 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 2 6 4 3 5 0 1]) 16 :=
  lowBound (l := [ls3, ls510, ls1064]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls1064_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_1254 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 3 2 6 4 0 5 1]) 16 :=
  lowBound (l := [ls3, ls510, ls1254]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls1254_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls510, ls1338]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls510, ls1370]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_1614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 4 2 6 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls510, ls1614]) (d := 9)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls1614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_510_2059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 0 6 2, perm7 5 4 1 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls510, ls2059]) (d := 8)
    (lowCons ls3_ok (lowCons ls510_ok (lowCons ls2059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_514 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 3 4 6 2 5 0]) 16 :=
  lowBound (l := [ls3, ls511, ls514]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls514_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
