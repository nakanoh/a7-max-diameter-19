module

public import A7.LData000
public import A7.LData001
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData016
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_1004 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 4 3 6 1 0]) 16 :=
  lowBound (l := [ls1, ls30, ls1004]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1004_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1014 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 6 3 0 1 4]) 16 :=
  lowBound (l := [ls1, ls30, ls1014]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1014_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1015 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls1, ls30, ls1015]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1024]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1024_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1028 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 0 4 5 3 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1028]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1028_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1046 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 3 0 5 4 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1046]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1046_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1062 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 4 3 0 1 5]) 16 :=
  lowBound (l := [ls1, ls30, ls1062]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1062_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1063 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 4 3 1 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls1063]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1063_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1064 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 4 3 5 0 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1064]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1064_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1074 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 5 3 0 4 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1074]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1074_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1075 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 6 5 3 1 0 4]) 16 :=
  lowBound (l := [ls1, ls30, ls1075]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1075_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls1710]) (d := 13)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1710_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1713 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 5 2 6 0 3 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1713]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1713_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1715 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 5 2 6 3 1 0]) 16 :=
  lowBound (l := [ls1, ls30, ls1715]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1723 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 5 3 2 1 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls1723]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1723_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1770]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1770_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1774 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 6 2 5 1 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls1774]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1774_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1775 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 6 2 5 3 0 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1775]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1775_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_1784 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 4 6 3 2 5 0 1]) 16 :=
  lowBound (l := [ls1, ls30, ls1784]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls1784_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_63_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 1 4 3 5 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls63, ls372]) (d := 16)
    (lowCons ls1_ok (lowCons ls63_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
