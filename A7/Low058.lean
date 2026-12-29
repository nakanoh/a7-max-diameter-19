module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData013
public import A7.LData015
public import A7.LData017
public import A7.LData019
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls925]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_944 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls944]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_964_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls964, ls2132]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_964_2296 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls964, ls2296]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_965 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 6 4 1]) 16 :=
  lowBound (l := [ls3, ls12, ls965]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls965_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_971 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 0 6 4 3 1]) 16 :=
  lowBound (l := [ls3, ls12, ls971]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls971_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_976 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 1 3 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls976]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls976_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_985_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 3 0 4 6 1, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls985, ls2008]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls985_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_985_2011 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 3 0 4 6 1, perm7 5 3 2 4 1 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls985, ls2011]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls985_ok (lowCons ls2011_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_990_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 3 4 0 1 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls990, ls2008]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls990_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_994 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 3 6 1 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls994]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls994_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_995 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 3 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls12, ls995]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls995_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1006 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 4 6 1 3 0]) 16 :=
  lowBound (l := [ls3, ls12, ls1006]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1006_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1010 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 6 0 4 1 3]) 16 :=
  lowBound (l := [ls3, ls12, ls1010]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1010_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1013 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 6 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls12, ls1013]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1013_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1014 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 0 1 4]) 16 :=
  lowBound (l := [ls3, ls12, ls1014]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1014_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1015 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls1015]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1016 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls1016]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1016_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_1345_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 0 4 1 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls1345, ls2132]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1345_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_1345_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 0 4 1 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls1345, ls2368]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1345_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
