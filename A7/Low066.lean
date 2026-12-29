module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData007
public import A7.LData008
public import A7.LData012
public import A7.LData013
public import A7.LData015
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls907]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_910 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 6 3 5 1]) 16 :=
  lowBound (l := [ls3, ls13, ls910]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls910_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_911 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 6 5 1 3]) 16 :=
  lowBound (l := [ls3, ls13, ls911]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls911_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_924 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 0 1 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls924]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls924_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls925]) (d := 12)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_926 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 0 6 5 1]) 16 :=
  lowBound (l := [ls3, ls13, ls926]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls926_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_927 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls927]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls927_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_930 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 5 0 6 1]) 16 :=
  lowBound (l := [ls3, ls13, ls930]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls930_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls931]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_934 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 3 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls934]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls934_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls13, ls936]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls940]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_945 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 5 6 0 3 1]) 16 :=
  lowBound (l := [ls3, ls13, ls945]) (d := 8)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls945_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 6 0 1 5 3]) 16 :=
  lowBound (l := [ls3, ls13, ls948]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_950 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 6 0 5 3 1]) 16 :=
  lowBound (l := [ls3, ls13, ls950]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls950_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_952 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 6 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls952]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls952_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls964]) (d := 14)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_965 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 0 3 6 4 1]) 16 :=
  lowBound (l := [ls3, ls13, ls965]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls965_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_971 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 0 6 4 3 1]) 16 :=
  lowBound (l := [ls3, ls13, ls971]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls971_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_979 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 5 1 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls979]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls979_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
