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
public import A7.LData013
public import A7.LData015
public import A7.LData016
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_225_1715 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 4 5 2 6 3 1 0]) 16 :=
  lowBound (l := [ls1, ls225, ls1715]) (d := 7)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls1715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_1948 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls1, ls225, ls1948]) (d := 9)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_2074 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 5 4 2 6 1 3 0]) 16 :=
  lowBound (l := [ls1, ls225, ls2074]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls2074_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_2083 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 5 4 3 2 1 6 0]) 16 :=
  lowBound (l := [ls1, ls225, ls2083]) (d := 7)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls2083_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_372_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 2 4 5 6, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls372, ls423]) (d := 11)
    (lowCons ls1_ok (lowCons ls372_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_372_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 2 4 5 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls372, ls424]) (d := 11)
    (lowCons ls1_ok (lowCons ls372_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_372_843 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 2 4 5 6, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls1, ls372, ls843]) (d := 8)
    (lowCons ls1_ok (lowCons ls372_ok (lowCons ls843_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_372_844 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 2 4 5 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls1, ls372, ls844]) (d := 9)
    (lowCons ls1_ok (lowCons ls372_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_372_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 2 4 5 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls372, ls907]) (d := 11)
    (lowCons ls1_ok (lowCons ls372_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls423]) (d := 9)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls432]) (d := 10)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls567]) (d := 7)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_628 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls1, ls375, ls628]) (d := 9)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_843 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls843]) (d := 7)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls843_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_852 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 2 3 1 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls852]) (d := 8)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls852_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_924 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 2 4 3 0 1 6 5]) 16 :=
  lowBound (l := [ls1, ls375, ls924]) (d := 7)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls924_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_375_2144 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 2 6 5, perm7 5 6 3 2 4 1 0]) 16 :=
  lowBound (l := [ls1, ls375, ls2144]) (d := 8)
    (lowCons ls1_ok (lowCons ls375_ok (lowCons ls2144_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls376, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_427 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls1, ls376, ls427]) (d := 8)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls376, ls433]) (d := 9)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
