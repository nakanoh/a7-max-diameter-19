module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData016
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_372_1015 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls372, ls1015]) (d := 11)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls373, ls421]) (d := 10)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls373, ls432]) (d := 10)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_567 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls3, ls373, ls567]) (d := 8)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls373, ls568]) (d := 9)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_628 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls373, ls628]) (d := 10)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_841 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls3, ls373, ls841]) (d := 11)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls841_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_852 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 2 3 1 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls373, ls852]) (d := 10)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls852_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_1722 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 4 5 3 2 0 6 1]) 16 :=
  lowBound (l := [ls3, ls373, ls1722]) (d := 8)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls1722_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_373_2144 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 5 6 4, perm7 5 6 3 2 4 1 0]) 16 :=
  lowBound (l := [ls3, ls373, ls2144]) (d := 8)
    (lowCons ls3_ok (lowCons ls373_ok (lowCons ls2144_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls376, ls424]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_427 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls3, ls376, ls427]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls435]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_444 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 4 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls444]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls444_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls376, ls447]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls463]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls376, ls505]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls376, ls506]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls507]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls511]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
