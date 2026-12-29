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
public import A7.LData013
public import A7.LData015
public import A7.LData019

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_420_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 3 4 5 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls420, ls2132]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls420_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_421_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 3 5 6 4, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls421, ls2132]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls421_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_421_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 3 5 6 4, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls421, ls2492]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls421_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls423]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls424]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_427 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls1, ls12, ls427]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls447]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_460 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls12, ls460]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_461 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 2 5 3 6 0 4]) 16 :=
  lowBound (l := [ls1, ls12, ls461]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls461_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls12, ls558]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_616_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 5 2 3 4 0 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls616, ls1024]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls616_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_619 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 5 2 4 3 6 0]) 16 :=
  lowBound (l := [ls1, ls12, ls619]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls619_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_620 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls1, ls12, ls620]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_623 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 1 5 2 6 4 3 0]) 16 :=
  lowBound (l := [ls1, ls12, ls623]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls623_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_840_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 3 0 1 4 5 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls840, ls903]) (d := 14)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls840_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_840_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 3 0 1 4 5 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls840, ls964]) (d := 13)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls840_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_843 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls843]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls843_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_846 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls1, ls12, ls846]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_847 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls1, ls12, ls847]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_903_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 1 5 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls903, ls1575]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls903_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
