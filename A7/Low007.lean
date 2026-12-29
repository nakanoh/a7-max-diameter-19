module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_296_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls1575]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls1916]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls1936]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_372_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls372, ls420]) (d := 14)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls372_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_372_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls372, ls840]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls372_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_387_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 0 4 3 2 5 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls387, ls903]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls387_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_400_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 0 5 3 4 2 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls400, ls964]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls400_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_400_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 0 5 3 4 2 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls3, ls400, ls1024]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls400_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls432]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls447]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_460 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls460]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_504 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls504]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls505]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_517 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls1, ls3, ls517]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls567]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls568]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls1, ls3, ls582]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_584 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls584]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_3_628 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls628]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
