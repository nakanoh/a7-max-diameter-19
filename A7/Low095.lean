module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData014
public import A7.LData015
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_389 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls3, ls145, ls389]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls145, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_401 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls3, ls145, ls401]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_412 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls3, ls145, ls412]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls412_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls145, ls424]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_430 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 2 0 6 4 3 5]) 16 :=
  lowBound (l := [ls3, ls145, ls430]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls430_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_475 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 2 6 4 3 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls475]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls475_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_504 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls3, ls145, ls504]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls145, ls505]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls145, ls506]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls145, ls516]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls145, ls517]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls145, ls528]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls145, ls529]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls568]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls145, ls591]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 4 6 5 3 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls599]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls631]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls145, ls635]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 5 4 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls647]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls647_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
