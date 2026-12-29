module

public import A7.LData000
public import A7.LData001
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_160_407 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 0 5 6 4 3 2]) 16 :=
  lowBound (l := [ls3, ls160, ls407]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls407_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_427 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls3, ls160, ls427]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_430 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 2 0 6 4 3 5]) 16 :=
  lowBound (l := [ls3, ls160, ls430]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls430_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls160, ls432]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_460 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls460]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_472 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 2 6 3 4 0 5]) 16 :=
  lowBound (l := [ls3, ls160, ls472]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls472_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_480 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls3, ls160, ls480]) (d := 7)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls160, ls517]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 3 5 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls160, ls527]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls527_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_529 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls3, ls160, ls529]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_539 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 3 6 5 4 0 2]) 16 :=
  lowBound (l := [ls3, ls160, ls539]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls539_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_604 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 0 3 4 6 2]) 16 :=
  lowBound (l := [ls3, ls160, ls604]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_628 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls160, ls628]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls160, ls635]) (d := 7)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_650 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 6 0 4 3 2]) 16 :=
  lowBound (l := [ls3, ls160, ls650]) (d := 7)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls650_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls160, ls653]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_656 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 5 6 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls160, ls656]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls656_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_664 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 0 3 4 2 5]) 16 :=
  lowBound (l := [ls3, ls160, ls664]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls664_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_688 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls160, ls688]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls688_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_695 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls3, ls160, ls695]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
