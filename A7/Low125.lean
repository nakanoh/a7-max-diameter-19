module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData015
public import A7.LData016
public import A7.LData017
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_432_460 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls3, ls432, ls460]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls432, ls517]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_526 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 3 5 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls432, ls526]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls526_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 3 5 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls432, ls527]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls527_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_576 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 4 5 0 2 6 3]) 16 :=
  lowBound (l := [ls3, ls432, ls576]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls576_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls432, ls579]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_604 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 0 3 4 6 2]) 16 :=
  lowBound (l := [ls3, ls432, ls604]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_628 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 3 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls432, ls628]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls628_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls432, ls635]) (d := 10)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls432, ls640]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_650 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 6 0 4 3 2]) 16 :=
  lowBound (l := [ls3, ls432, ls650]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls650_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls432, ls653]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_654 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 6 3 0 4 2]) 16 :=
  lowBound (l := [ls3, ls432, ls654]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls654_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_655 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls3, ls432, ls655]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_656 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 1 5 6 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls432, ls656]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls656_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls432, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls432, ls880]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls432, ls883]) (d := 9)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls432, ls887]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_432_943 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 3 0 4 6 5, perm7 2 4 5 3 1 6 0]) 16 :=
  lowBound (l := [ls3, ls432, ls943]) (d := 8)
    (lowCons ls3_ok (lowCons ls432_ok (lowCons ls943_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
