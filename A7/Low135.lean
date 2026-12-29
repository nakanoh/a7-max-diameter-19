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
public import A7.LData014
public import A7.LData017
public import A7.LData018

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_511_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls511, ls522]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_539 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 3 6 5 4 0 2]) 16 :=
  lowBound (l := [ls3, ls511, ls539]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls539_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_568 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls568]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_577 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls3, ls511, ls577]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls511, ls582]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls511, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls511, ls636]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_643 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls511, ls643]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_686 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 6 3 0 5 2 4]) 16 :=
  lowBound (l := [ls3, ls511, ls686]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls686_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_696 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 6 4 0 2 5 3]) 16 :=
  lowBound (l := [ls3, ls511, ls696]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls696_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_703 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 1 6 4 3 2 0 5]) 16 :=
  lowBound (l := [ls3, ls511, ls703]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls703_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls868]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls511, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls931]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls511, ls936]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls940]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls511, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1002 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls511, ls1002]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
