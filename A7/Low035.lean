module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData013
public import A7.LData016
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_75_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls432]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_447 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls447]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_480 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls480]) (d := 10)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_495 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 3 2 4 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls495]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls495_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_504 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls504]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls75, ls505]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_517 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls1, ls75, ls517]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_552 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 4 2 0 3 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls552]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls552_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_560 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls1, ls75, ls560]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls567]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_620 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls1, ls75, ls620]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_627 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls1, ls75, ls627]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_795 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 1 3 4 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls795]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls795_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_800 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 1 3 5 6 0 4]) 16 :=
  lowBound (l := [ls1, ls75, ls800]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls800_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_810 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls75, ls810]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_826 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls1, ls75, ls826]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls75, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_843 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls843]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls843_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_847 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls1, ls75, ls847]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_867 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 2 3 4 1 0 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls867]) (d := 7)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls867_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
