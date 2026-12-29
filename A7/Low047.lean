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
public import A7.LData014
public import A7.LData015
public import A7.LData016

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_376_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls376, ls568]) (d := 9)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_844 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls1, ls376, ls844]) (d := 8)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_845 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls1, ls376, ls845]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls845_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_846 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls1, ls376, ls846]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_853 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 3 1 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls376, ls853]) (d := 8)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls853_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls376, ls907]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_925 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls376, ls925]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_984 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls1, ls376, ls984]) (d := 8)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_985 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls1, ls376, ls985]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_376_1723 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 3 4 5 2 6, perm7 4 5 3 2 1 0 6]) 16 :=
  lowBound (l := [ls1, ls376, ls1723]) (d := 7)
    (lowCons ls1_ok (lowCons ls376_ok (lowCons ls1723_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_390_427 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 2 6 3, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls1, ls390, ls427]) (d := 10)
    (lowCons ls1_ok (lowCons ls390_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_390_504 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 2 6 3, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls1, ls390, ls504]) (d := 9)
    (lowCons ls1_ok (lowCons ls390_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_390_906 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 2 6 3, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls1, ls390, ls906]) (d := 9)
    (lowCons ls1_ok (lowCons ls390_ok (lowCons ls906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_390_1357 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 2 6 3, perm7 3 5 4 0 2 6 1]) 16 :=
  lowBound (l := [ls1, ls390, ls1357]) (d := 7)
    (lowCons ls1_ok (lowCons ls390_ok (lowCons ls1357_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls391, ls424]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_432 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls391, ls432]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls391, ls433]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_853 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 2 3 1 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls391, ls853]) (d := 11)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls853_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls391, ls907]) (d := 9)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_391_910 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 1 0 4 5 3 2 6, perm7 2 4 0 6 3 5 1]) 16 :=
  lowBound (l := [ls1, ls391, ls910]) (d := 7)
    (lowCons ls1_ok (lowCons ls391_ok (lowCons ls910_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
