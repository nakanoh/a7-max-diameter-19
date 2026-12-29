module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_222_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls400]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls412]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_421 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls421]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls421_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_422 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls422]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls422_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls903]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls1542]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls1554]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls1770]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls1916]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_2071 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls2071]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls2071_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls2276]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_2431 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 6 4 2 3 1 5 0]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls2431]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls2431_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_222_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 4 5 3 1 2 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls3, ls222, ls2492]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls222_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls400]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls412]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls420]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_421 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls421]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls421_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_422 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls422]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls422_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_296_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 5 6 3 4 1 2, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls296, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls296_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
