module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData018
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_511_1045 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls511, ls1045]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1045_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1242]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1338]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1357 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 5 4 0 2 6 1]) 16 :=
  lowBound (l := [ls3, ls511, ls1357]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1357_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 3 6 4 2 0 5 1]) 16 :=
  lowBound (l := [ls3, ls511, ls1422]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1599]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1762 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 4 6 1 5 2 0 3]) 16 :=
  lowBound (l := [ls3, ls511, ls1762]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1762_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 2 3 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1951]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls1960]) (d := 9)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_1996 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls511, ls1996]) (d := 8)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls1996_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_2020 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 3 4 1 2 6 0]) 16 :=
  lowBound (l := [ls3, ls511, ls2020]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls2020_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls511, ls2023]) (d := 11)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_511_2159 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 5 2 0 6, perm7 5 6 4 3 2 1 0]) 16 :=
  lowBound (l := [ls3, ls511, ls2159]) (d := 10)
    (lowCons ls3_ok (lowCons ls511_ok (lowCons ls2159_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls517, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_688 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls517, ls688]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls688_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_878 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 3 5 0 6 4 1]) 16 :=
  lowBound (l := [ls3, ls517, ls878]) (d := 8)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls878_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls517, ls880]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_517_892 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 5 0 4 6 2, perm7 2 3 6 1 4 0 5]) 16 :=
  lowBound (l := [ls3, ls517, ls892]) (d := 9)
    (lowCons ls3_ok (lowCons ls517_ok (lowCons ls892_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
