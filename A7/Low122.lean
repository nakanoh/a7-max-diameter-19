module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_376_1007 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 4 6 3 0 1]) 16 :=
  lowBound (l := [ls3, ls376, ls1007]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1007_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1015 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls376, ls1015]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1017 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 6 4 0 3 1]) 16 :=
  lowBound (l := [ls3, ls376, ls1017]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1017_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1044 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 6 3 0 1 5 4]) 16 :=
  lowBound (l := [ls3, ls376, ls1044]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1044_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1075 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 6 5 3 1 0 4]) 16 :=
  lowBound (l := [ls3, ls376, ls1075]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1075_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls376, ls1299]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls1362]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls376, ls1737]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_424 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls3, ls378, ls424]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_425 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls3, ls378, ls425]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_435 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls378, ls435]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls435_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_463 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 2 5 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls463]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls463_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls378, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls378, ls507]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_509 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 4 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls378, ls509]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls509_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_511 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls511]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls511_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls378, ls517]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls378, ls522]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_534 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 3 6 4 0 5 2]) 16 :=
  lowBound (l := [ls3, ls378, ls534]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls534_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
