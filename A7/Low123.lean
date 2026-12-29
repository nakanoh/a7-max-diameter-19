module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData018
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_378_691 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 6 3 4 2 5 0]) 16 :=
  lowBound (l := [ls3, ls378, ls691]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls691_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_695 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls3, ls378, ls695]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_719 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 1 6 5 4 3 2 0]) 16 :=
  lowBound (l := [ls3, ls378, ls719]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls719_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls378, ls846]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_855 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 1 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls378, ls855]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls855_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls378, ls864]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls868]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_869 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 4 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls378, ls869]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls869_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls378, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_873 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 4 6 0 5 1]) 16 :=
  lowBound (l := [ls3, ls378, ls873]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls873_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_878 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 5 0 6 4 1]) 16 :=
  lowBound (l := [ls3, ls378, ls878]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls878_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls378, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls883]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_896 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 6 4 5 0 1]) 16 :=
  lowBound (l := [ls3, ls378, ls896]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls896_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_899 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 3 6 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls378, ls899]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls899_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_979 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 5 1 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls378, ls979]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls979_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls378, ls984]) (d := 10)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls378, ls990]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_1045 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls378, ls1045]) (d := 8)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls1045_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_378_1299 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 3 4 5 1 0 2 6]) 16 :=
  lowBound (l := [ls3, ls378, ls1299]) (d := 12)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls1299_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
