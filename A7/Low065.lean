module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData014
public import A7.LData017
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_852 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 1 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls852]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls852_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_855 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 1 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls855]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls855_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls864]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_865 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 0 5 6 1]) 16 :=
  lowBound (l := [ls3, ls13, ls865]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls865_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls868]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_869 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls869]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls869_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls870]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_873 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 4 6 0 5 1]) 16 :=
  lowBound (l := [ls3, ls13, ls873]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls873_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_878 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 5 0 6 4 1]) 16 :=
  lowBound (l := [ls3, ls13, ls878]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls878_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls879]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls13, ls880]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls13, ls883]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls13, ls887]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_895 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 6 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls13, ls895]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls895_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_896 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 6 4 5 0 1]) 16 :=
  lowBound (l := [ls3, ls13, ls896]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls896_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_897 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 6 5 0 4 1]) 16 :=
  lowBound (l := [ls3, ls13, ls897]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls897_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_899 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 6 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls13, ls899]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls899_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls903]) (d := 15)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_904 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 3 5 6 1]) 16 :=
  lowBound (l := [ls3, ls13, ls904]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls904_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_905 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 4 0 3 6 1 5]) 16 :=
  lowBound (l := [ls3, ls13, ls905]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls905_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
