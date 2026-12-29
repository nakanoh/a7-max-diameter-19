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
public import A7.LData010
public import A7.LData012
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_148_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls148, ls636]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls640]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_844 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls844]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls846]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_855 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 1 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls855]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls855_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls864]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls868]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls148, ls879]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls883]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls903]) (d := 10)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls907]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_912 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 1 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls912]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls912_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls925]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_927 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 3 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls148, ls927]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls927_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls931]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls148, ls936]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls940]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls148, ls964]) (d := 9)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_148_979 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 2 5 1 6, perm7 2 5 1 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls148, ls979]) (d := 8)
    (lowCons ls3_ok (lowCons ls148_ok (lowCons ls979_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
