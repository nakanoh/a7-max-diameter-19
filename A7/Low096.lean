module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData016
public import A7.LData017
public import A7.LData018
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_657 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 5 6 4 0 2 3]) 16 :=
  lowBound (l := [ls3, ls145, ls657]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls657_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_688 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls688]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls688_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 6 4 2 3 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls700]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_705 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 1 6 4 5 0 2 3]) 16 :=
  lowBound (l := [ls3, ls145, ls705]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls705_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls145, ls840]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_841 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls3, ls145, ls841]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls841_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_845 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls3, ls145, ls845]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls845_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_849 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 0 6 1 5 4]) 16 :=
  lowBound (l := [ls3, ls145, ls849]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls849_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_867 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 4 1 0 6 5]) 16 :=
  lowBound (l := [ls3, ls145, ls867]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls867_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls868]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_869 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 4 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls869]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls869_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls145, ls879]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls880]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls883]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls145, ls887]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_891 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 6 1 0 5 4]) 16 :=
  lowBound (l := [ls3, ls145, ls891]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls891_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_892 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 3 6 1 4 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls892]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls3, ls145, ls903]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_915 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 1 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls145, ls915]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls915_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_928 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 3 1 5 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls928]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls928_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
