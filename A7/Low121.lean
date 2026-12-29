module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData017
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_376_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls376, ls879]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls376, ls880]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls883]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls376, ls887]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_895 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 6 4 1 5 0]) 16 :=
  lowBound (l := [ls3, ls376, ls895]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls895_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_897 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 3 6 5 0 4 1]) 16 :=
  lowBound (l := [ls3, ls376, ls897]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls897_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls907]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls925]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_927 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 3 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls376, ls927]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls927_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls931]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls376, ls936]) (d := 7)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls940]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_965 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 0 3 6 4 1]) 16 :=
  lowBound (l := [ls3, ls376, ls965]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls965_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_979 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 1 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls376, ls979]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls979_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls376, ls984]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls376, ls985]) (d := 10)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls990]) (d := 11)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_995 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 3 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls376, ls995]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls995_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls376, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_376_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 4 5 2 6, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls376, ls999]) (d := 9)
    (lowCons ls3_ok (lowCons ls376_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
