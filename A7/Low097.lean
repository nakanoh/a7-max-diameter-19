module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_940 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 5 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls940]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls940_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_944 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls3, ls145, ls944]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 6 1 0 3 5]) 16 :=
  lowBound (l := [ls3, ls145, ls951]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_956 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 4 6 3 5 1 0]) 16 :=
  lowBound (l := [ls3, ls145, ls956]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls956_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls145, ls984]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls145, ls985]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_997 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 5 4 0 3 1 6]) 16 :=
  lowBound (l := [ls3, ls145, ls997]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls997_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1010 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 5 6 0 4 1 3]) 16 :=
  lowBound (l := [ls3, ls145, ls1010]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1010_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1024 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1024]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1024_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1047 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 3 1 0 4 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1047]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1047_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1061 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 4 1 5 3 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1061]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1061_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1062 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 4 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1062]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1062_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1073 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 5 1 4 0 3]) 16 :=
  lowBound (l := [ls3, ls145, ls1073]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1073_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1075 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 2 6 5 3 1 0 4]) 16 :=
  lowBound (l := [ls3, ls145, ls1075]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1075_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1165 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 1 4 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1165]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1165_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1166 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 1 4 0 6 2 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1166]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1166_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1177]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1178 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 1 5 0 6 4 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1178]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1178_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1189]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1189_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1216 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1216]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
