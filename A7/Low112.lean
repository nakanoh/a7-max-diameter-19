module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData005
public import A7.LData008
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData014
public import A7.LData015
public import A7.LData018
public import A7.LData022
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_158_1247 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 2 5 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1247]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1247_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1278 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 4 1 5 0 6 2]) 16 :=
  lowBound (l := [ls3, ls158, ls1278]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1278_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1335 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 5 1 2 0 6 4]) 16 :=
  lowBound (l := [ls3, ls158, ls1335]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1335_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls158, ls1338]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1543 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 4 1 5 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1543]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1659 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 4 3 5 1 0 6 2]) 16 :=
  lowBound (l := [ls3, ls158, ls1659]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1659_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 4 5 1 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1700]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1891 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 1 3 4 2 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1891]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1891_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls158, ls1936]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1948]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1960 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 2 4 1 3 0 6]) 16 :=
  lowBound (l := [ls3, ls158, ls1960]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1960_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1963 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 2 4 3 1 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1963]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1963_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_2009 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 3 2 1 6 4 0]) 16 :=
  lowBound (l := [ls3, ls158, ls2009]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls2009_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_2011 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 3 2 4 1 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls2011]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls2011_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_2020 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 3 4 1 2 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls2020]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls2020_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_2023 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 3 4 2 1 0 6]) 16 :=
  lowBound (l := [ls3, ls158, ls2023]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls2023_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_2033 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 5 3 6 1 4 2 0]) 16 :=
  lowBound (l := [ls3, ls158, ls2033]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls2033_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_379 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls3, ls160, ls379]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_382 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 0 3 6 4 2 5]) 16 :=
  lowBound (l := [ls3, ls160, ls382]) (d := 8)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls382_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_160_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 2 4 6 1, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls160, ls400]) (d := 9)
    (lowCons ls3_ok (lowCons ls160_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
