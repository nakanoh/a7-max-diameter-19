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
public import A7.LData018
public import A7.LData021
public import A7.LData022
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_899 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 6 5 4 1 0]) 16 :=
  lowBound (l := [ls3, ls505, ls899]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls899_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls925]) (d := 11)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_926 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 3 0 6 5 1]) 16 :=
  lowBound (l := [ls3, ls505, ls926]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls926_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_927 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 3 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls927]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls927_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_928 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 3 1 5 6 0]) 16 :=
  lowBound (l := [ls3, ls505, ls928]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls928_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_931 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 3 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls931]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls931_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls505, ls936]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_944 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls3, ls505, ls944]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 6 0 1 5 3]) 16 :=
  lowBound (l := [ls3, ls505, ls948]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_951 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 6 1 0 3 5]) 16 :=
  lowBound (l := [ls3, ls505, ls951]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls951_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_952 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 6 1 3 5 0]) 16 :=
  lowBound (l := [ls3, ls505, ls952]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls952_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_956 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 4 6 3 5 1 0]) 16 :=
  lowBound (l := [ls3, ls505, ls956]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls956_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_984 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 3 0 1 4 6]) 16 :=
  lowBound (l := [ls3, ls505, ls984]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls984_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_985 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls3, ls505, ls985]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_987 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 3 1 0 6 4]) 16 :=
  lowBound (l := [ls3, ls505, ls987]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls987_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls990]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls990_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls505, ls999]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1013 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 6 1 4 3 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1013]) (d := 10)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1013_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1015 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls505, ls1015]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_1044 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 6 3 0 1 5 4]) 16 :=
  lowBound (l := [ls3, ls505, ls1044]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls1044_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
