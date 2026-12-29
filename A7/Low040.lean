module

public import A7.LData000
public import A7.LData002
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData014
public import A7.LData016
public import A7.LData020
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_90_620 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls1, ls90, ls620]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_621 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 2 6 0 4 3]) 16 :=
  lowBound (l := [ls1, ls90, ls621]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls621_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_622 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 2 6 3 0 4]) 16 :=
  lowBound (l := [ls1, ls90, ls622]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls622_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_644 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls1, ls90, ls644]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_655 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls1, ls90, ls655]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_680 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 2 4 5 3 0]) 16 :=
  lowBound (l := [ls1, ls90, ls680]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls680_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_681 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 2 5 0 3 4]) 16 :=
  lowBound (l := [ls1, ls90, ls681]) (d := 9)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls681_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_688 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 3 2 4 0 5]) 16 :=
  lowBound (l := [ls1, ls90, ls688]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls688_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_704 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls1, ls90, ls704]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_715 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 1 6 5 3 2 4 0]) 16 :=
  lowBound (l := [ls1, ls90, ls715]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1171 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 4 5 2 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1171]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1171_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1174 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 4 6 2 0 5]) 16 :=
  lowBound (l := [ls1, ls90, ls1174]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1174_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1175 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1175]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1182 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls1, ls90, ls1182]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1185 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 5 6 0 2 4]) 16 :=
  lowBound (l := [ls1, ls90, ls1185]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1185_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1194 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls1, ls90, ls1194]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls90, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1216 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls1, ls90, ls1216]) (d := 7)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1219 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 1 5 4 6 0]) 16 :=
  lowBound (l := [ls1, ls90, ls1219]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1219_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_90_1224 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 1 6 3, perm7 3 2 4 0 1 6 5]) 16 :=
  lowBound (l := [ls1, ls90, ls1224]) (d := 8)
    (lowCons ls1_ok (lowCons ls90_ok (lowCons ls1224_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
