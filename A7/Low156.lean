module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData020
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_155_422 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls64, ls155, ls422]) (d := 8)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_505 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls64, ls155, ls505]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_514 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 3 4 6 2 5 0]) 16 :=
  lowBound (l := [ls64, ls155, ls514]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls514_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_573 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls64, ls155, ls573]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_577 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 4 5 0 3 2 6]) 16 :=
  lowBound (l := [ls64, ls155, ls577]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls64, ls155, ls582]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls155, ls1172]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1175 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls64, ls155, ls1175]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1193 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 1 6 2 5 4 0]) 16 :=
  lowBound (l := [ls64, ls155, ls1193]) (d := 8)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1193_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls155, ls1194]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1198 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls64, ls155, ls1198]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1216 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 2 1 4 5 0 6]) 16 :=
  lowBound (l := [ls64, ls155, ls1216]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1216_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls155, ls1231]) (d := 8)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1248 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 2 6 0 1 5 4]) 16 :=
  lowBound (l := [ls64, ls155, ls1248]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1248_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1279 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 4 1 5 2 0 6]) 16 :=
  lowBound (l := [ls64, ls155, ls1279]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1279_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_1409 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 3 6 2 1 5 4 0]) 16 :=
  lowBound (l := [ls64, ls155, ls1409]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls1409_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_161_428 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 5 2 6 1 4, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls64, ls161, ls428]) (d := 11)
    (lowCons ls64_ok (lowCons ls161_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_161_1220 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 5 2 6 1 4, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls64, ls161, ls1220]) (d := 9)
    (lowCons ls64_ok (lowCons ls161_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_162_1217 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 5 4 1 6 2, perm7 3 2 1 4 6 5 0]) 16 :=
  lowBound (l := [ls64, ls162, ls1217]) (d := 9)
    (lowCons ls64_ok (lowCons ls162_ok (lowCons ls1217_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_364_1167 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 0 2 4 5 6 3, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls64, ls364, ls1167]) (d := 8)
    (lowCons ls64_ok (lowCons ls364_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
