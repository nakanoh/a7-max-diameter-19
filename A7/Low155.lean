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
public import A7.LData018
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_152_365 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 0 2 4 6 3 5]) 16 :=
  lowBound (l := [ls64, ls152, ls365]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls365_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_421 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls64, ls152, ls421]) (d := 9)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_422 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls64, ls152, ls422]) (d := 9)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_509 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 3 4 2 6 0 5]) 16 :=
  lowBound (l := [ls64, ls152, ls509]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls509_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_529 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls64, ls152, ls529]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_573 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls64, ls152, ls573]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_581 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 4 5 2 6 0 3]) 16 :=
  lowBound (l := [ls64, ls152, ls581]) (d := 7)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls581_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls64, ls152, ls582]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls152, ls1172]) (d := 9)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1175 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls64, ls152, ls1175]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1193 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 1 6 2 5 4 0]) 16 :=
  lowBound (l := [ls64, ls152, ls1193]) (d := 7)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1193_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls152, ls1194]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1198 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls64, ls152, ls1198]) (d := 9)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1217 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 2 1 4 6 5 0]) 16 :=
  lowBound (l := [ls64, ls152, ls1217]) (d := 9)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1217_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1228 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 2 4 1 5 6 0]) 16 :=
  lowBound (l := [ls64, ls152, ls1228]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1228_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1259 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls64, ls152, ls1259]) (d := 7)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_1414 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 3 6 2 5 1 0 4]) 16 :=
  lowBound (l := [ls64, ls152, ls1414]) (d := 8)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls1414_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_364 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 0 2 4 5 6 3]) 16 :=
  lowBound (l := [ls64, ls155, ls364]) (d := 9)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls364_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_365 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 0 2 4 6 3 5]) 16 :=
  lowBound (l := [ls64, ls155, ls365]) (d := 7)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls365_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_155_421 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 6 5 2 1, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls64, ls155, ls421]) (d := 8)
    (lowCons ls64_ok (lowCons ls155_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
