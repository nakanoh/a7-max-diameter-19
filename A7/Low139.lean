module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData011
public import A7.LData012
public import A7.LData018
public import A7.LData019
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_64_1161 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 6 0 4 5]) 16 :=
  lowBound (l := [ls16, ls64, ls1161]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1161_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1163 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 2 6 5 0 4]) 16 :=
  lowBound (l := [ls16, ls64, ls1163]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1163_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1167 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls16, ls64, ls1167]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1172 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls16, ls64, ls1172]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1175 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls16, ls64, ls1175]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1193 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 6 2 5 4 0]) 16 :=
  lowBound (l := [ls16, ls64, ls1193]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1193_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1194 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls16, ls64, ls1194]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1198 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls16, ls64, ls1198]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1520 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 4 1 2 5 6 0 3]) 16 :=
  lowBound (l := [ls16, ls64, ls1520]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1520_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1522 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 4 1 2 6 3 0 5]) 16 :=
  lowBound (l := [ls16, ls64, ls1522]) (d := 8)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1535 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls16, ls64, ls1535]) (d := 9)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1535_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_64_1546 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 5 6 3, perm7 4 1 5 6 2 0 3]) 16 :=
  lowBound (l := [ls16, ls64, ls1546]) (d := 7)
    (lowCons ls16_ok (lowCons ls64_ok (lowCons ls1546_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_364 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 1 0 2 4 5 6 3]) 16 :=
  lowBound (l := [ls16, ls65, ls364]) (d := 8)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls364_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_365 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 1 0 2 4 6 3 5]) 16 :=
  lowBound (l := [ls16, ls65, ls365]) (d := 10)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls365_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_368 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 1 0 2 5 6 4 3]) 16 :=
  lowBound (l := [ls16, ls65, ls368]) (d := 8)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls368_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_785 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 2 1 0 4 6 3 5]) 16 :=
  lowBound (l := [ls16, ls65, ls785]) (d := 9)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls785_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_788 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 2 1 0 5 6 4 3]) 16 :=
  lowBound (l := [ls16, ls65, ls788]) (d := 8)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls788_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_1156 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 3 1 2 4 5 6 0]) 16 :=
  lowBound (l := [ls16, ls65, ls1156]) (d := 7)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls1156_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_1157 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 3 1 2 4 6 0 5]) 16 :=
  lowBound (l := [ls16, ls65, ls1157]) (d := 7)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls1157_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_65_1158 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 4 6 3 5, perm7 3 1 2 5 0 6 4]) 16 :=
  lowBound (l := [ls16, ls65, ls1158]) (d := 7)
    (lowCons ls16_ok (lowCons ls65_ok (lowCons ls1158_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
