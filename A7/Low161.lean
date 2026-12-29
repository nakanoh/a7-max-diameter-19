module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData018
public import A7.LData019
public import A7.LData023
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_524 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 4 6 0 2]) 16 :=
  lowBound (l := [ls64, ls524]) (d := 10)
    (lowCons ls64_ok (lowCons ls524_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1165 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 0 5 6 2]) 16 :=
  lowBound (l := [ls64, ls1165]) (d := 11)
    (lowCons ls64_ok (lowCons ls1165_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1166 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 0 6 2 5]) 16 :=
  lowBound (l := [ls64, ls1166]) (d := 12)
    (lowCons ls64_ok (lowCons ls1166_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_1167_1215 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 2 0 6 5, perm7 3 2 1 4 0 6 5]) 16 :=
  lowBound (l := [ls64, ls1167, ls1215]) (d := 7)
    (lowCons ls64_ok (lowCons ls1167_ok (lowCons ls1215_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1167_1287 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 2 0 6 5, perm7 3 4 2 1 0 6 5]) 16 :=
  lowBound (l := [ls64, ls1167, ls1287]) (d := 8)
    (lowCons ls64_ok (lowCons ls1167_ok (lowCons ls1287_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls1172, ls1194]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1198 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls64, ls1172, ls1198]) (d := 10)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1220 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls64, ls1172, ls1220]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1221 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 2 1 6 0 5 4]) 16 :=
  lowBound (l := [ls64, ls1172, ls1221]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1221_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls1172, ls1231]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1292 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 4 2 5 6 0 1]) 16 :=
  lowBound (l := [ls64, ls1172, ls1292]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1292_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1295 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 3 4 2 6 5 1 0]) 16 :=
  lowBound (l := [ls64, ls1172, ls1295]) (d := 7)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1295_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1541 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls64, ls1172, ls1541]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1576 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 4 2 1 3 5 6 0]) 16 :=
  lowBound (l := [ls64, ls1172, ls1576]) (d := 7)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1576_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1172_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 5 6 0 2, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls1172, ls1589]) (d := 8)
    (lowCons ls64_ok (lowCons ls1172_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1175_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls1175, ls1194]) (d := 8)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1175_1218 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls64, ls1175, ls1218]) (d := 7)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1175_1223 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 2 1 6 5 4 0]) 16 :=
  lowBound (l := [ls64, ls1175, ls1223]) (d := 9)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1223_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1175_1233 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 2 4 6 0 1 5]) 16 :=
  lowBound (l := [ls64, ls1175, ls1233]) (d := 8)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1233_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_1175_1295 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 3 1 4 6 5 2 0, perm7 3 4 2 6 5 1 0]) 16 :=
  lowBound (l := [ls64, ls1175, ls1295]) (d := 8)
    (lowCons ls64_ok (lowCons ls1175_ok (lowCons ls1295_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
