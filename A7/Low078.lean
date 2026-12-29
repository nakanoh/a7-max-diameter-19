module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData013
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData020
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_715 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 6 5 3 2 4 0]) 16 :=
  lowBound (l := [ls3, ls73, ls715]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1171 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 4 5 2 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1171]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1171_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1172 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1172]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1175 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1175]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1177]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1177_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1182 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1182]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1185 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 5 6 0 2 4]) 16 :=
  lowBound (l := [ls3, ls73, ls1185]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1185_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1186]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1189]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1189_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1194 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1194]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1196 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 6 4 5 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1196]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1196_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls73, ls1198]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1212]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1213 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 1 0 5 6 4]) 16 :=
  lowBound (l := [ls3, ls73, ls1213]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1213_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1226 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 4 0 6 5 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1226]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1226_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1231 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1231]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1234]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1242]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1247 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 5 6 4 1 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1247]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1247_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1249 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 3 2 6 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1249]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1249_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
