module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData023

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_166_377 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls3, ls166, ls377]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_382 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 3 6 4 2 5]) 16 :=
  lowBound (l := [ls3, ls166, ls382]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls382_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls166, ls387]) (d := 11)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_395 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 0 4 6 5 2 3]) 16 :=
  lowBound (l := [ls3, ls166, ls395]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls395_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_480 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 3 0 2 4 6 5]) 16 :=
  lowBound (l := [ls3, ls166, ls480]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls480_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls166, ls506]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls166, ls516]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_521 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 3 5 2 6 4 0]) 16 :=
  lowBound (l := [ls3, ls166, ls521]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls521_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 3 5 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls166, ls527]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls527_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_565 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 3 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls166, ls565]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls565_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls166, ls570]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls166, ls579]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls166, ls584]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls166, ls591]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 1 4 6 3 0 2 5]) 16 :=
  lowBound (l := [ls3, ls166, ls594]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls166, ls1186]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls166, ls1212]) (d := 11)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1212_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls166, ls1218]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1230 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 4 5 0 6 1]) 16 :=
  lowBound (l := [ls3, ls166, ls1230]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1230_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1234 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 4 6 1 5 0]) 16 :=
  lowBound (l := [ls3, ls166, ls1234]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1234_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
