module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData018
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_157_1181 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls3, ls157, ls1181]) (d := 12)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1183 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 1 5 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls157, ls1183]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1183_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1220 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 2 1 5 6 0 4]) 16 :=
  lowBound (l := [ls3, ls157, ls1220]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1220_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1225 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 2 4 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls157, ls1225]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1225_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1229 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 2 4 1 6 0 5]) 16 :=
  lowBound (l := [ls3, ls157, ls1229]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1229_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1246 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 2 5 6 1 0 4]) 16 :=
  lowBound (l := [ls3, ls157, ls1246]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1246_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1342 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 5 1 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls157, ls1342]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1342_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_387 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls3, ls158, ls387]) (d := 14)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls387_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_388 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls3, ls158, ls388]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls158, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_401 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls3, ls158, ls401]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_426 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls3, ls158, ls426]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_504 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls3, ls158, ls504]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls158, ls505]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls158, ls516]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls158, ls517]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls158, ls570]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_586 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls3, ls158, ls586]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls586_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_607 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 5 0 4 3 2 6]) 16 :=
  lowBound (l := [ls3, ls158, ls607]) (d := 7)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls607_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls158, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
