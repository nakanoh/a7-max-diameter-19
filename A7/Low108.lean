module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData020
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_152_1346 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 5 6 1 2, perm7 3 5 2 0 6 4 1]) 16 :=
  lowBound (l := [ls3, ls152, ls1346]) (d := 9)
    (lowCons ls3_ok (lowCons ls152_ok (lowCons ls1346_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_377 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls3, ls157, ls377]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_378 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls3, ls157, ls378]) (d := 12)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_379 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls3, ls157, ls379]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_380 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 3 5 6 2 4]) 16 :=
  lowBound (l := [ls3, ls157, ls380]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls380_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_381 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 3 6 2 5 4]) 16 :=
  lowBound (l := [ls3, ls157, ls381]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_388 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls3, ls157, ls388]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_389 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls3, ls157, ls389]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_395 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 4 6 5 2 3]) 16 :=
  lowBound (l := [ls3, ls157, ls395]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls395_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_401 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls3, ls157, ls401]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_404 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 0 5 4 6 2 3]) 16 :=
  lowBound (l := [ls3, ls157, ls404]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls404_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_424_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 0 4 5 3 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls157, ls424, ls517]) (d := 8)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls424_ok (lowCons ls517_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_157_424_1541 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 0 4 5 3 6, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls3, ls157, ls424, ls1541]) (d := 7)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls424_ok (lowCons ls1541_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_157_428 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls3, ls157, ls428]) (d := 12)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls157, ls432]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls157, ls447]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_475 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 2 6 4 3 5 0]) 16 :=
  lowBound (l := [ls3, ls157, ls475]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls475_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_483 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 0 4 2 5 6]) 16 :=
  lowBound (l := [ls3, ls157, ls483]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls483_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_504 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 4 0 2 6 5]) 16 :=
  lowBound (l := [ls3, ls157, ls504]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls504_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls157, ls506]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
