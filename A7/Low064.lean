module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_13_506 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls506]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls506_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_507 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 4 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls507]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls507_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_509 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 4 2 6 0 5]) 16 :=
  lowBound (l := [ls3, ls13, ls509]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls509_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_513 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 4 6 0 2 5]) 16 :=
  lowBound (l := [ls3, ls13, ls513]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls513_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls13, ls517]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_519 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 5 2 0 6 4]) 16 :=
  lowBound (l := [ls3, ls13, ls519]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls519_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls13, ls522]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_526 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 5 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls13, ls526]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls526_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_534 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 6 4 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls534]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls534_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_539 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 3 6 5 4 0 2]) 16 :=
  lowBound (l := [ls3, ls13, ls539]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls539_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_558 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls3, ls13, ls558]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_567 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls3, ls13, ls567]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_573 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls3, ls13, ls573]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls13, ls840]) (d := 14)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_841 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls3, ls13, ls841]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls841_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_844 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls3, ls13, ls844]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_845 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls3, ls13, ls845]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls845_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls13, ls846]) (d := 10)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_847 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls3, ls13, ls847]) (d := 11)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_13_851 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 5 4 6, perm7 2 3 0 6 5 4 1]) 16 :=
  lowBound (l := [ls3, ls13, ls851]) (d := 9)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls851_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
