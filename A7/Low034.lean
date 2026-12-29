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
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_72_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls72, ls448]) (d := 8)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_543 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 4 0 3 2 6 5]) 16 :=
  lowBound (l := [ls1, ls72, ls543]) (d := 9)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_544 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 4 0 3 5 2 6]) 16 :=
  lowBound (l := [ls1, ls72, ls544]) (d := 10)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls544_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls72, ls559]) (d := 9)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_72_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 4 5 6, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls72, ls567]) (d := 11)
    (lowCons ls1_ok (lowCons ls72_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_377 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls1, ls73, ls377]) (d := 8)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_391 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls1, ls73, ls391]) (d := 10)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_425 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls1, ls73, ls425]) (d := 10)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_543 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 4 0 3 2 6 5]) 16 :=
  lowBound (l := [ls1, ls73, ls543]) (d := 9)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls543_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls73, ls558]) (d := 9)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_561 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 0 3 5]) 16 :=
  lowBound (l := [ls1, ls73, ls561]) (d := 8)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls561_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_563 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 5 0 3]) 16 :=
  lowBound (l := [ls1, ls73, ls563]) (d := 8)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls563_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_1532 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls1, ls73, ls1532]) (d := 10)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_1533 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 4 1 3 6 0 2 5]) 16 :=
  lowBound (l := [ls1, ls73, ls1533]) (d := 9)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls1533_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_1545 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 4 1 5 6 0 3 2]) 16 :=
  lowBound (l := [ls1, ls73, ls1545]) (d := 10)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls1545_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_73_1579 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 1 5 6 4, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls73, ls1579]) (d := 9)
    (lowCons ls1_ok (lowCons ls73_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls75, ls372]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_375 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls375]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls375_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_423 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls1, ls75, ls423]) (d := 9)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_75_426 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 3 4 1 6 5, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls1, ls75, ls426]) (d := 8)
    (lowCons ls1_ok (lowCons ls75_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
