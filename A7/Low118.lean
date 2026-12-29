module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData012
public import A7.LData013
public import A7.LData019
public import A7.LData021
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_166_1242 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls166, ls1242]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1249 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 2 6 0 4 1 5]) 16 :=
  lowBound (l := [ls3, ls166, ls1249]) (d := 9)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1249_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1338 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls166, ls1338]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_166_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 6 2 4 1, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls166, ls1370]) (d := 8)
    (lowCons ls3_ok (lowCons ls166_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls372, ls421]) (d := 13)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_428 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls3, ls372, ls428]) (d := 13)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_510 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 3 4 5 0 6 2]) 16 :=
  lowBound (l := [ls3, ls372, ls510]) (d := 11)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls510_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_524 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 3 5 4 6 0 2]) 16 :=
  lowBound (l := [ls3, ls372, ls524]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls524_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_526 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 3 5 6 2 0 4]) 16 :=
  lowBound (l := [ls3, ls372, ls526]) (d := 9)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls526_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls372, ls582]) (d := 13)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls372, ls584]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls372, ls644]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_659 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 1 5 6 4 3 0 2]) 16 :=
  lowBound (l := [ls3, ls372, ls659]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls659_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_848 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 3 0 5 6 1 4]) 16 :=
  lowBound (l := [ls3, ls372, ls848]) (d := 9)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls848_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_938 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 4 5 0 6 1 3]) 16 :=
  lowBound (l := [ls3, ls372, ls938]) (d := 9)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls938_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_944 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls3, ls372, ls944]) (d := 11)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_992 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 5 3 4 6 0 1]) 16 :=
  lowBound (l := [ls3, ls372, ls992]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls992_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_994 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 5 3 6 1 0 4]) 16 :=
  lowBound (l := [ls3, ls372, ls994]) (d := 9)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls994_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_1004 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 5 4 3 6 1 0]) 16 :=
  lowBound (l := [ls3, ls372, ls1004]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls1004_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_372_1014 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 2 4 5 6, perm7 2 5 6 3 0 1 4]) 16 :=
  lowBound (l := [ls3, ls372, ls1014]) (d := 10)
    (lowCons ls3_ok (lowCons ls372_ok (lowCons ls1014_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
