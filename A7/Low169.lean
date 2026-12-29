module

public import A7.LData001
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData015
public import A7.LData017
public import A7.LData019
public import A7.LData021
public import A7.LData023
public import A7.LData024
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_373_452 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 2 4 5 6 0 3]) 16 :=
  lowBound (l := [ls373, ls452]) (d := 10)
    (lowCons ls373_ok (lowCons ls452_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_571 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 4 3 5 2 6 0]) 16 :=
  lowBound (l := [ls373, ls571]) (d := 12)
    (lowCons ls373_ok (lowCons ls571_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_585 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 4 5 6 0 2 3]) 16 :=
  lowBound (l := [ls373, ls585]) (d := 10)
    (lowCons ls373_ok (lowCons ls585_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_586 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls373, ls586]) (d := 11)
    (lowCons ls373_ok (lowCons ls586_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_856 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 3 1 4 5 6 0]) 16 :=
  lowBound (l := [ls373, ls856]) (d := 10)
    (lowCons ls373_ok (lowCons ls856_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_871 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 3 4 5 1 6 0]) 16 :=
  lowBound (l := [ls373, ls871]) (d := 10)
    (lowCons ls373_ok (lowCons ls871_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_906 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls373, ls906]) (d := 10)
    (lowCons ls373_ok (lowCons ls906_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_919 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 1 5 3 6 0]) 16 :=
  lowBound (l := [ls373, ls919]) (d := 9)
    (lowCons ls373_ok (lowCons ls919_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_939 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 5 1 0 6 3]) 16 :=
  lowBound (l := [ls373, ls939]) (d := 11)
    (lowCons ls373_ok (lowCons ls939_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_945 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 5 6 0 3 1]) 16 :=
  lowBound (l := [ls373, ls945]) (d := 10)
    (lowCons ls373_ok (lowCons ls945_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_946 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 5 6 1 0 3]) 16 :=
  lowBound (l := [ls373, ls946]) (d := 10)
    (lowCons ls373_ok (lowCons ls946_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_947 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 2 4 5 6 3 1 0]) 16 :=
  lowBound (l := [ls373, ls947]) (d := 11)
    (lowCons ls373_ok (lowCons ls947_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_437 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 3 4 6 0 5]) 16 :=
  lowBound (l := [ls436, ls437]) (d := 12)
    (lowCons ls436_ok (lowCons ls437_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_438 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 3 5 0 6 4]) 16 :=
  lowBound (l := [ls436, ls438]) (d := 9)
    (lowCons ls436_ok (lowCons ls438_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_441 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 3 6 0 4 5]) 16 :=
  lowBound (l := [ls436, ls441]) (d := 12)
    (lowCons ls436_ok (lowCons ls441_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_445 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 4 0 5 6 3]) 16 :=
  lowBound (l := [ls436, ls445]) (d := 10)
    (lowCons ls436_ok (lowCons ls445_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_446 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 4 0 6 3 5]) 16 :=
  lowBound (l := [ls436, ls446]) (d := 9)
    (lowCons ls436_ok (lowCons ls446_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_452 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 4 5 6 0 3]) 16 :=
  lowBound (l := [ls436, ls452]) (d := 10)
    (lowCons ls436_ok (lowCons ls452_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_454 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 4 6 3 0 5]) 16 :=
  lowBound (l := [ls436, ls454]) (d := 10)
    (lowCons ls436_ok (lowCons ls454_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_462 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 5 4 0 6 3]) 16 :=
  lowBound (l := [ls436, ls462]) (d := 10)
    (lowCons ls436_ok (lowCons ls462_ok lowNil))
    (by decide) (by decide +kernel)

end A7
