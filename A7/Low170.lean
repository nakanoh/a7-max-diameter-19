module

public import A7.LData001
public import A7.LData003
public import A7.LData008
public import A7.LData012
public import A7.LData015
public import A7.LData017
public import A7.LData019
public import A7.LData023
public import A7.LData024
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_436_470 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 2 6 0 5 3 4]) 16 :=
  lowBound (l := [ls436, ls470]) (d := 14)
    (lowCons ls436_ok (lowCons ls470_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_485 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 0 4 6 2 5]) 16 :=
  lowBound (l := [ls436, ls485]) (d := 9)
    (lowCons ls436_ok (lowCons ls485_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_486 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 0 5 2 6 4]) 16 :=
  lowBound (l := [ls436, ls486]) (d := 12)
    (lowCons ls436_ok (lowCons ls486_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_491 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 0 6 5 2 4]) 16 :=
  lowBound (l := [ls436, ls491]) (d := 9)
    (lowCons ls436_ok (lowCons ls491_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_509 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 4 2 6 0 5]) 16 :=
  lowBound (l := [ls436, ls509]) (d := 11)
    (lowCons ls436_ok (lowCons ls509_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_510 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 4 5 0 6 2]) 16 :=
  lowBound (l := [ls436, ls510]) (d := 11)
    (lowCons ls436_ok (lowCons ls510_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_513 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 4 6 0 2 5]) 16 :=
  lowBound (l := [ls436, ls513]) (d := 9)
    (lowCons ls436_ok (lowCons ls513_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_515 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 4 6 5 0 2]) 16 :=
  lowBound (l := [ls436, ls515]) (d := 10)
    (lowCons ls436_ok (lowCons ls515_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_526 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 5 6 2 0 4]) 16 :=
  lowBound (l := [ls436, ls526]) (d := 10)
    (lowCons ls436_ok (lowCons ls526_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_537 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 3 6 5 0 2 4]) 16 :=
  lowBound (l := [ls436, ls537]) (d := 9)
    (lowCons ls436_ok (lowCons ls537_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_548 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 4 0 5 6 2 3]) 16 :=
  lowBound (l := [ls436, ls548]) (d := 9)
    (lowCons ls436_ok (lowCons ls548_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_550 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 4 0 6 3 2 5]) 16 :=
  lowBound (l := [ls436, ls550]) (d := 10)
    (lowCons ls436_ok (lowCons ls550_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_606 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 1 5 0 4 2 6 3]) 16 :=
  lowBound (l := [ls436, ls606]) (d := 13)
    (lowCons ls436_ok (lowCons ls606_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_885 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 2 3 5 6 0 1 4]) 16 :=
  lowBound (l := [ls436, ls885]) (d := 10)
    (lowCons ls436_ok (lowCons ls885_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_436_898 : DiamLE (pick [perm7 1 2 3 4 5 6 0, perm7 2 3 6 5 1 0 4]) 16 :=
  lowBound (l := [ls436, ls898]) (d := 10)
    (lowCons ls436_ok (lowCons ls898_ok lowNil))
    (by decide) (by decide +kernel)

end A7
