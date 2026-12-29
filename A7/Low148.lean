module

public import A7.LData000
public import A7.LData001
public import A7.LData004
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData020
public import A7.LData022
public import A7.LData023
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_436 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls16, ls436]) (d := 11)
    (lowCons ls16_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_437 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 4 6 0 5]) 16 :=
  lowBound (l := [ls16, ls437]) (d := 9)
    (lowCons ls16_ok (lowCons ls437_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_438 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 5 0 6 4]) 16 :=
  lowBound (l := [ls16, ls438]) (d := 9)
    (lowCons ls16_ok (lowCons ls438_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_439 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 5 4 0 6]) 16 :=
  lowBound (l := [ls16, ls439]) (d := 10)
    (lowCons ls16_ok (lowCons ls439_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_440 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 5 6 4 0]) 16 :=
  lowBound (l := [ls16, ls440]) (d := 9)
    (lowCons ls16_ok (lowCons ls440_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_442 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 6 4 5 0]) 16 :=
  lowBound (l := [ls16, ls442]) (d := 10)
    (lowCons ls16_ok (lowCons ls442_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_443 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 6 5 0 4]) 16 :=
  lowBound (l := [ls16, ls443]) (d := 9)
    (lowCons ls16_ok (lowCons ls443_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_445 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 0 5 6 3]) 16 :=
  lowBound (l := [ls16, ls445]) (d := 10)
    (lowCons ls16_ok (lowCons ls445_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_446 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 0 6 3 5]) 16 :=
  lowBound (l := [ls16, ls446]) (d := 9)
    (lowCons ls16_ok (lowCons ls446_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_447 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls16, ls447]) (d := 11)
    (lowCons ls16_ok (lowCons ls447_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_449 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 3 6 5 0]) 16 :=
  lowBound (l := [ls16, ls449]) (d := 10)
    (lowCons ls16_ok (lowCons ls449_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_450 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 5 0 3 6]) 16 :=
  lowBound (l := [ls16, ls450]) (d := 10)
    (lowCons ls16_ok (lowCons ls450_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_452 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 4 5 6 0 3]) 16 :=
  lowBound (l := [ls16, ls452]) (d := 11)
    (lowCons ls16_ok (lowCons ls452_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_841 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls16, ls841]) (d := 11)
    (lowCons ls16_ok (lowCons ls841_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_843 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls16, ls843]) (d := 9)
    (lowCons ls16_ok (lowCons ls843_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_844 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls16, ls844]) (d := 10)
    (lowCons ls16_ok (lowCons ls844_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_845 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls16, ls845]) (d := 10)
    (lowCons ls16_ok (lowCons ls845_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_846 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls16, ls846]) (d := 10)
    (lowCons ls16_ok (lowCons ls846_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_848 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 5 6 1 4]) 16 :=
  lowBound (l := [ls16, ls848]) (d := 10)
    (lowCons ls16_ok (lowCons ls848_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_849 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 6 1 5 4]) 16 :=
  lowBound (l := [ls16, ls849]) (d := 10)
    (lowCons ls16_ok (lowCons ls849_ok lowNil))
    (by decide) (by decide +kernel)

end A7
