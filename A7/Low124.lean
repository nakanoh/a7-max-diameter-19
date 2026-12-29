module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData014
public import A7.LData018
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_378_1362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 2 4 6, perm7 3 5 4 2 0 1 6]) 16 :=
  lowBound (l := [ls3, ls378, ls1362]) (d := 9)
    (lowCons ls3_ok (lowCons ls378_ok (lowCons ls1362_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_380_428 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 6 2 4, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls3, ls380, ls428]) (d := 9)
    (lowCons ls3_ok (lowCons ls380_ok (lowCons ls428_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_380_569 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 6 2 4, perm7 1 4 3 2 6 5 0]) 16 :=
  lowBound (l := [ls3, ls380, ls569]) (d := 8)
    (lowCons ls3_ok (lowCons ls380_ok (lowCons ls569_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_380_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 6 2 4, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls380, ls570]) (d := 8)
    (lowCons ls3_ok (lowCons ls380_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_380_848 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 0 3 5 6 2 4, perm7 2 3 0 5 6 1 4]) 16 :=
  lowBound (l := [ls3, ls380, ls848]) (d := 9)
    (lowCons ls3_ok (lowCons ls380_ok (lowCons ls848_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_432 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls421, ls432]) (d := 10)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls432_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_447 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 2 4 3 0 6 5]) 16 :=
  lowBound (l := [ls3, ls421, ls447]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls447_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_460 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 2 5 3 4 6 0]) 16 :=
  lowBound (l := [ls3, ls421, ls460]) (d := 8)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls460_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_472 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 2 6 3 4 0 5]) 16 :=
  lowBound (l := [ls3, ls421, ls472]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls472_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_573 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls3, ls421, ls573]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls421, ls584]) (d := 8)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 4 6 3 0 2 5]) 16 :=
  lowBound (l := [ls3, ls421, ls594]) (d := 10)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls421, ls631]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls421, ls644]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls421, ls653]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_656 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 5 6 3 4 2 0]) 16 :=
  lowBound (l := [ls3, ls421, ls656]) (d := 8)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls656_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_703 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 6 4 3 2 0 5]) 16 :=
  lowBound (l := [ls3, ls421, ls703]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls703_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_716 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 1 6 5 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls421, ls716]) (d := 8)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls716_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_1370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 3 5 6 0 4 2 1]) 16 :=
  lowBound (l := [ls3, ls421, ls1370]) (d := 9)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls1370_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_421_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 2 0 3 5 6 4, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls421, ls1737]) (d := 11)
    (lowCons ls3_ok (lowCons ls421_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
