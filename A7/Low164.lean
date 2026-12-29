module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData013
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_73_93_421 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls73, ls93, ls421]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_425 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls73, ls93, ls425]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_456 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 2 5 0 3 6 4]) 16 :=
  lowBound (l := [ls73, ls93, ls456]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls456_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_488 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 0 5 6 4 2]) 16 :=
  lowBound (l := [ls73, ls93, ls488]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls488_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_493 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 2 0 5 6 4]) 16 :=
  lowBound (l := [ls73, ls93, ls493]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls493_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_494 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls73, ls93, ls494]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls494_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_505 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls73, ls93, ls505]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_517 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls73, ls93, ls517]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_528 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls73, ls93, ls528]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_620 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls73, ls93, ls620]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_622 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 5 2 6 3 0 4]) 16 :=
  lowBound (l := [ls73, ls93, ls622]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls622_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_635 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls73, ls93, ls635]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_651 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 5 6 2 0 3 4]) 16 :=
  lowBound (l := [ls73, ls93, ls651]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls651_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_653 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls73, ls93, ls653]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_1182 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls73, ls93, ls1182]) (d := 8)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_93_1194 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 0 2 4 6 1 3 5, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls73, ls93, ls1194]) (d := 7)
    (lowCons ls73_ok (lowCons ls93_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_375 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls73, ls375]) (d := 12)
    (lowCons ls73_ok (lowCons ls375_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_390 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 0 4 5 2 6 3]) 16 :=
  lowBound (l := [ls73, ls390]) (d := 11)
    (lowCons ls73_ok (lowCons ls390_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_421_425 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls73, ls421, ls425]) (d := 9)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_421_561 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4, perm7 1 4 2 6 0 3 5]) 16 :=
  lowBound (l := [ls73, ls421, ls561]) (d := 8)
    (lowCons ls73_ok (lowCons ls421_ok (lowCons ls561_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
