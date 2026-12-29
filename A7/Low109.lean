module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData012
public import A7.LData015
public import A7.LData018
public import A7.LData023
public import A7.LData027
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_157_508 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 4 2 5 6 0]) 16 :=
  lowBound (l := [ls3, ls157, ls508]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls508_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls157, ls516]) (d := 14)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_528 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 6 0 2 5 4]) 16 :=
  lowBound (l := [ls3, ls157, ls528]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_531 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 3 6 2 0 4 5]) 16 :=
  lowBound (l := [ls3, ls157, ls531]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls531_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls157, ls591]) (d := 12)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_593 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 4 6 2 5 3 0]) 16 :=
  lowBound (l := [ls3, ls157, ls593]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls593_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 4 6 5 3 2 0]) 16 :=
  lowBound (l := [ls3, ls157, ls599]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls157, ls631]) (d := 12)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_635 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls3, ls157, ls635]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls157, ls636]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls157, ls644]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 4 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls157, ls647]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls647_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_650 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 6 0 4 3 2]) 16 :=
  lowBound (l := [ls3, ls157, ls650]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls650_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_655 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls3, ls157, ls655]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_696 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 6 4 0 2 5 3]) 16 :=
  lowBound (l := [ls3, ls157, ls696]) (d := 10)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls696_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_699 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 6 4 2 0 3 5]) 16 :=
  lowBound (l := [ls3, ls157, ls699]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls699_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 6 4 2 3 5 0]) 16 :=
  lowBound (l := [ls3, ls157, ls700]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_716 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 6 5 3 4 0 2]) 16 :=
  lowBound (l := [ls3, ls157, ls716]) (d := 9)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls716_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_719 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 1 6 5 4 3 2 0]) 16 :=
  lowBound (l := [ls3, ls157, ls719]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls719_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_157_1178 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 4 2 6, perm7 3 1 5 0 6 4 2]) 16 :=
  lowBound (l := [ls3, ls157, ls1178]) (d := 11)
    (lowCons ls3_ok (lowCons ls157_ok (lowCons ls1178_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
