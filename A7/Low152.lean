module

public import A7.LData000
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData016
public import A7.LData017
public import A7.LData018
public import A7.LData024
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_73_1532 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1532]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1576 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 1 3 5 6 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1576]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1576_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1577 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 1 3 6 0 5]) 16 :=
  lowBound (l := [ls64, ls73, ls1577]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1577_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1579 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 1 5 3 0 6]) 16 :=
  lowBound (l := [ls64, ls73, ls1579]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 1 6 3 5 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1582]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1589]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1604 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1604]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1637 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 3 1 2 6 5 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1637]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1637_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1642 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 3 1 6 2 0 5]) 16 :=
  lowBound (l := [ls64, ls73, ls1642]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1642_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1655 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 3 2 6 5 0 1]) 16 :=
  lowBound (l := [ls64, ls73, ls1655]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1703 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 4 5 1 6 3 0 2]) 16 :=
  lowBound (l := [ls64, ls73, ls1703]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1703_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1964 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 5 2 4 3 6 0 1]) 16 :=
  lowBound (l := [ls64, ls73, ls1964]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_423 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls64, ls75, ls423]) (d := 10)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls423_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_426 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls64, ls75, ls426]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_505 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls64, ls75, ls505]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_529 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 3 6 0 4 2 5]) 16 :=
  lowBound (l := [ls64, ls75, ls529]) (d := 7)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_573 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls64, ls75, ls573]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_586 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls64, ls75, ls586]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls586_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_653 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls64, ls75, ls653]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_75_658 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 4 1 6 5, perm7 1 5 6 4 2 3 0]) 16 :=
  lowBound (l := [ls64, ls75, ls658]) (d := 8)
    (lowCons ls64_ok (lowCons ls75_ok (lowCons ls658_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
