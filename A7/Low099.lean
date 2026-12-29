module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData011
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData018
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_145_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1554]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1554_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1555 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 6 3 2 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1555]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1555_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1556 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 6 3 5 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1556]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1556_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1559 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 1 6 5 3 0 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1559]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1575]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1575_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1589 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1589]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1599 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1599]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1604 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1604]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1616 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 2 6 3 5 0 1]) 16 :=
  lowBound (l := [ls3, ls145, ls1616]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1616_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1637 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 3 1 2 6 5 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1637]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1637_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1648 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 3 2 1 5 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1648]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1648_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1649 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 3 2 1 6 0 5]) 16 :=
  lowBound (l := [ls3, ls145, ls1649]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1649_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1652 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 3 2 5 6 1 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1652]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1652_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1659 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 3 5 1 0 6 2]) 16 :=
  lowBound (l := [ls3, ls145, ls1659]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1659_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1700 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 5 1 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1700]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1709 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 5 2 1 6 3 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1709]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1709_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1710 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1710]) (d := 10)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1710_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1891 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 1 3 4 2 6 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1891]) (d := 9)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1891_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls145, ls1903]) (d := 11)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_145_1904 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 4 1 5 6 2, perm7 5 1 4 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls145, ls1904]) (d := 8)
    (lowCons ls3_ok (lowCons ls145_ok (lowCons ls1904_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
