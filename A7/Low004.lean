module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData013

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_87_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls555]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_1164 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls1164]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls1212]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls1575]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls1903]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_87_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 4 3 1 5 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls87, ls1936]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls87_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls400]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls412]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls420]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls616]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_676 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 1 6 2 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls676]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls676_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1177 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1177]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1189 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1189]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1212]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1542]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1554]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1575]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls1916]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls2276]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_100_2296 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 2 5 3 4 1 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls3, ls100, ls2296]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls100_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
