module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData013
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_87_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls1936]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_87_2071 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 4 3 1 5 6, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls87, ls2071]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls87_ok (lowCons ls2071_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls360]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls412]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_676 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 1 6 2 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls676]) (d := 7)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls676_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_832 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 2 1 6 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls832]) (d := 7)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls832_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1024]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1212]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1345]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1405 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1405]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1542]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1554 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1554]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1710]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1770]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_1916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 5 1 6 3 4 0 2]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls1916]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls1916_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_100_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 5 3 4 1 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls12, ls100, ls2276]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls100_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls360]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls367]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls370]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
