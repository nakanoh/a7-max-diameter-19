module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_4_448 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 2 4 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls448]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls448_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_505 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls505]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_530 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 3 6 0 5 4 2]) 16 :=
  lowBound (l := [ls1, ls4, ls530]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls530_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls568]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_583 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 4 5 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls583]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls583_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_1297 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 3 4 5 0 2 1 6]) 16 :=
  lowBound (l := [ls1, ls4, ls1297]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls1297_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_4_1310 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 3 4 6 0 5 1 2]) 16 :=
  lowBound (l := [ls1, ls4, ls1310]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls1310_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_60_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls363]) (d := 14)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls367]) (d := 13)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls387]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls400]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls555]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls616]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_783 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 0 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls783]) (d := 13)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls783_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_787 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls787]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_807 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 4 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls807]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls807_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_820 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 5 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls820]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls820_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1518]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1542]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_60_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls60, ls1879]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
