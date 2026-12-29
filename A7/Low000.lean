module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_12_60_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls60, ls360]) (d := 15)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls360_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_60_780 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 0 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls60, ls780]) (d := 14)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls780_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_60_1152 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 3 1 2 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls60, ls1152]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1152_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_60_1515 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 4 1 2 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls60, ls1515]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1515_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_60_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls60, ls1876]) (d := 13)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_132_1152 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 3 1 2 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls132, ls1152]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1152_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_132_1515 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 4 1 2 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls132, ls1515]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1515_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_132_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 4 6 5, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls132, ls1876]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_195_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 4 2 3 1 6 5, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls195, ls360]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls195_ok (lowCons ls360_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_195_1515 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 4 2 3 1 6 5, perm7 4 1 2 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls195, ls1515]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls195_ok (lowCons ls1515_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_195_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 4 2 3 1 6 5, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls195, ls1876]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls195_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_256_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 4 6 1, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls256, ls360]) (d := 13)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls256_ok (lowCons ls360_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_256_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 4 6 1, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls256, ls1876]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls256_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls420]) (d := 14)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls492]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls555]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls616]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls840]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls903]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls964]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
