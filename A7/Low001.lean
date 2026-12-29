module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData013

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_3_12_1284 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls1284]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls1345]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls1710]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_12_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls3, ls12, ls2132]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_195_1515 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 0 4 2 3 1 6 5, perm7 4 1 2 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls195, ls1515]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls195_ok (lowCons ls1515_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_195_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 0 4 2 3 1 6 5, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls195, ls1876]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls195_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_256_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 0 5 2 3 4 6 1, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls256, ls360]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls256_ok (lowCons ls360_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_256_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 0 5 2 3 4 6 1, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls256, ls1876]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls256_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls420]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_555 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 1 4 2 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls555]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls555_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_616 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 1 5 2 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls616]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls616_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls840]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls903]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls964]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls1710]) (d := 9)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_27_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 4 3 2 6 5, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls3, ls27, ls2132]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_60_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 0 2 1 3 4 6 5, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls60, ls1876]) (d := 10)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls60_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_256_1876 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 0 5 2 3 4 6 1, perm7 5 1 2 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls256, ls1876]) (d := 8)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls256_ok (lowCons ls1876_ok lowNil)))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls420]) (d := 11)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_3_40_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 3 6 5, perm7 0 1 5 3 4 6 2, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls3, ls40, ls492]) (d := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
