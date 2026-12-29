module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData013
public import A7.LData015

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_259_676 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 1 6 2 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls676]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls676_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls840]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls964]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1024 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1024]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1345 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1345]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1405 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1405]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1649 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 4 3 2 1 6 0 5]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1649]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1649_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1710]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1770]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_1879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls1879]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls2132]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls2239]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_2368 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls2368]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls2492]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_360 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls360]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls367]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls370]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 3 2 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls492]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_676 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 6 2 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls676]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls676_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_263_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls263, ls840]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
