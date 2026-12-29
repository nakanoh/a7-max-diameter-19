module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_133_370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls370]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_679 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 1 6 2 4 3 0 5]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls679]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls679_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls840]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls964]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_1153 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 3 1 2 0 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls1153]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls1153_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_1154 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 3 1 2 0 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls1154]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls1154_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_1350 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 3 5 2 4 0 6 1]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls1350]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls1350_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_1405 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls1405]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls1877]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2008]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2132]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 6 1 2 3 5 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2237]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2237_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2239 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2239]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2368]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_133_2492 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 2 1 5 4 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls3, ls12, ls133, ls2492]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls133_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_144_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 1 2 5 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls144, ls367]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls144_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_144_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 1 2 5 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls144, ls1345]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls144_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls367]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1186]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1186_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_1198 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1198]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1198_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
