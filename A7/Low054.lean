module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData014
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_152_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1345]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_1410 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 3 6 2 4 0 1 5]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1410]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1410_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_1900 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 5 1 4 2 3 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1900]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1900_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_1996 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls1996]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls1996_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls2008]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_152_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 3 4 5 6 1 2, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls152, ls2263]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls152_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls360]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls361]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 1 0 2 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls362]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls362_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls367]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_370 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls370]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls903]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls964]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1024 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1024]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1284 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1284]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1345]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1405 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1405]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1770 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1770]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls1877]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2008]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
