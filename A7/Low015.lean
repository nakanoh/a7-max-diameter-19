module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData015

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_198_494 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls494]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls494_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls840]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls903]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls964]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1284 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1284]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1405 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1405]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1518 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1518]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1521 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 4 1 2 6 0 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1521]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1521_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1649 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 4 3 2 1 6 0 5]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1649]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1649_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_1883 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls1883]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2071 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2071]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2071_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2132]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2239 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 6 1 2 4 3 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2239]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2239_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2243 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2243]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2368 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2368]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2431 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 6 4 2 3 1 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2431]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2431_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_198_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 4 2 5 1 3 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls198, ls2492]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls198_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls363]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_370 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 1 0 2 6 4 5 3]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls370]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls370_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_259_494 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 1 3 2 0 6 4 5]) 16 :=
  lowBound (l := [ls1, ls12, ls259, ls494]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls494_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
