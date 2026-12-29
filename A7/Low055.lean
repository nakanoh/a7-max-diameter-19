module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData021

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_257_2011 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 3 2 4 1 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2011]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2011_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2068 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 4 2 1 3 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2068]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2068_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2071 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2071]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2071_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2132]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 6 1 2 3 5 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2237]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2237_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2368]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_257_2431 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 3 6 1 4, perm7 6 4 2 3 1 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls257, ls2431]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls257_ok (lowCons ls2431_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_259_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls12, ls259, ls400]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_259_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 4 3 1 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls259, ls1212]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls259_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls360]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls367]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls840]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls964]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_1024 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 2 6 0 3 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls1024]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1024_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_1405 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 3 6 2 0 4 5 1]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls1405]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1405_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls1883]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls2008]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls2132]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_2243 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 6 1 2 5 4 3 0]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls2243]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2243_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_263_2368 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 5 2 6 4 1 3, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls263, ls2368]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls263_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
