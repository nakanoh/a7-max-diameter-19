module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData012
public import A7.LData014

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_61_1153 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 2 0 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1153]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1153_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1154 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 2 0 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1154]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1154_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1164 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 0 2 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1164]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1164_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1175 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1175]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1175_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1186]) (d := 8)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1186_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1212 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1212]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1345]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1518 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 2 5 0 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1518]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1518_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1527 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 3 2 0 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1527]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1527_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1554]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1575 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1575]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1647]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1877]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 2 4 3 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1879]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1879_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1888 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1888]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1936]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2008]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_2132 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2132]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_2237 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 6 1 2 3 5 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2237]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2237_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_2263 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls2263]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
