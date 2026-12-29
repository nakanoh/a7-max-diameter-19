module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData008
public import A7.LData009
public import A7.LData013
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_60_633 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 3 6 0 2 4]) 16 :=
  lowBound (l := [ls3, ls60, ls633]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls633_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls60, ls653]) (d := 13)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_1889 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 3 2 6 4 0]) 16 :=
  lowBound (l := [ls3, ls60, ls1889]) (d := 14)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1889_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_1892 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 3 4 6 0 2]) 16 :=
  lowBound (l := [ls3, ls60, ls1892]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_1895 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 3 6 4 2 0]) 16 :=
  lowBound (l := [ls3, ls60, ls1895]) (d := 11)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1895_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_60_1952 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 4 6 5, perm7 5 2 3 4 6 1 0]) 16 :=
  lowBound (l := [ls3, ls60, ls1952]) (d := 10)
    (lowCons ls3_ok (lowCons ls60_ok (lowCons ls1952_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_152_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 4 5 6 1 2, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls61, ls152, ls367]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls152_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_152_422 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 4 5 6 1 2, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls3, ls61, ls152, ls422]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls152_ok (lowCons ls422_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_152_1186 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 4 5 6 1 2, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls3, ls61, ls152, ls1186]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls152_ok (lowCons ls1186_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_152_1345 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 4 5 6 1 2, perm7 3 5 2 0 4 1 6]) 16 :=
  lowBound (l := [ls3, ls61, ls152, ls1345]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls152_ok (lowCons ls1345_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_152_1554 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 4 5 6 1 2, perm7 4 1 6 3 0 5 2]) 16 :=
  lowBound (l := [ls3, ls61, ls152, ls1554]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls152_ok (lowCons ls1554_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_421 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls421]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls421_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_522 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls522]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls522_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_1175 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls1175]) (d := 8)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls1175_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_1177 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 3 1 5 0 4 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls1177]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls1177_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_1284 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 3 4 2 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls1284]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls1284_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_162_1647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 0 3 5 4 1 6 2, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls162, ls1647]) (d := 9)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls162_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_61_372 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls3, ls61, ls372]) (d := 14)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_373 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls3, ls61, ls373]) (d := 11)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls373_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_61_376 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls3, ls61, ls376]) (d := 10)
    (lowCons ls3_ok (lowCons ls61_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
