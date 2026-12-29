module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData016
public import A7.LData018
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_158_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls158, ls653]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_658 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 1 5 6 4 2 3 0]) 16 :=
  lowBound (l := [ls3, ls158, ls658]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls658_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls158, ls840]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_841 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls3, ls158, ls841]) (d := 10)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls841_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_847 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls3, ls158, ls847]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_867 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 4 1 0 6 5]) 16 :=
  lowBound (l := [ls3, ls158, ls867]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls867_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls158, ls868]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls158, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls158, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls158, ls880]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls158, ls925]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 4 5 0 1 3 6]) 16 :=
  lowBound (l := [ls3, ls158, ls936]) (d := 7)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls158, ls964]) (d := 11)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_989 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 3 1 6 4 0]) 16 :=
  lowBound (l := [ls3, ls158, ls989]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls989_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_999 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 4 1 0 3 6]) 16 :=
  lowBound (l := [ls3, ls158, ls999]) (d := 8)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls999_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1002 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls3, ls158, ls1002]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1012 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 6 1 3 0 4]) 16 :=
  lowBound (l := [ls3, ls158, ls1012]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1012_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1015 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls3, ls158, ls1015]) (d := 9)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1178 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 1 5 0 6 4 2]) 16 :=
  lowBound (l := [ls3, ls158, ls1178]) (d := 11)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1178_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_158_1218 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 3 5 1 6 4 2, perm7 3 2 1 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls158, ls1218]) (d := 7)
    (lowCons ls3_ok (lowCons ls158_ok (lowCons ls1218_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
