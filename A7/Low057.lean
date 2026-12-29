module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData017
public import A7.LData019
public import A7.LData021
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_12_521 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 3 5 2 6 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls521]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls521_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_617 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 2 3 6 4 0]) 16 :=
  lowBound (l := [ls3, ls12, ls617]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls617_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_620 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls3, ls12, ls620]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_623 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 2 6 4 3 0]) 16 :=
  lowBound (l := [ls3, ls12, ls623]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls623_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_632 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 3 4 6 2 0]) 16 :=
  lowBound (l := [ls3, ls12, ls632]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls632_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_644 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls3, ls12, ls644]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_841 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 0 1 5 6 4]) 16 :=
  lowBound (l := [ls3, ls12, ls841]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls841_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls846]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_847 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls3, ls12, ls847]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls870]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_871 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 4 5 1 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls871]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls871_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_876 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 5 0 1 6 4]) 16 :=
  lowBound (l := [ls3, ls12, ls876]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls876_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls879]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_880 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 5 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls12, ls880]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls880_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls12, ls883]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls12, ls887]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_903_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 1 5 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls903, ls964]) (d := 14)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls903_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_904 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 5 6 1]) 16 :=
  lowBound (l := [ls3, ls12, ls904]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls904_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_906 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls3, ls12, ls906]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_12_907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls907]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
