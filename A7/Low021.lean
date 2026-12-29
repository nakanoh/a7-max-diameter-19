module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_15_843 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 0 4 1 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls843]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls843_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_844 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls1, ls15, ls844]) (d := 7)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_846 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls1, ls15, ls846]) (d := 7)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_852 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 1 0 4 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls852]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls852_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_853 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 3 1 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls15, ls853]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls853_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls15, ls903]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls15, ls907]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_915 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 1 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls915]) (d := 7)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls915_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_916 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 1 3 5 0 6]) 16 :=
  lowBound (l := [ls1, ls15, ls916]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls916_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_924 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 3 0 1 6 5]) 16 :=
  lowBound (l := [ls1, ls15, ls924]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls924_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_925 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls15, ls925]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_942 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 4 5 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls15, ls942]) (d := 8)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls942_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls15, ls964]) (d := 10)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_967 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 5 0 4 3 6 1]) 16 :=
  lowBound (l := [ls1, ls15, ls967]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls967_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_968 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 5 0 4 6 1 3]) 16 :=
  lowBound (l := [ls1, ls15, ls968]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls968_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_15_985 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 4 2 5 6, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls1, ls15, ls985]) (d := 9)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_63_363 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 1 0 2 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls363]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls363_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_367 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls367]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_783 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 2 1 0 4 3 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls783]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls783_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_30_63_787 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 0 2 1 4 3 5 6, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls1, ls30, ls63, ls787]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
