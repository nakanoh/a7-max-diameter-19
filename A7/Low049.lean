module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData020

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_8_169_1189 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 2 5 6 3 4, perm7 0 3 6 1 4 5 2, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls3, ls8, ls169, ls1189]) (d := 12)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls169_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_8_372_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 2 5 6 3 4, perm7 1 0 3 2 4 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls8, ls372, ls840]) (d := 12)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls372_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls361]) (d := 14)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls367]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_781 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 0 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls781]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls781_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_787 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 1 0 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls787]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls787_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls964]) (d := 12)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_1877 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 2 3 6 0 4]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls1877]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1877_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_60_1883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 4 6 5, perm7 5 1 2 6 4 0 3]) 16 :=
  lowBound (l := [ls3, ls12, ls60, ls1883]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls1883_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_360 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 2 3 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls360]) (d := 14)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls360_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_361 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 2 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls361]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls361_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_362 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 2 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls362]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls362_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_367 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 0 2 5 4 3 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls367]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls367_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_703 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 1 6 4 3 2 0 5]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls703]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls703_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_781 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 2 1 0 3 5 4 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls781]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls781_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_782 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 2 1 0 3 6 5 4]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls782]) (d := 13)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls782_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_783 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 2 1 0 4 3 5 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls783]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls783_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_990 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 2 5 3 4 0 1 6]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls990]) (d := 9)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls990_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_12_61_1152 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 1 3 2 4 6 5, perm7 0 2 1 3 5 4 6, perm7 3 1 2 0 4 6 5]) 16 :=
  lowBound (l := [ls3, ls12, ls61, ls1152]) (d := 11)
    (lowCons ls3_ok (lowCons ls12_ok (lowCons ls61_ok (lowCons ls1152_ok lowNil))))
    (by decide) (by decide +kernel)

end A7
