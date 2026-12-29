module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData019
public import A7.LData024
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_73_804 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 4 0 3 6 5]) 16 :=
  lowBound (l := [ls16, ls73, ls804]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls804_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_810 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls16, ls73, ls810]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_812 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 4 5 6 3 0]) 16 :=
  lowBound (l := [ls16, ls73, ls812]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls812_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls73, ls813]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_818 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 5 0 6 3 4]) 16 :=
  lowBound (l := [ls16, ls73, ls818]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls818_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls73, ls824]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_825 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 5 6 0 4 3]) 16 :=
  lowBound (l := [ls16, ls73, ls825]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls825_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_826 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls16, ls73, ls826]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_835 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 6 4 3 0 5]) 16 :=
  lowBound (l := [ls16, ls73, ls835]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls835_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_836 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 6 4 5 3 0]) 16 :=
  lowBound (l := [ls16, ls73, ls836]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls836_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_838 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 6 5 3 4 0]) 16 :=
  lowBound (l := [ls16, ls73, ls838]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls838_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_1528 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 4 1 3 2 5 6 0]) 16 :=
  lowBound (l := [ls16, ls73, ls1528]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls1528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_1529 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls16, ls73, ls1529]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls1529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_1532 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls16, ls73, ls1532]) (d := 9)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_1553 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls16, ls73, ls1553]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls1553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_373 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls16, ls74, ls373]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls373_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_376 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls16, ls74, ls376]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_381 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 1 0 3 6 2 5 4]) 16 :=
  lowBound (l := [ls16, ls74, ls381]) (d := 7)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_391 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls16, ls74, ls391]) (d := 7)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_394 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 1 0 4 6 3 5 2]) 16 :=
  lowBound (l := [ls16, ls74, ls394]) (d := 10)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls394_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
