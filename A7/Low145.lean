module

public import A7.LData000
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData015
public import A7.LData016
public import A7.LData019
public import A7.LData021
public import A7.LData024
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_79_817 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 4 6 1, perm7 2 1 5 0 4 6 3]) 16 :=
  lowBound (l := [ls16, ls79, ls817]) (d := 8)
    (lowCons ls16_ok (lowCons ls79_ok (lowCons ls817_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_79_827 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 4 6 1, perm7 2 1 5 6 4 3 0]) 16 :=
  lowBound (l := [ls16, ls79, ls827]) (d := 7)
    (lowCons ls16_ok (lowCons ls79_ok (lowCons ls827_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_79_839 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 4 6 1, perm7 2 1 6 5 4 0 3]) 16 :=
  lowBound (l := [ls16, ls79, ls839]) (d := 7)
    (lowCons ls16_ok (lowCons ls79_ok (lowCons ls839_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_380 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 1 0 3 5 6 2 4]) 16 :=
  lowBound (l := [ls16, ls80, ls380]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls380_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_389 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls16, ls80, ls389]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_401 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls16, ls80, ls401]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_800 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 3 5 6 0 4]) 16 :=
  lowBound (l := [ls16, ls80, ls800]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls800_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_803 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 3 6 5 4 0]) 16 :=
  lowBound (l := [ls16, ls80, ls803]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls803_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls80, ls813]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_818 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 5 0 6 3 4]) 16 :=
  lowBound (l := [ls16, ls80, ls818]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls818_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls80, ls824]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_826 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls16, ls80, ls826]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_1181 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls16, ls80, ls1181]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_1532 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls16, ls80, ls1532]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_1541 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls16, ls80, ls1541]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_1559 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 4 1 6 5 3 0 2]) 16 :=
  lowBound (l := [ls16, ls80, ls1559]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls1559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_80_1906 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 6 1 4, perm7 5 1 4 6 2 3 0]) 16 :=
  lowBound (l := [ls16, ls80, ls1906]) (d := 7)
    (lowCons ls16_ok (lowCons ls80_ok (lowCons ls1906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_81_814 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 1 5 4, perm7 2 1 4 6 3 5 0]) 16 :=
  lowBound (l := [ls16, ls81, ls814]) (d := 6)
    (lowCons ls16_ok (lowCons ls81_ok (lowCons ls814_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_81_1173 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 1 5 4, perm7 3 1 4 6 0 5 2]) 16 :=
  lowBound (l := [ls16, ls81, ls1173]) (d := 6)
    (lowCons ls16_ok (lowCons ls81_ok (lowCons ls1173_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_383 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 1 0 3 6 5 4 2]) 16 :=
  lowBound (l := [ls16, ls83, ls383]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls383_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
