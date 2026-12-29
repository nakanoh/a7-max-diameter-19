module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData015
public import A7.LData019
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_83_388 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls16, ls83, ls388]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_401 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls16, ls83, ls401]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_803 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 2 1 3 6 5 4 0]) 16 :=
  lowBound (l := [ls16, ls83, ls803]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls803_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_810 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls16, ls83, ls810]) (d := 7)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls83, ls824]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_830 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 2 1 6 0 5 4 3]) 16 :=
  lowBound (l := [ls16, ls83, ls830]) (d := 9)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls830_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_1541 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls16, ls83, ls1541]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_83_1906 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 6 5 4 1, perm7 5 1 4 6 2 3 0]) 16 :=
  lowBound (l := [ls16, ls83, ls1906]) (d := 8)
    (lowCons ls16_ok (lowCons ls83_ok (lowCons ls1906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_376 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls16, ls90, ls376]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_378 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls16, ls90, ls378]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_389 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls16, ls90, ls389]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_390 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 1 0 4 5 2 6 3]) 16 :=
  lowBound (l := [ls16, ls90, ls390]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls390_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_401 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls16, ls90, ls401]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_810 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls16, ls90, ls810]) (d := 9)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls90, ls813]) (d := 8)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_818 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 2 1 5 0 6 3 4]) 16 :=
  lowBound (l := [ls16, ls90, ls818]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls818_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls90, ls824]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_826 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls16, ls90, ls826]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_1175 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls16, ls90, ls1175]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_90_1906 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 1 6 3, perm7 5 1 4 6 2 3 0]) 16 :=
  lowBound (l := [ls16, ls90, ls1906]) (d := 7)
    (lowCons ls16_ok (lowCons ls90_ok (lowCons ls1906_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
