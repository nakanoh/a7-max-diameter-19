module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData015
public import A7.LData016
public import A7.LData017
public import A7.LData019
public import A7.LData020
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_74_794 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 3 0 6 4 5]) 16 :=
  lowBound (l := [ls16, ls74, ls794]) (d := 9)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls794_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_804 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 4 0 3 6 5]) 16 :=
  lowBound (l := [ls16, ls74, ls804]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls804_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_810 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls16, ls74, ls810]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls74, ls813]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_815 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 4 6 5 0 3]) 16 :=
  lowBound (l := [ls16, ls74, ls815]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls815_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_818 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 5 0 6 3 4]) 16 :=
  lowBound (l := [ls16, ls74, ls818]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls818_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_823 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 5 4 3 6 0]) 16 :=
  lowBound (l := [ls16, ls74, ls823]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls823_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls74, ls824]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_826 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls16, ls74, ls826]) (d := 7)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_836 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 6 4 5 3 0]) 16 :=
  lowBound (l := [ls16, ls74, ls836]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls836_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_837 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 2 1 6 5 0 3 4]) 16 :=
  lowBound (l := [ls16, ls74, ls837]) (d := 7)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls837_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_1528 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 4 1 3 2 5 6 0]) 16 :=
  lowBound (l := [ls16, ls74, ls1528]) (d := 8)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls1528_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_1529 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 4 1 3 2 6 0 5]) 16 :=
  lowBound (l := [ls16, ls74, ls1529]) (d := 9)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls1529_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_74_1541 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 6 4 5, perm7 4 1 5 2 6 3 0]) 16 :=
  lowBound (l := [ls16, ls74, ls1541]) (d := 7)
    (lowCons ls16_ok (lowCons ls74_ok (lowCons ls1541_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_375 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 1 0 3 4 2 6 5]) 16 :=
  lowBound (l := [ls16, ls75, ls375]) (d := 8)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls375_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_388 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls16, ls75, ls388]) (d := 7)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_389 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 1 0 4 3 6 2 5]) 16 :=
  lowBound (l := [ls16, ls75, ls389]) (d := 7)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls389_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_795 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 3 4 0 6 5]) 16 :=
  lowBound (l := [ls16, ls75, ls795]) (d := 8)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls795_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_800 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 3 5 6 0 4]) 16 :=
  lowBound (l := [ls16, ls75, ls800]) (d := 7)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls800_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_803 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 3 6 5 4 0]) 16 :=
  lowBound (l := [ls16, ls75, ls803]) (d := 7)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls803_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
