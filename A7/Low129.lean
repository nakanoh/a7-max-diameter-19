module

public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData015
public import A7.LData018
public import A7.LData022
public import A7.LData023
public import A7.LData028

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_505_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls505, ls636]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls640]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_647 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 4 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls505, ls647]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls647_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_652 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 6 2 3 4 0]) 16 :=
  lowBound (l := [ls3, ls505, ls652]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls652_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_655 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls3, ls505, ls655]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_687 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 3 2 0 5 4]) 16 :=
  lowBound (l := [ls3, ls505, ls687]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls687_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_691 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 3 4 2 5 0]) 16 :=
  lowBound (l := [ls3, ls505, ls691]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls691_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_693 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 3 5 0 4 2]) 16 :=
  lowBound (l := [ls3, ls505, ls693]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls693_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_696 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 4 0 2 5 3]) 16 :=
  lowBound (l := [ls3, ls505, ls696]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls696_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_704 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls3, ls505, ls704]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_705 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 1 6 4 5 0 2 3]) 16 :=
  lowBound (l := [ls3, ls505, ls705]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls705_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls505, ls864]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_866 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 4 0 6 1 5]) 16 :=
  lowBound (l := [ls3, ls505, ls866]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls866_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls868]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls505, ls870]) (d := 11)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls505, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls505, ls883]) (d := 9)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_885 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 5 6 0 1 4]) 16 :=
  lowBound (l := [ls3, ls505, ls885]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls885_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_887 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 5 6 4 0 1]) 16 :=
  lowBound (l := [ls3, ls505, ls887]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls887_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_505_891 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 1 3 4 0 5 2 6, perm7 2 3 6 1 0 5 4]) 16 :=
  lowBound (l := [ls3, ls505, ls891]) (d := 8)
    (lowCons ls3_ok (lowCons ls505_ok (lowCons ls891_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
