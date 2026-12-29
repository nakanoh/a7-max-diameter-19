module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData013
public import A7.LData016
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_76_636 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 4 0 2 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls636]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls636_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_640 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls640]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_796 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 1 3 4 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls796]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls796_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_798 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 1 3 5 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls798]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls798_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_805 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 1 4 0 5 3 6]) 16 :=
  lowBound (l := [ls3, ls76, ls805]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls805_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_811 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 1 4 5 3 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls811]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls811_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_840 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls840]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_844 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls844]) (d := 9)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_846 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls846]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_855 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 1 4 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls855]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls855_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_864 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 4 0 1 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls864]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls864_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_868 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls868]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_870 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls870]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls870_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_879 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls3, ls76, ls879]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_883 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls3, ls76, ls883]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls883_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls903]) (d := 10)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls907]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_912 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 1 0 3 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls912]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls912_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_925 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls3, ls76, ls925]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_76_927 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 5 1 6, perm7 2 4 3 1 0 5 6]) 16 :=
  lowBound (l := [ls3, ls76, ls927]) (d := 8)
    (lowCons ls3_ok (lowCons ls76_ok (lowCons ls927_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
