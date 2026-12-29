module

public import A7.LData000
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData012
public import A7.LData013
public import A7.LData016
public import A7.LData019
public import A7.LData020
public import A7.LData022
public import A7.LData024
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_75_804 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 4 0 3 6 5]) 16 :=
  lowBound (l := [ls16, ls75, ls804]) (d := 8)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls804_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_810 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 4 5 0 6 3]) 16 :=
  lowBound (l := [ls16, ls75, ls810]) (d := 9)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls810_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls75, ls813]) (d := 7)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_75_826 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 1 6 5, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls16, ls75, ls826]) (d := 8)
    (lowCons ls16_ok (lowCons ls75_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_796 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 3 4 5 0 6]) 16 :=
  lowBound (l := [ls16, ls76, ls796]) (d := 9)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls796_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_798 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 3 5 0 4 6]) 16 :=
  lowBound (l := [ls16, ls76, ls798]) (d := 7)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls798_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_805 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 4 0 5 3 6]) 16 :=
  lowBound (l := [ls16, ls76, ls805]) (d := 7)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls805_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_811 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 4 5 3 0 6]) 16 :=
  lowBound (l := [ls16, ls76, ls811]) (d := 7)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls811_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_816 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 5 0 3 4 6]) 16 :=
  lowBound (l := [ls16, ls76, ls816]) (d := 7)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls816_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_822 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 2 1 5 4 0 3 6]) 16 :=
  lowBound (l := [ls16, ls76, ls822]) (d := 7)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls822_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_1170 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls16, ls76, ls1170]) (d := 8)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_76_1179 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 5 1 6, perm7 3 1 5 2 0 4 6]) 16 :=
  lowBound (l := [ls16, ls76, ls1179]) (d := 8)
    (lowCons ls16_ok (lowCons ls76_ok (lowCons ls1179_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_77_801 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 6 5 1, perm7 2 1 3 6 0 5 4]) 16 :=
  lowBound (l := [ls16, ls77, ls801]) (d := 7)
    (lowCons ls16_ok (lowCons ls77_ok (lowCons ls801_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_77_806 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 6 5 1, perm7 2 1 4 0 6 5 3]) 16 :=
  lowBound (l := [ls16, ls77, ls806]) (d := 7)
    (lowCons ls16_ok (lowCons ls77_ok (lowCons ls806_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_77_814 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 6 5 1, perm7 2 1 4 6 3 5 0]) 16 :=
  lowBound (l := [ls16, ls77, ls814]) (d := 7)
    (lowCons ls16_ok (lowCons ls77_ok (lowCons ls814_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_77_828 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 6 5 1, perm7 2 1 6 0 3 5 4]) 16 :=
  lowBound (l := [ls16, ls77, ls828]) (d := 8)
    (lowCons ls16_ok (lowCons ls77_ok (lowCons ls828_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_77_1169 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 4 6 5 1, perm7 3 1 4 2 6 5 0]) 16 :=
  lowBound (l := [ls16, ls77, ls1169]) (d := 7)
    (lowCons ls16_ok (lowCons ls77_ok (lowCons ls1169_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_78_811 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 1 4 6, perm7 2 1 4 5 3 0 6]) 16 :=
  lowBound (l := [ls16, ls78, ls811]) (d := 7)
    (lowCons ls16_ok (lowCons ls78_ok (lowCons ls811_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_78_1168 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 1 4 6, perm7 3 1 4 2 5 0 6]) 16 :=
  lowBound (l := [ls16, ls78, ls1168]) (d := 7)
    (lowCons ls16_ok (lowCons ls78_ok (lowCons ls1168_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_78_1170 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 5 1 4 6, perm7 3 1 4 5 0 2 6]) 16 :=
  lowBound (l := [ls16, ls78, ls1170]) (d := 6)
    (lowCons ls16_ok (lowCons ls78_ok (lowCons ls1170_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
