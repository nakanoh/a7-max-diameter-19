module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData019
public import A7.LData025

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_30_558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls1, ls30, ls558]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_559 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 2 5 3 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls559]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls559_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_560 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls560]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_563 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 2 6 5 0 3]) 16 :=
  lowBound (l := [ls1, ls30, ls563]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls563_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_568 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 3 2 5 0 6]) 16 :=
  lowBound (l := [ls1, ls30, ls568]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls568_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls1, ls30, ls582]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_595 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 4 6 3 2 5 0]) 16 :=
  lowBound (l := [ls1, ls30, ls595]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls595_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_680 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 6 2 4 5 3 0]) 16 :=
  lowBound (l := [ls1, ls30, ls680]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls680_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_689 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 1 6 3 2 5 4 0]) 16 :=
  lowBound (l := [ls1, ls30, ls689]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls689_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls840]) (d := 16)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls840_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_844 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 4 5 1 6]) 16 :=
  lowBound (l := [ls1, ls30, ls844]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls844_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_845 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 4 6 5 1]) 16 :=
  lowBound (l := [ls1, ls30, ls845]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls845_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_846 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 5 1 4 6]) 16 :=
  lowBound (l := [ls1, ls30, ls846]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls846_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_847 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 5 4 6 1]) 16 :=
  lowBound (l := [ls1, ls30, ls847]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls847_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_848 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 5 6 1 4]) 16 :=
  lowBound (l := [ls1, ls30, ls848]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls848_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_850 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 0 6 4 1 5]) 16 :=
  lowBound (l := [ls1, ls30, ls850]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls850_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_853 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 3 1 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls30, ls853]) (d := 11)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls853_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls30, ls903]) (d := 10)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_904 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 3 5 6 1]) 16 :=
  lowBound (l := [ls1, ls30, ls904]) (d := 8)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls904_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_30_906 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 4 5 2 3 6, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls1, ls30, ls906]) (d := 9)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls906_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
