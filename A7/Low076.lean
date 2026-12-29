module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData012
public import A7.LData013
public import A7.LData017
public import A7.LData021
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_552 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 2 0 3 6 5]) 16 :=
  lowBound (l := [ls3, ls73, ls552]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls552_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_558 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls3, ls73, ls558]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_561 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 0 3 5]) 16 :=
  lowBound (l := [ls3, ls73, ls561]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls561_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_563 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 5 0 3]) 16 :=
  lowBound (l := [ls3, ls73, ls563]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls563_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_565 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 3 0 5 6 2]) 16 :=
  lowBound (l := [ls3, ls73, ls565]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls565_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls73, ls570]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_573 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls3, ls73, ls573]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_574 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 3 6 2 0 5]) 16 :=
  lowBound (l := [ls3, ls73, ls574]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls574_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_576 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 5 0 2 6 3]) 16 :=
  lowBound (l := [ls3, ls73, ls576]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls576_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_579 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls3, ls73, ls579]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_582 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls3, ls73, ls582]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_584 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 5 3 6 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls584]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls584_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_591 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 6 2 0 5 3]) 16 :=
  lowBound (l := [ls3, ls73, ls591]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls591_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_594 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 4 6 3 0 2 5]) 16 :=
  lowBound (l := [ls3, ls73, ls594]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls594_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 2 0 6 3 4]) 16 :=
  lowBound (l := [ls3, ls73, ls614]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_619 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 2 4 3 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls619]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls619_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_620 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 2 4 6 0 3]) 16 :=
  lowBound (l := [ls3, ls73, ls620]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls620_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_622 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 2 6 3 0 4]) 16 :=
  lowBound (l := [ls3, ls73, ls622]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls622_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_624 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 3 0 2 6 4]) 16 :=
  lowBound (l := [ls3, ls73, ls624]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls624_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_631 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls631]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
