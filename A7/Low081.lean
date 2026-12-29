module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData012
public import A7.LData017
public import A7.LData018
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_2033 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 3 6 1 4 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls2033]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2033_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2059 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 4 1 3 2 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls2059]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2059_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2063 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 4 1 6 3 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls2063]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2063_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2071 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls2071]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2071_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2075 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 4 2 6 3 0 1]) 16 :=
  lowBound (l := [ls3, ls73, ls2075]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2075_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_221_1888 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 0 4 5 2 6 3 1, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls3, ls75, ls221, ls1888]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls221_ok (lowCons ls1888_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_75_221_1891 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 0 4 5 2 6 3 1, perm7 5 1 3 4 2 6 0]) 16 :=
  lowBound (l := [ls3, ls75, ls221, ls1891]) (d := 7)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls221_ok (lowCons ls1891_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_3_75_388 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls3, ls75, ls388]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_400 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls400]) (d := 10)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls400_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_426 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls3, ls75, ls426]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_505 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls505]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_516 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls3, ls75, ls516]) (d := 9)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls516_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_517 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 3 5 0 4 6 2]) 16 :=
  lowBound (l := [ls3, ls75, ls517]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls517_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_560 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 4 2 5 6 3 0]) 16 :=
  lowBound (l := [ls3, ls75, ls560]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls560_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_570 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 4 3 5 0 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls570]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls570_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_586 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls3, ls75, ls586]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls586_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_607 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 5 0 4 3 2 6]) 16 :=
  lowBound (l := [ls3, ls75, ls607]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls607_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_627 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 5 3 2 0 4 6]) 16 :=
  lowBound (l := [ls3, ls75, ls627]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls627_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_653 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls3, ls75, ls653]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_75_658 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 4 1 6 5, perm7 1 5 6 4 2 3 0]) 16 :=
  lowBound (l := [ls3, ls75, ls658]) (d := 8)
    (lowCons ls3_ok (lowCons ls75_ok (lowCons ls658_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
