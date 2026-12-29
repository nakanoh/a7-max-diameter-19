module

public import A7.LData000
public import A7.LData003
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData011
public import A7.LData013
public import A7.LData014
public import A7.LData016
public import A7.LData021
public import A7.LData022
public import A7.LData027

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_3_73_1606 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 5 6 1 3 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1606]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1606_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1613 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 6 1 5 3 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1613]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1613_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1614 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 6 3 0 1 5]) 16 :=
  lowBound (l := [ls3, ls73, ls1614]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1614_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1619 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 2 6 5 3 1 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1619]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1619_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1737 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 4 5 6 3 0 2 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1737]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1737_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1888 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 3 2 4 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1888]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1888_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1889 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 3 2 6 4 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1889]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1889_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1892 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 3 4 6 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1892]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1900 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 4 2 3 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1900]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1900_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1903 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1903]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1903_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1907 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 1 4 6 3 0 2]) 16 :=
  lowBound (l := [ls3, ls73, ls1907]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1936 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls1936]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1936_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1937 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 2 1 3 6 4 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1937]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1937_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1943 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 2 1 6 4 3 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1943]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1948 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 2 3 1 4 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1948]) (d := 10)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1948_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1964 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 2 4 3 6 0 1]) 16 :=
  lowBound (l := [ls3, ls73, ls1964]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_1996 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 3 1 2 4 6 0]) 16 :=
  lowBound (l := [ls3, ls73, ls1996]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls1996_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2000 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 3 1 4 6 2 0]) 16 :=
  lowBound (l := [ls3, ls73, ls2000]) (d := 8)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2000_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2008 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls3, ls73, ls2008]) (d := 11)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2008_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_3_73_2014 : DiamLE (pick [perm7 0 1 2 4 3 6 5, perm7 0 2 3 1 5 6 4, perm7 5 3 2 6 1 0 4]) 16 :=
  lowBound (l := [ls3, ls73, ls2014]) (d := 9)
    (lowCons ls3_ok (lowCons ls73_ok (lowCons ls2014_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
