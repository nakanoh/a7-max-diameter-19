module

public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData013
public import A7.LData014
public import A7.LData016
public import A7.LData020
public import A7.LData026

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_92_1558 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 1 6 5 2 3 0]) 16 :=
  lowBound (l := [ls1, ls92, ls1558]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1580 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 2 1 5 6 3 0]) 16 :=
  lowBound (l := [ls1, ls92, ls1580]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1580_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1582 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 2 1 6 3 5 0]) 16 :=
  lowBound (l := [ls1, ls92, ls1582]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1588 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 2 3 1 5 0 6]) 16 :=
  lowBound (l := [ls1, ls92, ls1588]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1588_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1637 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 3 1 2 6 5 0]) 16 :=
  lowBound (l := [ls1, ls92, ls1637]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1637_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1660 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 4 3 5 1 2 0 6]) 16 :=
  lowBound (l := [ls1, ls92, ls1660]) (d := 7)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1660_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 5 2 4 3 6 0 1]) 16 :=
  lowBound (l := [ls1, ls92, ls1964]) (d := 10)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1964_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_1975 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 5 2 6 3 1 0 4]) 16 :=
  lowBound (l := [ls1, ls92, ls1975]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls1975_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_92_2099 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 2 4 5 6 3 1, perm7 5 4 6 3 2 0 1]) 16 :=
  lowBound (l := [ls1, ls92, ls2099]) (d := 8)
    (lowCons ls1_ok (lowCons ls92_ok (lowCons ls2099_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_372 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 1 0 3 2 4 5 6]) 16 :=
  lowBound (l := [ls1, ls225, ls372]) (d := 13)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls372_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_379 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls1, ls225, ls379]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_407 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 1 0 5 6 4 3 2]) 16 :=
  lowBound (l := [ls1, ls225, ls407]) (d := 9)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls407_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_424 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 1 2 0 4 5 3 6]) 16 :=
  lowBound (l := [ls1, ls225, ls424]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_567 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls1, ls225, ls567]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_879 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 2 3 5 1 0 4 6]) 16 :=
  lowBound (l := [ls1, ls225, ls879]) (d := 7)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls879_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_906 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls1, ls225, ls906]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_924 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 2 4 3 0 1 6 5]) 16 :=
  lowBound (l := [ls1, ls225, ls924]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls924_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_925 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls1, ls225, ls925]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls925_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_985 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 2 5 3 0 4 6 1]) 16 :=
  lowBound (l := [ls1, ls225, ls985]) (d := 8)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls985_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_225_1545 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 4 5 6 1 3 2, perm7 4 1 5 6 0 3 2]) 16 :=
  lowBound (l := [ls1, ls225, ls1545]) (d := 10)
    (lowCons ls1_ok (lowCons ls225_ok (lowCons ls1545_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
