module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData011
public import A7.LData014
public import A7.LData016
public import A7.LData021
public import A7.LData024

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_92_379 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 6 3 1, perm7 1 0 3 5 4 6 2]) 16 :=
  lowBound (l := [ls16, ls92, ls379]) (d := 7)
    (lowCons ls16_ok (lowCons ls92_ok (lowCons ls379_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_92_392 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 6 3 1, perm7 1 0 4 5 6 3 2]) 16 :=
  lowBound (l := [ls16, ls92, ls392]) (d := 7)
    (lowCons ls16_ok (lowCons ls92_ok (lowCons ls392_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_92_407 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 6 3 1, perm7 1 0 5 6 4 3 2]) 16 :=
  lowBound (l := [ls16, ls92, ls407]) (d := 7)
    (lowCons ls16_ok (lowCons ls92_ok (lowCons ls407_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_92_812 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 6 3 1, perm7 2 1 4 5 6 3 0]) 16 :=
  lowBound (l := [ls16, ls92, ls812]) (d := 8)
    (lowCons ls16_ok (lowCons ls92_ok (lowCons ls812_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_92_1198 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 5 6 3 1, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls16, ls92, ls1198]) (d := 7)
    (lowCons ls16_ok (lowCons ls92_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_376 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 1 0 3 4 5 2 6]) 16 :=
  lowBound (l := [ls16, ls93, ls376]) (d := 8)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls376_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_381 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 1 0 3 6 2 5 4]) 16 :=
  lowBound (l := [ls16, ls93, ls381]) (d := 7)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls381_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_388 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 1 0 4 3 5 6 2]) 16 :=
  lowBound (l := [ls16, ls93, ls388]) (d := 7)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls388_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_390 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 1 0 4 5 2 6 3]) 16 :=
  lowBound (l := [ls16, ls93, ls390]) (d := 7)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls390_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_401 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 1 0 5 3 6 4 2]) 16 :=
  lowBound (l := [ls16, ls93, ls401]) (d := 9)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls401_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_813 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 2 1 4 6 0 3 5]) 16 :=
  lowBound (l := [ls16, ls93, ls813]) (d := 8)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls813_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_93_824 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 4 6 1 3 5, perm7 2 1 5 4 6 0 3]) 16 :=
  lowBound (l := [ls16, ls93, ls824]) (d := 7)
    (lowCons ls16_ok (lowCons ls93_ok (lowCons ls824_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_421 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls16, ls421]) (d := 11)
    (lowCons ls16_ok (lowCons ls421_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_423 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls16, ls423]) (d := 11)
    (lowCons ls16_ok (lowCons ls423_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_425 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls16, ls425]) (d := 11)
    (lowCons ls16_ok (lowCons ls425_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_428 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 0 5 6 3 4]) 16 :=
  lowBound (l := [ls16, ls428]) (d := 10)
    (lowCons ls16_ok (lowCons ls428_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_431 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 0 6 5 4 3]) 16 :=
  lowBound (l := [ls16, ls431]) (d := 12)
    (lowCons ls16_ok (lowCons ls431_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_432 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 0 4 6 5]) 16 :=
  lowBound (l := [ls16, ls432]) (d := 11)
    (lowCons ls16_ok (lowCons ls432_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_434 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 0 6 5 4]) 16 :=
  lowBound (l := [ls16, ls434]) (d := 11)
    (lowCons ls16_ok (lowCons ls434_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_435 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 1 2 3 4 0 5 6]) 16 :=
  lowBound (l := [ls16, ls435]) (d := 10)
    (lowCons ls16_ok (lowCons ls435_ok lowNil))
    (by decide) (by decide +kernel)

end A7
