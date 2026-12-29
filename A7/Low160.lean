module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData014
public import A7.LData015
public import A7.LData016
public import A7.LData017
public import A7.LData023
public import A7.LData024
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_505_2063 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 5 2 6, perm7 5 4 1 6 3 2 0]) 16 :=
  lowBound (l := [ls64, ls505, ls2063]) (d := 7)
    (lowCons ls64_ok (lowCons ls505_ok (lowCons ls2063_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_506 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 0 6 5 2]) 16 :=
  lowBound (l := [ls64, ls506]) (d := 12)
    (lowCons ls64_ok (lowCons ls506_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_508 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 2 5 6 0]) 16 :=
  lowBound (l := [ls64, ls508]) (d := 10)
    (lowCons ls64_ok (lowCons ls508_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_509_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 2 6 0 5, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls509, ls1194]) (d := 7)
    (lowCons ls64_ok (lowCons ls509_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_509_1219 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 2 6 0 5, perm7 3 2 1 5 4 6 0]) 16 :=
  lowBound (l := [ls64, ls509, ls1219]) (d := 8)
    (lowCons ls64_ok (lowCons ls509_ok (lowCons ls1219_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_510_1655 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 5 0 6 2, perm7 4 3 2 6 5 0 1]) 16 :=
  lowBound (l := [ls64, ls510, ls1655]) (d := 7)
    (lowCons ls64_ok (lowCons ls510_ok (lowCons ls1655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_510_1943 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 5 0 6 2, perm7 5 2 1 6 4 3 0]) 16 :=
  lowBound (l := [ls64, ls510, ls1943]) (d := 7)
    (lowCons ls64_ok (lowCons ls510_ok (lowCons ls1943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_511 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 5 2 0 6]) 16 :=
  lowBound (l := [ls64, ls511]) (d := 10)
    (lowCons ls64_ok (lowCons ls511_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_512 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 5 6 2 0]) 16 :=
  lowBound (l := [ls64, ls512]) (d := 10)
    (lowCons ls64_ok (lowCons ls512_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_513 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 0 2 5]) 16 :=
  lowBound (l := [ls64, ls513]) (d := 9)
    (lowCons ls64_ok (lowCons ls513_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_514_643 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 2 5 0, perm7 1 5 4 3 2 6 0]) 16 :=
  lowBound (l := [ls64, ls514, ls643]) (d := 7)
    (lowCons ls64_ok (lowCons ls514_ok (lowCons ls643_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_514_1198 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 2 5 0, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls64, ls514, ls1198]) (d := 7)
    (lowCons ls64_ok (lowCons ls514_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_514_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 2 5 0, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls514, ls1231]) (d := 7)
    (lowCons ls64_ok (lowCons ls514_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_514_1292 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 2 5 0, perm7 3 4 2 5 6 0 1]) 16 :=
  lowBound (l := [ls64, ls514, ls1292]) (d := 7)
    (lowCons ls64_ok (lowCons ls514_ok (lowCons ls1292_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_515 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 4 6 5 0 2]) 16 :=
  lowBound (l := [ls64, ls515]) (d := 10)
    (lowCons ls64_ok (lowCons ls515_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_516 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 0 2 4 6]) 16 :=
  lowBound (l := [ls64, ls516]) (d := 13)
    (lowCons ls64_ok (lowCons ls516_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_518 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 0 6 2 4]) 16 :=
  lowBound (l := [ls64, ls518]) (d := 10)
    (lowCons ls64_ok (lowCons ls518_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_519 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 2 0 6 4]) 16 :=
  lowBound (l := [ls64, ls519]) (d := 10)
    (lowCons ls64_ok (lowCons ls519_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_522 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 4 0 2 6]) 16 :=
  lowBound (l := [ls64, ls522]) (d := 12)
    (lowCons ls64_ok (lowCons ls522_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_523 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 1 3 5 4 2 6 0]) 16 :=
  lowBound (l := [ls64, ls523]) (d := 9)
    (lowCons ls64_ok (lowCons ls523_ok lowNil))
    (by decide) (by decide +kernel)

end A7
