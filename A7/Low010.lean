module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData009

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_4_144_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls1542]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_1647 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 4 3 2 1 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls1647]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls1647_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_1903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 5 1 4 3 2 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls1903]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls1903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_2008 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 5 3 2 1 4 0 6]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls2008]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls2008_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_2263 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 6 1 4 3 2 5 0]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls2263]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls2263_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_2276 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 6 1 5 3 4 2 0]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls2276]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls2276_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_144_2368 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 4 1 2 5 6, perm7 6 3 2 1 4 5 0]) 16 :=
  lowBound (l := [ls1, ls4, ls144, ls2368]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok (lowCons ls2368_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_169_412 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 6 1 4 5 2, perm7 1 0 6 3 4 5 2]) 16 :=
  lowBound (l := [ls1, ls4, ls169, ls412]) (d := 11)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls169_ok (lowCons ls412_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_169_1189 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 3 6 1 4 5 2, perm7 3 1 6 0 4 5 2]) 16 :=
  lowBound (l := [ls1, ls4, ls169, ls1189]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls169_ok (lowCons ls1189_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_387 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 1 0 4 3 2 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls387]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls387_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_400 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 1 0 5 3 4 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls400]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls400_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_420 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 1 2 0 3 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls420]) (d := 9)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls420_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_1212 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 3 2 1 0 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls1212]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls1212_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_1542 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 4 1 5 3 0 2 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls1542]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls1542_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_1575 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 4 2 1 3 0 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls1575]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls1575_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_222_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 0 4 5 3 1 2 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls4, ls222, ls1710]) (d := 7)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_372_840 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 0 3 2 4 5 6, perm7 2 3 0 1 4 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls372, ls840]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls372_ok (lowCons ls840_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_387_903 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 0 4 3 2 5 6, perm7 2 4 0 3 1 5 6]) 16 :=
  lowBound (l := [ls1, ls4, ls387, ls903]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls387_ok (lowCons ls903_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_387_964 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 0 4 3 2 5 6, perm7 2 5 0 3 4 1 6]) 16 :=
  lowBound (l := [ls1, ls4, ls387, ls964]) (d := 8)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls387_ok (lowCons ls964_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_4_433 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 2 4 5 3 6, perm7 1 2 3 0 5 4 6]) 16 :=
  lowBound (l := [ls1, ls4, ls433]) (d := 10)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls433_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
