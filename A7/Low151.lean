module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData007
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData022

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_73_510 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 3 4 5 0 6 2]) 16 :=
  lowBound (l := [ls64, ls73, ls510]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls510_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_534 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 3 6 4 0 5 2]) 16 :=
  lowBound (l := [ls64, ls73, ls534]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls534_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_573 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls64, ls73, ls573]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_582 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 4 5 3 0 6 2]) 16 :=
  lowBound (l := [ls64, ls73, ls582]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls582_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_640 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls64, ls73, ls640]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_649 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 5 6 0 3 2 4]) 16 :=
  lowBound (l := [ls64, ls73, ls649]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls649_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_653 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 5 6 2 4 0 3]) 16 :=
  lowBound (l := [ls64, ls73, ls653]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls653_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_654 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 5 6 3 0 4 2]) 16 :=
  lowBound (l := [ls64, ls73, ls654]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls654_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_686 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 6 3 0 5 2 4]) 16 :=
  lowBound (l := [ls64, ls73, ls686]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls686_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_691 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 6 3 4 2 5 0]) 16 :=
  lowBound (l := [ls64, ls73, ls691]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls691_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_693 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 6 3 5 0 4 2]) 16 :=
  lowBound (l := [ls64, ls73, ls693]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls693_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_715 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 6 5 3 2 4 0]) 16 :=
  lowBound (l := [ls64, ls73, ls715]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls715_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls73, ls1172]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1175 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 1 4 6 5 2 0]) 16 :=
  lowBound (l := [ls64, ls73, ls1175]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1175_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1194 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls64, ls73, ls1194]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1198 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls64, ls73, ls1198]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1213 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 2 1 0 5 6 4]) 16 :=
  lowBound (l := [ls64, ls73, ls1213]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1213_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1226 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 2 4 0 6 5 1]) 16 :=
  lowBound (l := [ls64, ls73, ls1226]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1226_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1231 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 2 4 5 1 0 6]) 16 :=
  lowBound (l := [ls64, ls73, ls1231]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1231_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_1259 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 3 2 6 5 4 0 1]) 16 :=
  lowBound (l := [ls64, ls73, ls1259]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls1259_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
