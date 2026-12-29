module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData018
public import A7.LData023
public import A7.LData024
public import A7.LData031

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_64_145_1532 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 4 1 3 5 6 2 0]) 16 :=
  lowBound (l := [ls64, ls145, ls1532]) (d := 9)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls1532_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_1589 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 4 2 3 1 6 5 0]) 16 :=
  lowBound (l := [ls64, ls145, ls1589]) (d := 7)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls1589_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_1599 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 4 2 5 1 0 3 6]) 16 :=
  lowBound (l := [ls64, ls145, ls1599]) (d := 8)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls1599_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_145_1604 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 5 6 2, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls64, ls145, ls1604]) (d := 9)
    (lowCons ls64_ok (lowCons ls145_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_425 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls64, ls146, ls425]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_427 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 1 2 0 5 4 6 3]) 16 :=
  lowBound (l := [ls64, ls146, ls427]) (d := 8)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls427_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_640 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls64, ls146, ls640]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_645 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 1 5 4 6 0 3 2]) 16 :=
  lowBound (l := [ls64, ls146, ls645]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls645_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_868 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 3 4 1 5 0 6]) 16 :=
  lowBound (l := [ls64, ls146, ls868]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls868_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_892 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 3 6 1 4 0 5]) 16 :=
  lowBound (l := [ls64, ls146, ls892]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls892_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_895 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 3 6 4 1 5 0]) 16 :=
  lowBound (l := [ls64, ls146, ls895]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls895_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_929 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 4 3 1 6 0 5]) 16 :=
  lowBound (l := [ls64, ls146, ls929]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls929_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1001 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 5 4 1 6 0 3]) 16 :=
  lowBound (l := [ls64, ls146, ls1001]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1001_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1002 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls64, ls146, ls1002]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1015 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls64, ls146, ls1015]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1045 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 2 6 3 0 4 1 5]) 16 :=
  lowBound (l := [ls64, ls146, ls1045]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1045_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1535 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 4 1 3 6 5 0 2]) 16 :=
  lowBound (l := [ls64, ls146, ls1535]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1535_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1604 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 4 2 5 3 6 1 0]) 16 :=
  lowBound (l := [ls64, ls146, ls1604]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1604_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_146_1900 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 1 6 2 5, perm7 5 1 4 2 3 6 0]) 16 :=
  lowBound (l := [ls64, ls146, ls1900]) (d := 7)
    (lowCons ls64_ok (lowCons ls146_ok (lowCons ls1900_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_152_364 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 3 4 5 6 1 2, perm7 1 0 2 4 5 6 3]) 16 :=
  lowBound (l := [ls64, ls152, ls364]) (d := 10)
    (lowCons ls64_ok (lowCons ls152_ok (lowCons ls364_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
