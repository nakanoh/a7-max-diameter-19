module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData006
public import A7.LData008
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData018
public import A7.LData021
public import A7.LData023
public import A7.LData024
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_905 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 0 3 6 1 5]) 16 :=
  lowBound (l := [ls16, ls905]) (d := 10)
    (lowCons ls16_ok (lowCons ls905_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_906 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls16, ls906]) (d := 12)
    (lowCons ls16_ok (lowCons ls906_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_911 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 0 6 5 1 3]) 16 :=
  lowBound (l := [ls16, ls911]) (d := 13)
    (lowCons ls16_ok (lowCons ls911_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_915 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 1 3 0 6 5]) 16 :=
  lowBound (l := [ls16, ls915]) (d := 14)
    (lowCons ls16_ok (lowCons ls915_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_916 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 1 3 5 0 6]) 16 :=
  lowBound (l := [ls16, ls916]) (d := 11)
    (lowCons ls16_ok (lowCons ls916_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_918 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 1 5 0 3 6]) 16 :=
  lowBound (l := [ls16, ls918]) (d := 9)
    (lowCons ls16_ok (lowCons ls918_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_920 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 1 5 6 0 3]) 16 :=
  lowBound (l := [ls16, ls920]) (d := 11)
    (lowCons ls16_ok (lowCons ls920_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_922 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 1 6 3 0 5]) 16 :=
  lowBound (l := [ls16, ls922]) (d := 10)
    (lowCons ls16_ok (lowCons ls922_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_925 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 3 0 5 1 6]) 16 :=
  lowBound (l := [ls16, ls925]) (d := 12)
    (lowCons ls16_ok (lowCons ls925_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_926 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 3 0 6 5 1]) 16 :=
  lowBound (l := [ls16, ls926]) (d := 14)
    (lowCons ls16_ok (lowCons ls926_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_928 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 3 1 5 6 0]) 16 :=
  lowBound (l := [ls16, ls928]) (d := 12)
    (lowCons ls16_ok (lowCons ls928_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_929 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 3 1 6 0 5]) 16 :=
  lowBound (l := [ls16, ls929]) (d := 9)
    (lowCons ls16_ok (lowCons ls929_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_938 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 4 5 0 6 1 3]) 16 :=
  lowBound (l := [ls16, ls938]) (d := 11)
    (lowCons ls16_ok (lowCons ls938_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_64_65_1167 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 1 4 6 3 5, perm7 3 1 4 2 0 6 5]) 16 :=
  lowBound (l := [ls64, ls65, ls1167]) (d := 8)
    (lowCons ls64_ok (lowCons ls65_ok (lowCons ls1167_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_65_1172 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 1 4 6 3 5, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls64, ls65, ls1172]) (d := 7)
    (lowCons ls64_ok (lowCons ls65_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_421 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 5 6 4]) 16 :=
  lowBound (l := [ls64, ls73, ls421]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls421_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_422 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 2 0 3 6 4 5]) 16 :=
  lowBound (l := [ls64, ls73, ls422]) (d := 9)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls422_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_425 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3]) 16 :=
  lowBound (l := [ls64, ls73, ls425]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls425_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_426 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 2 0 5 3 4 6]) 16 :=
  lowBound (l := [ls64, ls73, ls426]) (d := 8)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls426_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_64_73_505 : DiamLE (pick [perm7 0 2 1 4 5 6 3, perm7 0 2 3 1 5 6 4, perm7 1 3 4 0 5 2 6]) 16 :=
  lowBound (l := [ls64, ls73, ls505]) (d := 7)
    (lowCons ls64_ok (lowCons ls73_ok (lowCons ls505_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
