module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData011
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData019
public import A7.LData029

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_68_1160 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 2 5 6 4 0]) 16 :=
  lowBound (l := [ls16, ls68, ls1160]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1160_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1161 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 2 6 0 4 5]) 16 :=
  lowBound (l := [ls16, ls68, ls1161]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1161_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1163 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 2 6 5 0 4]) 16 :=
  lowBound (l := [ls16, ls68, ls1163]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1163_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1181 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 5 2 6 0 4]) 16 :=
  lowBound (l := [ls16, ls68, ls1181]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1181_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1182 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls16, ls68, ls1182]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1186 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls16, ls68, ls1186]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1193 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 6 2 5 4 0]) 16 :=
  lowBound (l := [ls16, ls68, ls1193]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1193_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1194 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 6 4 0 2 5]) 16 :=
  lowBound (l := [ls16, ls68, ls1194]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1194_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1198 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls16, ls68, ls1198]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1520 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 4 1 2 5 6 0 3]) 16 :=
  lowBound (l := [ls16, ls68, ls1520]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1520_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1522 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 4 1 2 6 3 0 5]) 16 :=
  lowBound (l := [ls16, ls68, ls1522]) (d := 7)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1522_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1546 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 4 1 5 6 2 0 3]) 16 :=
  lowBound (l := [ls16, ls68, ls1546]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1546_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_68_1553 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 1 5 6 4 3, perm7 4 1 6 2 5 0 3]) 16 :=
  lowBound (l := [ls16, ls68, ls1553]) (d := 8)
    (lowCons ls16_ok (lowCons ls68_ok (lowCons ls1553_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_373 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 1 0 3 2 5 6 4]) 16 :=
  lowBound (l := [ls16, ls73, ls373]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls373_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_377 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 1 0 3 4 6 5 2]) 16 :=
  lowBound (l := [ls16, ls73, ls377]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls377_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_378 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 1 0 3 5 2 4 6]) 16 :=
  lowBound (l := [ls16, ls73, ls378]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls378_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_391 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 1 0 4 5 3 2 6]) 16 :=
  lowBound (l := [ls16, ls73, ls391]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls391_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_394 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 1 0 4 6 3 5 2]) 16 :=
  lowBound (l := [ls16, ls73, ls394]) (d := 7)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls394_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_793 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 3 0 5 6 4]) 16 :=
  lowBound (l := [ls16, ls73, ls793]) (d := 10)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls793_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_16_73_794 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 0 2 3 1 5 6 4, perm7 2 1 3 0 6 4 5]) 16 :=
  lowBound (l := [ls16, ls73, ls794]) (d := 8)
    (lowCons ls16_ok (lowCons ls73_ok (lowCons ls794_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
