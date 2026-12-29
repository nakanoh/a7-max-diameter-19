module

public import A7.LData000
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData009
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData019
public import A7.LData024
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_73_445_1343 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 3 5 1 6 4 2 0]) 16 :=
  lowBound (l := [ls73, ls445, ls1343]) (d := 9)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls1343_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_1787 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 4 6 3 5 2 1 0]) 16 :=
  lowBound (l := [ls73, ls445, ls1787]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls1787_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_446 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 6 3 5]) 16 :=
  lowBound (l := [ls73, ls446]) (d := 10)
    (lowCons ls73_ok (lowCons ls446_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_451 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 3 6 0]) 16 :=
  lowBound (l := [ls73, ls451]) (d := 11)
    (lowCons ls73_ok (lowCons ls451_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_452_550 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 1 4 0 6 3 2 5]) 16 :=
  lowBound (l := [ls73, ls452, ls550]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls550_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_680 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 1 6 2 4 5 3 0]) 16 :=
  lowBound (l := [ls73, ls452, ls680]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls680_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_838 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 2 1 6 5 3 4 0]) 16 :=
  lowBound (l := [ls73, ls452, ls838]) (d := 8)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls838_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_873 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 2 3 4 6 0 5 1]) 16 :=
  lowBound (l := [ls73, ls452, ls873]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls873_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_1062 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 2 6 4 3 0 1 5]) 16 :=
  lowBound (l := [ls73, ls452, ls1062]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls1062_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_1338 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 3 5 1 4 0 2 6]) 16 :=
  lowBound (l := [ls73, ls452, ls1338]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls1338_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_452_1424 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 5 6 0 3, perm7 3 6 4 2 5 1 0]) 16 :=
  lowBound (l := [ls73, ls452, ls1424]) (d := 7)
    (lowCons ls73_ok (lowCons ls452_ok (lowCons ls1424_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_455 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 6 5 3 0]) 16 :=
  lowBound (l := [ls73, ls455]) (d := 10)
    (lowCons ls73_ok (lowCons ls455_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_547 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 0 5 3 6 2]) 16 :=
  lowBound (l := [ls73, ls547]) (d := 11)
    (lowCons ls73_ok (lowCons ls547_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_548_640 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 0 5 6 2 3, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls73, ls548, ls640]) (d := 8)
    (lowCons ls73_ok (lowCons ls548_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_548_708 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 0 5 6 2 3, perm7 1 6 5 0 2 3 4]) 16 :=
  lowBound (l := [ls73, ls548, ls708]) (d := 7)
    (lowCons ls73_ok (lowCons ls548_ok (lowCons ls708_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_548_1182 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 0 5 6 2 3, perm7 3 1 5 4 0 6 2]) 16 :=
  lowBound (l := [ls73, ls548, ls1182]) (d := 7)
    (lowCons ls73_ok (lowCons ls548_ok (lowCons ls1182_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_631 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 1 5 3 4 2 0 6]) 16 :=
  lowBound (l := [ls73, ls558, ls631]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls631_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_644 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 1 5 4 3 6 0 2]) 16 :=
  lowBound (l := [ls73, ls558, ls644]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls644_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_700 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 1 6 4 2 3 5 0]) 16 :=
  lowBound (l := [ls73, ls558, ls700]) (d := 7)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls700_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_704 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls73, ls558, ls704]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
