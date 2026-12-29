module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData010
public import A7.LData015
public import A7.LData017
public import A7.LData018
public import A7.LData019
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_73_425_632 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 5 3 4 6 2 0]) 16 :=
  lowBound (l := [ls73, ls425, ls632]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls632_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_635 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 5 3 6 4 0 2]) 16 :=
  lowBound (l := [ls73, ls425, ls635]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls635_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_637 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 5 4 0 3 6 2]) 16 :=
  lowBound (l := [ls73, ls425, ls637]) (d := 7)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls637_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_640 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 5 4 2 3 0 6]) 16 :=
  lowBound (l := [ls73, ls425, ls640]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls640_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_655 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls73, ls425, ls655]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_695 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 1 6 3 5 4 2 0]) 16 :=
  lowBound (l := [ls73, ls425, ls695]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls695_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_1198 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 3 1 6 5 2 0 4]) 16 :=
  lowBound (l := [ls73, ls425, ls1198]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls1198_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_1301 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 3 4 5 1 6 0 2]) 16 :=
  lowBound (l := [ls73, ls425, ls1301]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls1301_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_425_1664 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 0 4 6 5 3, perm7 4 3 5 2 6 0 1]) 16 :=
  lowBound (l := [ls73, ls425, ls1664]) (d := 8)
    (lowCons ls73_ok (lowCons ls425_ok (lowCons ls1664_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_436 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls73, ls436]) (d := 12)
    (lowCons ls73_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_437 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 3 4 6 0 5]) 16 :=
  lowBound (l := [ls73, ls437]) (d := 10)
    (lowCons ls73_ok (lowCons ls437_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_445_485 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 1 3 0 4 6 2 5]) 16 :=
  lowBound (l := [ls73, ls445, ls485]) (d := 8)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls485_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_558 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 1 4 2 5 0 6 3]) 16 :=
  lowBound (l := [ls73, ls445, ls558]) (d := 9)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls558_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_573 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 1 4 3 6 0 5 2]) 16 :=
  lowBound (l := [ls73, ls445, ls573]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls573_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_579 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 1 4 5 2 0 3 6]) 16 :=
  lowBound (l := [ls73, ls445, ls579]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls579_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_655 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls73, ls445, ls655]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_836 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 2 1 6 4 5 3 0]) 16 :=
  lowBound (l := [ls73, ls445, ls836]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls836_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_1073 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 2 6 5 1 4 0 3]) 16 :=
  lowBound (l := [ls73, ls445, ls1073]) (d := 8)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls1073_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_1242 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 3 2 5 4 0 1 6]) 16 :=
  lowBound (l := [ls73, ls445, ls1242]) (d := 8)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls1242_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_445_1283 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 2 4 0 5 6 3, perm7 3 4 1 6 5 0 2]) 16 :=
  lowBound (l := [ls73, ls445, ls1283]) (d := 7)
    (lowCons ls73_ok (lowCons ls445_ok (lowCons ls1283_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
