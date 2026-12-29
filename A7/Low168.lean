module

public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData005
public import A7.LData006
public import A7.LData007
public import A7.LData008
public import A7.LData009
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData017
public import A7.LData023
public import A7.LData032

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_73_558_826 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 2 1 5 6 3 0 4]) 16 :=
  lowBound (l := [ls73, ls558, ls826]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls826_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_944 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls73, ls558, ls944]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_956 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 2 4 6 3 5 1 0]) 16 :=
  lowBound (l := [ls73, ls558, ls956]) (d := 9)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls956_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_1172 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 3 1 4 5 6 0 2]) 16 :=
  lowBound (l := [ls73, ls558, ls1172]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls1172_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_558_1186 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 5 0 6 3, perm7 3 1 5 6 2 4 0]) 16 :=
  lowBound (l := [ls73, ls558, ls1186]) (d := 8)
    (lowCons ls73_ok (lowCons ls558_ok (lowCons ls1186_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_561_655 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 0 3 5, perm7 1 5 6 3 2 0 4]) 16 :=
  lowBound (l := [ls73, ls561, ls655]) (d := 8)
    (lowCons ls73_ok (lowCons ls561_ok (lowCons ls655_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_561_704 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 0 3 5, perm7 1 6 4 3 5 2 0]) 16 :=
  lowBound (l := [ls73, ls561, ls704]) (d := 7)
    (lowCons ls73_ok (lowCons ls561_ok (lowCons ls704_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_561_836 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 2 6 0 3 5, perm7 2 1 6 4 5 3 0]) 16 :=
  lowBound (l := [ls73, ls561, ls836]) (d := 7)
    (lowCons ls73_ok (lowCons ls561_ok (lowCons ls836_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_73_567 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls73, ls567]) (d := 13)
    (lowCons ls73_ok (lowCons ls567_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_572 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 3 5 6 0 2]) 16 :=
  lowBound (l := [ls73, ls572]) (d := 11)
    (lowCons ls73_ok (lowCons ls572_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_575 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 3 6 5 2 0]) 16 :=
  lowBound (l := [ls73, ls575]) (d := 11)
    (lowCons ls73_ok (lowCons ls575_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_585 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 5 6 0 2 3]) 16 :=
  lowBound (l := [ls73, ls585]) (d := 11)
    (lowCons ls73_ok (lowCons ls585_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_586 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 5 6 2 3 0]) 16 :=
  lowBound (l := [ls73, ls586]) (d := 10)
    (lowCons ls73_ok (lowCons ls586_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_597 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 6 5 0 3 2]) 16 :=
  lowBound (l := [ls73, ls597]) (d := 11)
    (lowCons ls73_ok (lowCons ls597_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_73_598 : DiamLE (pick [perm7 0 2 3 1 5 6 4, perm7 1 4 6 5 2 0 3]) 16 :=
  lowBound (l := [ls73, ls598]) (d := 10)
    (lowCons ls73_ok (lowCons ls598_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_375_567 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 0 3 4 2 6 5, perm7 1 4 3 2 0 6 5]) 16 :=
  lowBound (l := [ls373, ls375, ls567]) (d := 8)
    (lowCons ls373_ok (lowCons ls375_ok (lowCons ls567_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_373_423 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 2 0 4 3 6 5]) 16 :=
  lowBound (l := [ls373, ls423]) (d := 12)
    (lowCons ls373_ok (lowCons ls423_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_436 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 2 3 4 5 6 0]) 16 :=
  lowBound (l := [ls373, ls436]) (d := 11)
    (lowCons ls373_ok (lowCons ls436_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_445 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 2 4 0 5 6 3]) 16 :=
  lowBound (l := [ls373, ls445]) (d := 12)
    (lowCons ls373_ok (lowCons ls445_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_373_451 : DiamLE (pick [perm7 1 0 3 2 5 6 4, perm7 1 2 4 5 3 6 0]) 16 :=
  lowBound (l := [ls373, ls451]) (d := 10)
    (lowCons ls373_ok (lowCons ls451_ok lowNil))
    (by decide) (by decide +kernel)

end A7
