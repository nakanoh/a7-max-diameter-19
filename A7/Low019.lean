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
public import A7.LData010
public import A7.LData013
public import A7.LData015
public import A7.LData019

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_1_12_903_2071 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 1 5 6, perm7 5 4 2 3 1 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls903, ls2071]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls903_ok (lowCons ls2071_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_904_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 0 3 5 6 1, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls904, ls1936]) (d := 8)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls904_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_906 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 0 5 1 6 3]) 16 :=
  lowBound (l := [ls1, ls12, ls906]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls906_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_907 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 0 5 3 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls907]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls907_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_915 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 1 3 0 6 5]) 16 :=
  lowBound (l := [ls1, ls12, ls915]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls915_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_943 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 5 3 1 6 0]) 16 :=
  lowBound (l := [ls1, ls12, ls943]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls943_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_944 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 4 5 3 6 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls944]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls944_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_964_1710 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 4 5 2 3 0 1 6]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls1710]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls1710_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_964_1770 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 4 6 2 3 0 5 1]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls1770]) (d := 12)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls1770_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_964_1936 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 5 2 1 3 4 0 6]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls1936]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls1936_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_964_2132 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 5 6 2 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls2132]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls2132_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_964_2296 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 6 2 1 3 4 5 0]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls2296]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls2296_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_964_2492 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 3 4 1 6, perm7 6 5 2 3 4 1 0]) 16 :=
  lowBound (l := [ls1, ls12, ls964, ls2492]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls964_ok (lowCons ls2492_ok lowNil))))
    (by decide) (by decide +kernel)

theorem low_1_12_967 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 4 3 6 1]) 16 :=
  lowBound (l := [ls1, ls12, ls967]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls967_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_971 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 0 6 4 3 1]) 16 :=
  lowBound (l := [ls1, ls12, ls971]) (d := 11)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls971_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_976 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 1 3 4 6 0]) 16 :=
  lowBound (l := [ls1, ls12, ls976]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls976_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_1002 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 4 3 0 6 1]) 16 :=
  lowBound (l := [ls1, ls12, ls1002]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1002_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_1014 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 0 1 4]) 16 :=
  lowBound (l := [ls1, ls12, ls1014]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1014_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_1015 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 1 4 0]) 16 :=
  lowBound (l := [ls1, ls12, ls1015]) (d := 10)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1015_ok lowNil)))
    (by decide) (by decide +kernel)

theorem low_1_12_1016 : DiamLE (pick [perm7 0 1 2 3 5 6 4, perm7 0 1 3 2 4 6 5, perm7 2 5 6 3 4 0 1]) 16 :=
  lowBound (l := [ls1, ls12, ls1016]) (d := 9)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls1016_ok lowNil)))
    (by decide) (by decide +kernel)

end A7
