module

public import A7.LData000
public import A7.LData005
public import A7.LData010
public import A7.LData012
public import A7.LData014
public import A7.LData017
public import A7.LData019
public import A7.LData021
public import A7.LData024
public import A7.LData030

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem low_16_850 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 6 4 1 5]) 16 :=
  lowBound (l := [ls16, ls850]) (d := 10)
    (lowCons ls16_ok (lowCons ls850_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_851 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 0 6 5 4 1]) 16 :=
  lowBound (l := [ls16, ls851]) (d := 11)
    (lowCons ls16_ok (lowCons ls851_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_852 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 0 4 6 5]) 16 :=
  lowBound (l := [ls16, ls852]) (d := 10)
    (lowCons ls16_ok (lowCons ls852_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_854 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 0 6 5 4]) 16 :=
  lowBound (l := [ls16, ls854]) (d := 13)
    (lowCons ls16_ok (lowCons ls854_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_856 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 4 5 6 0]) 16 :=
  lowBound (l := [ls16, ls856]) (d := 13)
    (lowCons ls16_ok (lowCons ls856_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_857 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 4 6 0 5]) 16 :=
  lowBound (l := [ls16, ls857]) (d := 10)
    (lowCons ls16_ok (lowCons ls857_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_858 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 5 0 6 4]) 16 :=
  lowBound (l := [ls16, ls858]) (d := 9)
    (lowCons ls16_ok (lowCons ls858_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_859 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 5 4 0 6]) 16 :=
  lowBound (l := [ls16, ls859]) (d := 9)
    (lowCons ls16_ok (lowCons ls859_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_860 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 5 6 4 0]) 16 :=
  lowBound (l := [ls16, ls860]) (d := 11)
    (lowCons ls16_ok (lowCons ls860_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_861 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 6 0 4 5]) 16 :=
  lowBound (l := [ls16, ls861]) (d := 9)
    (lowCons ls16_ok (lowCons ls861_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_863 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 1 6 5 0 4]) 16 :=
  lowBound (l := [ls16, ls863]) (d := 9)
    (lowCons ls16_ok (lowCons ls863_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_870 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 4 5 0 1 6]) 16 :=
  lowBound (l := [ls16, ls870]) (d := 12)
    (lowCons ls16_ok (lowCons ls870_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_871 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 4 5 1 6 0]) 16 :=
  lowBound (l := [ls16, ls871]) (d := 9)
    (lowCons ls16_ok (lowCons ls871_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_872 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 4 5 6 0 1]) 16 :=
  lowBound (l := [ls16, ls872]) (d := 12)
    (lowCons ls16_ok (lowCons ls872_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_873 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 4 6 0 5 1]) 16 :=
  lowBound (l := [ls16, ls873]) (d := 11)
    (lowCons ls16_ok (lowCons ls873_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_874 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 4 6 1 0 5]) 16 :=
  lowBound (l := [ls16, ls874]) (d := 9)
    (lowCons ls16_ok (lowCons ls874_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_882 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 5 4 0 6 1]) 16 :=
  lowBound (l := [ls16, ls882]) (d := 9)
    (lowCons ls16_ok (lowCons ls882_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_883 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 5 4 1 0 6]) 16 :=
  lowBound (l := [ls16, ls883]) (d := 14)
    (lowCons ls16_ok (lowCons ls883_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_894 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 6 4 0 1 5]) 16 :=
  lowBound (l := [ls16, ls894]) (d := 10)
    (lowCons ls16_ok (lowCons ls894_ok lowNil))
    (by decide) (by decide +kernel)

theorem low_16_895 : DiamLE (pick [perm7 0 1 3 4 5 6 2, perm7 2 3 6 4 1 5 0]) 16 :=
  lowBound (l := [ls16, ls895]) (d := 11)
    (lowCons ls16_ok (lowCons ls895_ok lowNil))
    (by decide) (by decide +kernel)

end A7
