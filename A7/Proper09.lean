module

public import A7.Prune
public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData004
public import A7.LData007
public import A7.LData008
public import A7.LData010
public import A7.LData011
public import A7.LData013
public import A7.LData016
public import A7.LData019
public import A7.LData021
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_1_375 : Block [lp1, lp375] 0xffffffffeff7fff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff8 ∧ Absent [lp1, lp375] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls375]) (d := 7) (j := 60)
    (lowCons ls1_ok (lowCons ls375_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_376 : Block [lp1, lp376] 0xfffffeffffeffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff8 ∧ Absent [lp1, lp376] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls376]) (d := 7) (j := 60)
    (lowCons ls1_ok (lowCons ls376_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_390 : Block [lp1, lp390] 0xffffffdbfffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff8 ∧ Absent [lp1, lp390] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls390]) (d := 8) (j := 60)
    (lowCons ls1_ok (lowCons ls390_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_391 : Block [lp1, lp391] 0xffffbff7fffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff8 ∧ Absent [lp1, lp391] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls391]) (d := 10) (j := 60)
    (lowCons ls1_ok (lowCons ls391_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_423 : Block [lp1, lp423] 0xff7000000000000000000000000000000000000000000000000000000000000000000000000ff7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8 ∧ Absent [lp1, lp423] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls423]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls423_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_424 : Block [lp1, lp424] 0xfbf000000000000000000000000000000000000000000000000000000000000000000000000fef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff8 ∧ Absent [lp1, lp424] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls424]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls424_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_432 : Block [lp1, lp432] 0x6000000000000000000000000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 ∧ Absent [lp1, lp432] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 :=
  proper_check (ls := [ls1, ls432]) (d := 3) (j := 3)
    (lowCons ls1_ok (lowCons ls432_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_432_480 : Block [lp1, lp432, lp480] 0x7007000000000007007000000000007006000000000000000000000000000000000000000000000000000000007007000000000007007000000000006007000000000000000000000000000000000000000000000000000000007006000000000006007000000000007007000000000000000000000000000000000000000000000000000000007007000000000007007000000000007000 ∧ Absent [lp1, lp432, lp480] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8 :=
  proper_check (ls := [ls1, ls432, ls480]) (d := 5) (j := 3)
    (lowCons ls1_ok (lowCons ls432_ok (lowCons ls480_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_432_481 : Block [lp1, lp432, lp481] 0x7007000000000007007000000000007006000000000000000000000000000000000000000000000000000000007007000000000007007000000000005007000000000000000000000000000000000000000000000000000000007005000000000006007000000000007007000000000000000000000000000000000000000000000000000000007007000000000007007000000000007000 ∧ Absent [lp1, lp432, lp481] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8 :=
  proper_check (ls := [ls1, ls432, ls481]) (d := 5) (j := 3)
    (lowCons ls1_ok (lowCons ls432_ok (lowCons ls481_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3 : Block [lp3] 0x0 ∧ Absent [lp3] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6 :=
  proper_check (ls := [ls3]) (d := 1) (j := 1)
    (lowCons ls3_ok lowNil)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8 : Block [lp3, lp8] 0x800 ∧ Absent [lp3, lp8] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6f6 :=
  proper_check (ls := [ls3, ls8]) (d := 2) (j := 1)
    (lowCons ls3_ok (lowCons ls8_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12 : Block [lp3, lp8, lp12] 0xfffffffffffeef6 ∧ Absent [lp3, lp8, lp12] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12]) (d := 7) (j := 60)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12_195 : Block [lp3, lp8, lp12, lp195] 0xfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeef6 ∧ Absent [lp3, lp8, lp12, lp195] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12, ls195]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok (lowCons ls195_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12_207 : Block [lp3, lp8, lp12, lp207] 0xffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffeef6 ∧ Absent [lp3, lp8, lp12, lp207] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12, ls207]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok (lowCons ls207_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12_271 : Block [lp3, lp8, lp12, lp271] 0xffffefffffffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeef6 ∧ Absent [lp3, lp8, lp12, lp271] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12, ls271]) (d := 9) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok (lowCons ls271_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12_283 : Block [lp3, lp8, lp12, lp283] 0xfffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeef6 ∧ Absent [lp3, lp8, lp12, lp283] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12, ls283]) (d := 9) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok (lowCons ls283_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_12_319 : Block [lp3, lp8, lp12, lp319] 0xffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeef6 ∧ Absent [lp3, lp8, lp12, lp319] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls12, ls319]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls12_ok (lowCons ls319_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_13 : Block [lp3, lp8, lp13] 0xfffffffffffdef6 ∧ Absent [lp3, lp8, lp13] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls8, ls13]) (d := 7) (j := 60)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls13_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_13_152 : Block [lp3, lp8, lp13, lp152] 0xfffffffffffffffffefffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffdef6 ∧ Absent [lp3, lp8, lp13, lp152] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls13, ls152]) (d := 9) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls13_ok (lowCons ls152_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_13_317 : Block [lp3, lp8, lp13, lp317] 0xffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdef6 ∧ Absent [lp3, lp8, lp13, lp317] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls13, ls317]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls13_ok (lowCons ls317_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_13_328 : Block [lp3, lp8, lp13, lp328] 0xfffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdef6 ∧ Absent [lp3, lp8, lp13, lp328] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls13, ls328]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls13_ok (lowCons ls328_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_73 : Block [lp3, lp8, lp73] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdfffffffffffffffef6 ∧ Absent [lp3, lp8, lp73] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls73]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls73_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_75 : Block [lp3, lp8, lp75] 0xffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffff7fffffffffffffffef6 ∧ Absent [lp3, lp8, lp75] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls75]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls75_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_8_83 : Block [lp3, lp8, lp83] 0xffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffef6 ∧ Absent [lp3, lp8, lp83] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls8, ls83]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls8_ok (lowCons ls83_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
