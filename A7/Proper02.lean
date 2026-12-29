module

public import A7.Prune
public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData005
public import A7.LData007
public import A7.LData009
public import A7.LData024
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_1_3_388 : Block [lp1, lp3, lp388] 0xff7ffffefffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff0 ∧ Absent [lp1, lp3, lp388] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls388]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls388_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_400 : Block [lp1, lp3, lp400] 0xffffeffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffff0 ∧ Absent [lp1, lp3, lp400] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls400]) (d := 6) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls400_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_420 : Block [lp1, lp3, lp420] 0xffe000000000000000000000000000000000000000000000000000000000000000000000000ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0 ∧ Absent [lp1, lp3, lp420] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls3, ls420]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls420_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_421 : Block [lp1, lp3, lp421] 0xffb000000000000000000000000000000000000000000000000000000000000000000000000ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff0 ∧ Absent [lp1, lp3, lp421] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls3, ls421]) (d := 3) (j := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls421_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4 : Block [lp1, lp4] 0xfa8 ∧ Absent [lp1, lp4] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls4]) (d := 3) (j := 12)
    (lowCons ls1_ok (lowCons ls4_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_28 : Block [lp1, lp4, lp28] 0xfffff7fefffffa8 ∧ Absent [lp1, lp4, lp28] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls4, ls28]) (d := 4) (j := 60)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_28_196 : Block [lp1, lp4, lp28, lp196] 0xffffffffffffffffffffffffff7fffffffffffffefffffffffffffffffffffffffffffffffffffff7fefffffa8 ∧ Absent [lp1, lp4, lp28, lp196] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls28, ls196]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls196_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_28_361 : Block [lp1, lp4, lp28, lp361] 0xffffffffffffffd000000000000000000000000000000000000000000000000000000000000000000000000000fffff7fefffffa8 ∧ Absent [lp1, lp4, lp28, lp361] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls4, ls28, ls361]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls28_ok (lowCons ls361_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_61 : Block [lp1, lp4, lp61] 0xffd000000000000fa8 ∧ Absent [lp1, lp4, lp61] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000 :=
  proper_check (ls := [ls1, ls4, ls61]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_61_361 : Block [lp1, lp4, lp61, lp361] 0xfff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000fff000000000000ffd000000000000000000000000000000000000000000000000000000000000000000000000ffd000000000000fa8 ∧ Absent [lp1, lp4, lp61, lp361] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000 :=
  proper_check (ls := [ls1, ls4, ls61, ls361]) (d := 6) (j := 12)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls361_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_61_420 : Block [lp1, lp4, lp61, lp420] 0xfff000000000000ffe000000000000000000000000000000000000000000000000000000000000000000000000ffe000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000ffd000000000000fa8 ∧ Absent [lp1, lp4, lp61, lp420] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000 :=
  proper_check (ls := [ls1, ls4, ls61, ls420]) (d := 5) (j := 12)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls61_ok (lowCons ls420_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_72 : Block [lp1, lp4, lp72] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffffffffffffffffa8 ∧ Absent [lp1, lp4, lp72] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls72]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls72_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_87 : Block [lp1, lp4, lp87] 0xffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffff7fffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp87] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls87]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls87_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_144 : Block [lp1, lp4, lp144] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp144] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls144]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls144_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_146 : Block [lp1, lp4, lp146] 0xffffffffffffffffffffffffffffffffffffffffffffffffffeffbffffffffffffffffffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp146] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls146]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls146_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_169 : Block [lp1, lp4, lp169] 0xfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp169] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls169]) (d := 8) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls169_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_222 : Block [lp1, lp4, lp222] 0xffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp222] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls222]) (d := 8) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls222_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_226 : Block [lp1, lp4, lp226] 0xffffffffffffffffffdffffffffffffffbffffffffffffffffffffffffffffffffffffffffffffffffffffffa8 ∧ Absent [lp1, lp4, lp226] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls4, ls226]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls226_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_372 : Block [lp1, lp4, lp372] 0xfffffffffffefff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffa8 ∧ Absent [lp1, lp4, lp372] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls4, ls372]) (d := 7) (j := 60)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls372_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_387 : Block [lp1, lp4, lp387] 0xffffffff7ffffff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffffa8 ∧ Absent [lp1, lp4, lp387] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls4, ls387]) (d := 7) (j := 60)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls387_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_4_420 : Block [lp1, lp4, lp420] 0xffe000000000000000000000000000000000000000000000000000000000000000000000000ffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fa8 ∧ Absent [lp1, lp4, lp420] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls4, ls420]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls4_ok (lowCons ls420_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_12 : Block [lp1, lp12] 0x6000 ∧ Absent [lp1, lp12] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8 :=
  proper_check (ls := [ls1, ls12]) (d := 2) (j := 3)
    (lowCons ls1_ok (lowCons ls12_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_12_60 : Block [lp1, lp12, lp60] 0x7007000000000007006000000000006000 ∧ Absent [lp1, lp12, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8 :=
  proper_check (ls := [ls1, ls12, ls60]) (d := 4) (j := 3)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_12_60_360 : Block [lp1, lp12, lp60, lp360] 0x7007000000000007007000000000007007000000000000000000000000000000000000000000000000000000007007000000000007007000000000007007000000000000000000000000000000000000000000000000000000007007000000000007007000000000007006000000000000000000000000000000000000000000000000000000007007000000000007006000000000006000 ∧ Absent [lp1, lp12, lp60, lp360] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8ffffffffffffffffffffffffffffffffffffffffffffffffffffffff8ff8fffffffffff8ff8fffffffffff8ff8 :=
  proper_check (ls := [ls1, ls12, ls60, ls360]) (d := 7) (j := 3)
    (lowCons ls1_ok (lowCons ls12_ok (lowCons ls60_ok (lowCons ls360_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
