module

public import A7.Prune
public import A7.LData000
public import A7.LData003
public import A7.LData004
public import A7.LData009
public import A7.LData010
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_1 : Block [lp1] 0x0 ∧ Absent [lp1] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8 :=
  proper_check (ls := [ls1]) (d := 1) (j := 3)
    (lowCons ls1_ok lowNil)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3 : Block [lp1, lp3] 0xff0 ∧ Absent [lp1, lp3] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000 :=
  proper_check (ls := [ls1, ls3]) (d := 3) (j := 12)
    (lowCons ls1_ok (lowCons ls3_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12 : Block [lp1, lp3, lp12] 0xfffffffffffeff0 ∧ Absent [lp1, lp3, lp12] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12]) (d := 6) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12_60 : Block [lp1, lp3, lp12, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeff0 ∧ Absent [lp1, lp3, lp12, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12, ls60]) (d := 10) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls60_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12_132 : Block [lp1, lp3, lp12, lp132] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffeff0 ∧ Absent [lp1, lp3, lp12, lp132] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12, ls132]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls132_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12_195 : Block [lp1, lp3, lp12, lp195] 0xfffffffffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffeff0 ∧ Absent [lp1, lp3, lp12, lp195] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12, ls195]) (d := 8) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls195_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12_256 : Block [lp1, lp3, lp12, lp256] 0xffffffffffeffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffeff0 ∧ Absent [lp1, lp3, lp12, lp256] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12, ls256]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls256_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_12_360 : Block [lp1, lp3, lp12, lp360] 0xffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffeff0 ∧ Absent [lp1, lp3, lp12, lp360] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls12, ls360]) (d := 7) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls12_ok (lowCons ls360_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_13 : Block [lp1, lp3, lp13] 0xfffffffffffdff0 ∧ Absent [lp1, lp3, lp13] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls13]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls13_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_13_60 : Block [lp1, lp3, lp13, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffdff0 ∧ Absent [lp1, lp3, lp13, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls13, ls60]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls13_ok (lowCons ls60_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_13_134 : Block [lp1, lp3, lp13, lp134] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffdff0 ∧ Absent [lp1, lp3, lp13, lp134] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls13, ls134]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls13_ok (lowCons ls134_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_13_317 : Block [lp1, lp3, lp13, lp317] 0xffffffffffdfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdff0 ∧ Absent [lp1, lp3, lp13, lp317] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls13, ls317]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls13_ok (lowCons ls317_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_27 : Block [lp1, lp3, lp27] 0xffffffff7fffff0 ∧ Absent [lp1, lp3, lp27] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls27]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_27_195 : Block [lp1, lp3, lp27, lp195] 0xfffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffff7fffff0 ∧ Absent [lp1, lp3, lp27, lp195] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls27, ls195]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls195_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_27_256 : Block [lp1, lp3, lp27, lp256] 0xffffffffffeffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffff0 ∧ Absent [lp1, lp3, lp27, lp256] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls27, ls256]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls256_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_27_360 : Block [lp1, lp3, lp27, lp360] 0xffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff7fffff0 ∧ Absent [lp1, lp3, lp27, lp360] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls27, ls360]) (d := 6) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls27_ok (lowCons ls360_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_40 : Block [lp1, lp3, lp40] 0xfeffefffffffff0 ∧ Absent [lp1, lp3, lp40] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls40]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_40_60 : Block [lp1, lp3, lp40, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefeffefffffffff0 ∧ Absent [lp1, lp3, lp40, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls40, ls60]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls60_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_40_256 : Block [lp1, lp3, lp40, lp256] 0xffffffffffeffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffeffefffffffff0 ∧ Absent [lp1, lp3, lp40, lp256] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls40, ls256]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls256_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_40_360 : Block [lp1, lp3, lp40, lp360] 0xffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000feffefffffffff0 ∧ Absent [lp1, lp3, lp40, lp360] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls40, ls360]) (d := 6) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls40_ok (lowCons ls360_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_41 : Block [lp1, lp3, lp41] 0xffffdfffffffff0 ∧ Absent [lp1, lp3, lp41] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls3, ls41]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls41_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_41_317 : Block [lp1, lp3, lp41, lp317] 0xffffffffffdffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffff0 ∧ Absent [lp1, lp3, lp41, lp317] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls3, ls41, ls317]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls41_ok (lowCons ls317_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_60 : Block [lp1, lp3, lp60] 0xffe000000000000ff0 ∧ Absent [lp1, lp3, lp60] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000 :=
  proper_check (ls := [ls1, ls3, ls60]) (d := 4) (j := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_3_60_360 : Block [lp1, lp3, lp60, lp360] 0xfff000000000000fff000000000000000000000000000000000000000000000000000000000000000000000000fff000000000000ffe000000000000000000000000000000000000000000000000000000000000000000000000ffe000000000000ff0 ∧ Absent [lp1, lp3, lp60, lp360] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ffffffffffff000 :=
  proper_check (ls := [ls1, ls3, ls60, ls360]) (d := 6) (j := 12)
    (lowCons ls1_ok (lowCons ls3_ok (lowCons ls60_ok (lowCons ls360_ok lowNil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
