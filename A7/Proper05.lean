module

public import A7.Prune
public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData003
public import A7.LData012
public import A7.LData015
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_1_15_68 : Block [lp1, lp15, lp68] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffffffffffeff7ff8 ∧ Absent [lp1, lp15, lp68] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls15, ls68]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls68_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_15_100 : Block [lp1, lp15, lp100] 0xffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffeffffffffffffffffffeff7ff8 ∧ Absent [lp1, lp15, lp100] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls15, ls100]) (d := 5) (j := 360)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls100_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_15_198 : Block [lp1, lp15, lp198] 0xffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffffeff7ff8 ∧ Absent [lp1, lp15, lp198] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls15, ls198]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls198_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_15_225 : Block [lp1, lp15, lp225] 0xffffffffffffffffffffffffffffffdffdfffffffffffffffffffffffffffffffffffffffffffffffffeff7ff8 ∧ Absent [lp1, lp15, lp225] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls15, ls225]) (d := 5) (j := 360)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls225_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_15_367 : Block [lp1, lp15, lp367] 0xfffffffffffff7f000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffeff7ff8 ∧ Absent [lp1, lp15, lp367] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls15, ls367]) (d := 5) (j := 60)
    (lowCons ls1_ok (lowCons ls15_ok (lowCons ls367_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16 : Block [lp1, lp16] 0xffefffffffefff8 ∧ Absent [lp1, lp16] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls16]) (d := 6) (j := 60)
    (lowCons ls1_ok (lowCons ls16_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_70 : Block [lp1, lp16, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefffffffefff8 ∧ Absent [lp1, lp16, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls70]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls70_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_74 : Block [lp1, lp16, lp74] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffefffffffefff8 ∧ Absent [lp1, lp16, lp74] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls74]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls74_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_99 : Block [lp1, lp16, lp99] 0xfffffffffffffffffffffffffffffffffffffffffffdfffffffffffffffffffff7fffffffffffefffffffefff8 ∧ Absent [lp1, lp16, lp99] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls99]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls99_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_198 : Block [lp1, lp16, lp198] 0xffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffefffffffefff8 ∧ Absent [lp1, lp16, lp198] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls198]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls198_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_202 : Block [lp1, lp16, lp202] 0xfffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffefff8 ∧ Absent [lp1, lp16, lp202] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls202]) (d := 5) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls202_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_234 : Block [lp1, lp16, lp234] 0xfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffefff8 ∧ Absent [lp1, lp16, lp234] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls234]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls234_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_268 : Block [lp1, lp16, lp268] 0xffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffefff8 ∧ Absent [lp1, lp16, lp268] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls16, ls268]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls268_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_16_365 : Block [lp1, lp16, lp365] 0xfffffffffffff9f000000000000000000000000000000000000000000000000000000000000000000000000000ffefffffffefff8 ∧ Absent [lp1, lp16, lp365] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls16, ls365]) (d := 4) (j := 60)
    (lowCons ls1_ok (lowCons ls16_ok (lowCons ls365_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30 : Block [lp1, lp30] 0xfffffffbffffff8 ∧ Absent [lp1, lp30] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls1, ls30]) (d := 10) (j := 60)
    (lowCons ls1_ok (lowCons ls30_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_63 : Block [lp1, lp30, lp63] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7fffffffbffffff8 ∧ Absent [lp1, lp30, lp63] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls63]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls63_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_64 : Block [lp1, lp30, lp64] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdeffffffffbffffff8 ∧ Absent [lp1, lp30, lp64] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls64]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls64_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_67 : Block [lp1, lp30, lp67] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7ffffffffbffffff8 ∧ Absent [lp1, lp30, lp67] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls67]) (d := 8) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls67_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_70 : Block [lp1, lp30, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffbffffff8 ∧ Absent [lp1, lp30, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls70]) (d := 8) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls70_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_72 : Block [lp1, lp30, lp72] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffeffffffffffbffffff8 ∧ Absent [lp1, lp30, lp72] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls72]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls72_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_73 : Block [lp1, lp30, lp73] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdffffffffffbffffff8 ∧ Absent [lp1, lp30, lp73] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls73]) (d := 9) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls73_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_74 : Block [lp1, lp30, lp74] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbffffffffffbffffff8 ∧ Absent [lp1, lp30, lp74] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls74]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls74_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_198 : Block [lp1, lp30, lp198] 0xffffffffffffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffbffffff8 ∧ Absent [lp1, lp30, lp198] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls198]) (d := 7) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls198_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_1_30_200 : Block [lp1, lp30, lp200] 0xffffffffffffffffffffffffdffffffffffffffeffffffffffffffffffffffffffffffffffffffffffbffffff8 ∧ Absent [lp1, lp30, lp200] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls1, ls30, ls200]) (d := 6) (j := 360)
    (lowCons ls1_ok (lowCons ls30_ok (lowCons ls200_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
