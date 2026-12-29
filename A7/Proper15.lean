module

public import A7.Prune
public import A7.LData000
public import A7.LData001
public import A7.LData002
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_3_16_61 : Block [lp3, lp16, lp61] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffefffffffefff6 ∧ Absent [lp3, lp16, lp61] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls61]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls61_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_70 : Block [lp3, lp16, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffefffffffefff6 ∧ Absent [lp3, lp16, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls70]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls70_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_74 : Block [lp3, lp16, lp74] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdfffffffffffbfffffefffffffefff6 ∧ Absent [lp3, lp16, lp74] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls74]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls74_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_93 : Block [lp3, lp16, lp93] 0xfffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffdffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp93] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls93]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls93_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_140 : Block [lp3, lp16, lp140] 0xfffffffffffbffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp140] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls140]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls140_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_144 : Block [lp3, lp16, lp144] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp144] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls144]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls144_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_155 : Block [lp3, lp16, lp155] 0xffeffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp155] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls155]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls155_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_174 : Block [lp3, lp16, lp174] 0xfffffffffffffffffffffffffffffffffffdffffffffffbffffffffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp174] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls174]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls174_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_178 : Block [lp3, lp16, lp178] 0xffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp178] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls178]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls178_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_202 : Block [lp3, lp16, lp202] 0xfffffffffffffffffffffffffbfffffffffffffbfffffffffffffffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp202] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls202]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls202_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_233 : Block [lp3, lp16, lp233] 0xfffffffffffffffffffffdfffffffffdfffffffffffffffffffffffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp233] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls233]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls233_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_234 : Block [lp3, lp16, lp234] 0xfffffffffffffffffffffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffefffffffefff6 ∧ Absent [lp3, lp16, lp234] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls16, ls234]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls234_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_365 : Block [lp3, lp16, lp365] 0xfffffffffffff9f000000000000000000000000000000000000000000000000000000000000000000000000000ffefffffffefff6 ∧ Absent [lp3, lp16, lp365] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls16, ls365]) (d := 5) (j := 60)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls365_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16_382 : Block [lp3, lp16, lp382] 0xfffffdfffbfffff000000000000000000000000000000000000000000000000000000000000000000000000000ffefffffffefff6 ∧ Absent [lp3, lp16, lp382] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls16, ls382]) (d := 5) (j := 60)
    (lowCons ls3_ok (lowCons ls16_ok (lowCons ls382_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_18 : Block [lp3, lp18] 0x900420200002000 ∧ Absent [lp3, lp18] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls18]) (d := 3) (j := 1)
    (lowCons ls3_ok (lowCons ls18_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20 : Block [lp3, lp20] 0xffbffffffeffff6 ∧ Absent [lp3, lp20] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls20]) (d := 6) (j := 60)
    (lowCons ls3_ok (lowCons ls20_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_61 : Block [lp3, lp20, lp61] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdffbffffffeffff6 ∧ Absent [lp3, lp20, lp61] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls61]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls61_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_70 : Block [lp3, lp20, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbffffbffffffeffff6 ∧ Absent [lp3, lp20, lp70] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls70]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls70_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_73 : Block [lp3, lp20, lp73] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffbfffffffffffdfffffbffffffeffff6 ∧ Absent [lp3, lp20, lp73] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls73]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls73_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_90 : Block [lp3, lp20, lp90] 0xffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffbfffffffffbffffffeffff6 ∧ Absent [lp3, lp20, lp90] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls90]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls90_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_157 : Block [lp3, lp20, lp157] 0xffffffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffbffffffeffff6 ∧ Absent [lp3, lp20, lp157] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls157]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls157_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_166 : Block [lp3, lp20, lp166] 0xfffffbffffffffffffffffffffffffffffffffffffffffffbffffffffffffffffffffffffffffbffffffeffff6 ∧ Absent [lp3, lp20, lp166] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls166]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls166_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_174 : Block [lp3, lp20, lp174] 0xfffffffffffffffffffffffffffffffffffdffffffffffbffffffffffffffffffffffffffffffbffffffeffff6 ∧ Absent [lp3, lp20, lp174] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls174]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls174_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_20_178 : Block [lp3, lp20, lp178] 0xffffffffffffffffffffbffffffffffffffffffffffffbfffffffffffffffffffffffffffffffbffffffeffff6 ∧ Absent [lp3, lp20, lp178] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls20, ls178]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls20_ok (lowCons ls178_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
