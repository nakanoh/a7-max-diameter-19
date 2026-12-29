module

public import A7.Prune
public import A7.LData000
public import A7.LData001
public import A7.LData003
public import A7.LData005
public import A7.LData008
public import A7.LData012
public import A7.LData014
public import A7.LData015
public import A7.LData017
public import A7.LData025
public import A7.MoreData

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem prop_3_13_116 : Block [lp3, lp13, lp116] 0xffffffffffffbfffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp116] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls116]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls116_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_117 : Block [lp3, lp13, lp117] 0xffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffdfffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp117] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls117]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls117_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_134 : Block [lp3, lp13, lp134] 0x9042090420900009090042900420042090900042204090042900200042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp134] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls134]) (d := 6) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls134_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_143 : Block [lp3, lp13, lp143] 0xffffffffffffffffffffffffffbfffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp143] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls143]) (d := 6) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls143_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_152 : Block [lp3, lp13, lp152] 0x9042090420900008090042900420042090900042204090042800204042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp152] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls152]) (d := 5) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls152_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_157 : Block [lp3, lp13, lp157] 0x9042090420900009090042900420042090900042204090040900204042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp157] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls157]) (d := 5) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls157_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_162 : Block [lp3, lp13, lp162] 0x9042090420900009090042900420040090900042204090002900204042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp162] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls162]) (d := 5) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls162_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_165 : Block [lp3, lp13, lp165] 0xfffffffffffffffffffffffffffffffffffbffffffffffffdfffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp165] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls165]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls165_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_169 : Block [lp3, lp13, lp169] 0xfffffffffffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp169] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls169]) (d := 11) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls169_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_174 : Block [lp3, lp13, lp174] 0xfffffffffffffffffffffffffffffffffffdffffffffffbfffffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp174] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls174]) (d := 9) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls174_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_178 : Block [lp3, lp13, lp178] 0xffffffffffffffffffffbffffffffffffffffffffffffbffffffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp178] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls178]) (d := 8) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls178_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_198 : Block [lp3, lp13, lp198] 0x9042090420900009090042900420042090900002204090042900204042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp198] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls198]) (d := 5) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls198_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_201 : Block [lp3, lp13, lp201] 0xfffffffffffffffffffffffffffffffffffffffdffffffffffffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp201] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls201]) (d := 11) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls201_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_225 : Block [lp3, lp13, lp225] 0xffffffffffffffffffffffffffffffdffdffffffffffffffffffffffffffffffffffffffffffffffffffffdff6 ∧ Absent [lp3, lp13, lp225] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 :=
  proper_check (ls := [ls3, ls13, ls225]) (d := 7) (j := 360)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls225_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_234 : Block [lp3, lp13, lp234] 0x9042090420900009090042900420002090900042204090042900204042420900042204009900420204040000 ∧ Absent [lp3, lp13, lp234] 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff6fbdf6fbdf6ffff6f6ffbd6ffbdffbdf6f6fffbddfbf6ffbd6ffdfbfbdbdf6fffbddfbff66ffbdfdfbfbdff6 :=
  proper_check (ls := [ls3, ls13, ls234]) (d := 6) (j := 1)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls234_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_360 : Block [lp3, lp13, lp360] 0xffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp360] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls360]) (d := 8) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls360_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_361 : Block [lp3, lp13, lp361] 0xffffffffffffffd000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp361] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls361]) (d := 10) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls361_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_362 : Block [lp3, lp13, lp362] 0xffffffffffffffb000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp362] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls362]) (d := 7) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls362_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_364 : Block [lp3, lp13, lp364] 0xffffffffffffdef000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp364] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls364]) (d := 6) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls364_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_367 : Block [lp3, lp13, lp367] 0xfffffffffffff7f000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp367] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls367]) (d := 7) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls367_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_370 : Block [lp3, lp13, lp370] 0xffffffffffffbff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp370] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls370]) (d := 8) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls370_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_379 : Block [lp3, lp13, lp379] 0xffdfffffff7ffff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp379] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls379]) (d := 6) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls379_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_13_412 : Block [lp3, lp13, lp412] 0xfefffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000fffffffffffdff6 ∧ Absent [lp3, lp13, lp412] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls13, ls412]) (d := 7) (j := 60)
    (lowCons ls3_ok (lowCons ls13_ok (lowCons ls412_ok lowNil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem prop_3_16 : Block [lp3, lp16] 0xffefffffffefff6 ∧ Absent [lp3, lp16] 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000 :=
  proper_check (ls := [ls3, ls16]) (d := 9) (j := 60)
    (lowCons ls3_ok (lowCons ls16_ok lowNil))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end A7
