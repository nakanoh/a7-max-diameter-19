module

public import A7.Deny3
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem ban_373_390 : Ban [lp373, lp390] :=
  close prop_373_390.2 filter_373_390 (by decide +kernel)

theorem ban_373_841 : Ban [lp373, lp841] :=
  close prop_373_841.2 filter_373_841 (by decide +kernel)

theorem ban_436_456 : Ban [lp436, lp456] :=
  close prop_436_456.2 filter_436_456 (by decide +kernel)

theorem ban_436_488 : Ban [lp436, lp488] :=
  close prop_436_488.2 filter_436_488 (by decide +kernel)

theorem ban_436_578 : Ban [lp436, lp578] :=
  close prop_436_578.2 filter_436_578 (by decide +kernel)

end A7
