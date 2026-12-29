module

public import A7.Checks
public import A7.Transfer

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


theorem filter_empty : Block [] 0x0 :=
  prop_empty.1.cut (by decide +kernel)

end A7
