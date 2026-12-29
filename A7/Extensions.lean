module

public import A7.ExtCase0
public import A7.ExtCase1
public import A7.ExtCase2
public import A7.ExtCase3
public import A7.ExtCase4
public import A7.ExtCase5
public import A7.ExtCase6
public import A7.ExtCase7
public import A7.ExtCase8
public import A7.ExtCase9
public import A7.ExtCase10

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


set_option exponentiation.threshold 3000

theorem extension_all : ExtensionCheck reps := by
  simp only [ExtensionCheck, reps, List.mem_cons, List.not_mem_nil, or_false]
  rintro l (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact extResult0
  · exact extResult1
  · exact extResult2
  · exact extResult3
  · exact extResult4
  · exact extResult5
  · exact extResult6
  · exact extResult7
  · exact extResult8
  · exact extResult9
  · exact extResult10

end A7
