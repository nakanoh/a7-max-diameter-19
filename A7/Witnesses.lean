module

public import A7.Search

@[expose] public section

namespace A7

set_option maxRecDepth 16000
set_option maxHeartbeats 0


def step0124365 : Step := ⟨p0124365, p0124365, n0124365, n0124365⟩
theorem ok0124365 : step0124365.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p0124365 = word3 [(5, 3, 4), (6, 4, 5)] := by
      funext i; exact (show ∀ j, p0124365 j = word3 [(5, 3, 4), (6, 4, 5)] j by decide +kernel) i
    change Even p0124365
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p0124365 p0124365 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p0124365 p0124365 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step0132546 : Step := ⟨p0132546, p0132546, n0132546, n0132546⟩
theorem ok0132546 : step0132546.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p0132546 = word3 [(4, 2, 3), (5, 3, 4)] := by
      funext i; exact (show ∀ j, p0132546 j = word3 [(4, 2, 3), (5, 3, 4)] j by decide +kernel) i
    change Even p0132546
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p0132546 p0132546 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p0132546 p0132546 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step0213546 : Step := ⟨p0213546, p0213546, n0213546, n0213546⟩
theorem ok0213546 : step0213546.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p0213546 = word3 [(4, 1, 2), (5, 2, 4)] := by
      funext i; exact (show ∀ j, p0213546 j = word3 [(4, 1, 2), (5, 2, 4)] j by decide +kernel) i
    change Even p0213546
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p0213546 p0213546 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p0213546 p0213546 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step0215643 : Step := ⟨p0215643, p0216534, n0215643, n0216534⟩
theorem ok0215643 : step0215643.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p0215643 = word3 [(3, 1, 2), (5, 2, 3), (6, 5, 4)] := by
      funext i; exact (show ∀ j, p0215643 j = word3 [(3, 1, 2), (5, 2, 3), (6, 5, 4)] j by decide +kernel) i
    change Even p0215643
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p0215643 p0216534 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p0216534 p0215643 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step0351426 : Step := ⟨p0351426, p0351426, n0351426, n0351426⟩
theorem ok0351426 : step0351426.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p0351426 = word3 [(3, 1, 2), (5, 1, 2)] := by
      funext i; exact (show ∀ j, p0351426 j = word3 [(3, 1, 2), (5, 1, 2)] j by decide +kernel) i
    change Even p0351426
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p0351426 p0351426 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p0351426 p0351426 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1032456 : Step := ⟨p1032456, p1032456, n1032456, n1032456⟩
theorem ok1032456 : step1032456.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1032456 = word3 [(2, 0, 1), (3, 1, 2)] := by
      funext i; exact (show ∀ j, p1032456 j = word3 [(2, 0, 1), (3, 1, 2)] j by decide +kernel) i
    change Even p1032456
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1032456 p1032456 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p1032456 p1032456 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1043256 : Step := ⟨p1043256, p1043256, n1043256, n1043256⟩
theorem ok1043256 : step1043256.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1043256 = word3 [(2, 0, 1), (4, 1, 2)] := by
      funext i; exact (show ∀ j, p1043256 j = word3 [(2, 0, 1), (4, 1, 2)] j by decide +kernel) i
    change Even p1043256
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1043256 p1043256 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p1043256 p1043256 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1230546 : Step := ⟨p1230546, p3012546, n1230546, n3012546⟩
theorem ok1230546 : step1230546.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1230546 = word3 [(2, 0, 1), (4, 2, 3), (5, 3, 4)] := by
      funext i; exact (show ∀ j, p1230546 j = word3 [(2, 0, 1), (4, 2, 3), (5, 3, 4)] j by decide +kernel) i
    change Even p1230546
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1230546 p3012546 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p3012546 p1230546 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1235064 : Step := ⟨p1235064, p4012635, n1235064, n4012635⟩
theorem ok1235064 : step1235064.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1235064 = word3 [(2, 0, 1), (4, 2, 3), (6, 3, 5)] := by
      funext i; exact (show ∀ j, p1235064 j = word3 [(2, 0, 1), (4, 2, 3), (6, 3, 5)] j by decide +kernel) i
    change Even p1235064
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1235064 p4012635 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p4012635 p1235064 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1235406 : Step := ⟨p1235406, p5012436, n1235406, n5012436⟩
theorem ok1235406 : step1235406.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1235406 = word3 [(2, 0, 1), (5, 2, 3)] := by
      funext i; exact (show ∀ j, p1235406 j = word3 [(2, 0, 1), (5, 2, 3)] j by decide +kernel) i
    change Even p1235406
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1235406 p5012436 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p5012436 p1235406 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1345620 : Step := ⟨p1345620, p6051234, n1345620, n6051234⟩
theorem ok1345620 : step1345620.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1345620 = word3 [(2, 0, 1), (5, 1, 3), (6, 2, 4)] := by
      funext i; exact (show ∀ j, p1345620 j = word3 [(2, 0, 1), (5, 1, 3), (6, 2, 4)] j by decide +kernel) i
    change Even p1345620
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1345620 p6051234 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p6051234 p1345620 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step1352406 : Step := ⟨p1352406, p5031426, n1352406, n5031426⟩
theorem ok1352406 : step1352406.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p1352406 = word3 [(3, 0, 1), (5, 3, 2)] := by
      funext i; exact (show ∀ j, p1352406 j = word3 [(3, 0, 1), (5, 3, 2)] j by decide +kernel) i
    change Even p1352406
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p1352406 p5031426 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p5031426 p1352406 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step3420156 : Step := ⟨p3420156, p3420156, n3420156, n3420156⟩
theorem ok3420156 : step3420156.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p3420156 = word3 [(3, 0, 1), (4, 0, 1)] := by
      funext i; exact (show ∀ j, p3420156 j = word3 [(3, 0, 1), (4, 0, 1)] j by decide +kernel) i
    change Even p3420156
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p3420156 p3420156 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p3420156 p3420156 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step3450216 : Step := ⟨p3450216, p3540126, n3450216, n3540126⟩
theorem ok3450216 : step3450216.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p3450216 = word3 [(3, 0, 1), (4, 0, 1), (5, 4, 2)] := by
      funext i; exact (show ∀ j, p3450216 j = word3 [(3, 0, 1), (4, 0, 1), (5, 4, 2)] j by decide +kernel) i
    change Even p3450216
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p3450216 p3540126 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p3540126 p3450216 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def step3520416 : Step := ⟨p3520416, p3520416, n3520416, n3520416⟩
theorem ok3520416 : step3520416.OK := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have eq : p3520416 = word3 [(3, 0, 1), (5, 0, 1)] := by
      funext i; exact (show ∀ j, p3520416 j = word3 [(3, 0, 1), (5, 0, 1)] j by decide +kernel) i
    change Even p3520416
    rw [eq]
    apply even_word3; decide +kernel
  · funext i; exact (show ∀ j, mul p3520416 p3520416 j = e j by decide +kernel) i
  · funext i; exact (show ∀ j, mul p3520416 p3520416 j = e j by decide +kernel) i
  · decide +kernel
  · decide +kernel

def case0 : List Step := [step0124365, step1230546]
theorem witness0 : Exact (pick [p0124365, p1230546]) 19 := by
  change Exact (chosen case0) 19
  refine certify (l := case0) (i := 283) ?_ ?_ ?_ ?_
  · simp only [case0, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1230546
  · decide +kernel
  · decide
  · decide +kernel

def case1 : List Step := [step0124365, step3450216]
theorem witness1 : Exact (pick [p0124365, p3450216]) 19 := by
  change Exact (chosen case1) 19
  refine certify (l := case1) (i := 4) ?_ ?_ ?_ ?_
  · simp only [case1, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok3450216
  · decide +kernel
  · decide
  · decide +kernel

def case2 : List Step := [step0124365, step0213546, step3450216]
theorem witness2 : Exact (pick [p0124365, p0213546, p3450216]) 18 := by
  change Exact (chosen case2) 18
  refine certify (l := case2) (i := 4) ?_ ?_ ?_ ?_
  · simp only [case2, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact ok0124365
    · exact ok0213546
    · exact ok3450216
  · decide +kernel
  · decide
  · decide +kernel

def case3 : List Step := [step0124365, step0351426, step1043256]
theorem witness3 : Exact (pick [p0124365, p0351426, p1043256]) 18 := by
  change Exact (chosen case3) 18
  refine certify (l := case3) (i := 28) ?_ ?_ ?_ ?_
  · simp only [case3, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact ok0124365
    · exact ok0351426
    · exact ok1043256
  · decide +kernel
  · decide
  · decide +kernel

def case4 : List Step := [step0124365, step1345620]
theorem witness4 : Exact (pick [p0124365, p1345620]) 18 := by
  change Exact (chosen case4) 18
  refine certify (l := case4) (i := 356) ?_ ?_ ?_ ?_
  · simp only [case4, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1345620
  · decide +kernel
  · decide
  · decide +kernel

def case5 : List Step := [step0124365, step0132546, step3420156]
theorem witness5 : Exact (pick [p0124365, p0132546, p3420156]) 17 := by
  change Exact (chosen case5) 17
  refine certify (l := case5) (i := 1355) ?_ ?_ ?_ ?_
  · simp only [case5, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact ok0124365
    · exact ok0132546
    · exact ok3420156
  · decide +kernel
  · decide
  · decide +kernel

def case6 : List Step := [step0124365, step0132546, step3520416]
theorem witness6 : Exact (pick [p0124365, p0132546, p3520416]) 17 := by
  change Exact (chosen case6) 17
  refine certify (l := case6) (i := 296) ?_ ?_ ?_ ?_
  · simp only [case6, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact ok0124365
    · exact ok0132546
    · exact ok3520416
  · decide +kernel
  · decide
  · decide +kernel

def case7 : List Step := [step0124365, step0215643, step1032456]
theorem witness7 : Exact (pick [p0124365, p0215643, p1032456]) 17 := by
  change Exact (chosen case7) 17
  refine certify (l := case7) (i := 222) ?_ ?_ ?_ ?_
  · simp only [case7, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl | rfl)
    · exact ok0124365
    · exact ok0215643
    · exact ok1032456
  · decide +kernel
  · decide
  · decide +kernel

def case8 : List Step := [step0124365, step1235064]
theorem witness8 : Exact (pick [p0124365, p1235064]) 17 := by
  change Exact (chosen case8) 17
  refine certify (l := case8) (i := 529) ?_ ?_ ?_ ?_
  · simp only [case8, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1235064
  · decide +kernel
  · decide
  · decide +kernel

def case9 : List Step := [step0124365, step1235406]
theorem witness9 : Exact (pick [p0124365, p1235406]) 17 := by
  change Exact (chosen case9) 17
  refine certify (l := case9) (i := 268) ?_ ?_ ?_ ?_
  · simp only [case9, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1235406
  · decide +kernel
  · decide
  · decide +kernel

def case10 : List Step := [step0124365, step1352406]
theorem witness10 : Exact (pick [p0124365, p1352406]) 17 := by
  change Exact (chosen case10) 17
  refine certify (l := case10) (i := 8) ?_ ?_ ?_ ?_
  · simp only [case10, List.mem_cons, List.not_mem_nil, or_false]
    rintro s (rfl | rfl)
    · exact ok0124365
    · exact ok1352406
  · decide +kernel
  · decide
  · decide +kernel

end A7
