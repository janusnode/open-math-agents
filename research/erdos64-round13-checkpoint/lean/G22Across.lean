import G22CrossCheck0
import G22CrossCheck1
import G22CrossCheck2

namespace TwentyTwo.Labels.Cross
theorem all : Across := by
  intro w h
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact check0
  · exact check1
  · exact check2

end TwentyTwo.Labels.Cross
