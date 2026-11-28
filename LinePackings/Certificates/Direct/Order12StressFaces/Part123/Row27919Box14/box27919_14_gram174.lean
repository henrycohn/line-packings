module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box14.Bounds

/-! # Gram checks for row 27919 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram0_right.bind (run row27919Orientation.signs 32 0x938773959783987395739753739853977395978398739753539773959875978373523210987597837352854121303210547343502130321050212130321098b35043b35221304375327554739753))).map Grid.toRows)
private def box27919_14_gram174_run0 : Option (Grid 12) := box27919_14_gram174_run0Rows.map Grid.ofRows
private theorem box27919_14_gram174_run0_eq : (box27919_14_gram0_right.bind (run row27919Orientation.signs 32 0x938773959783987395739753739853977395978398739753539773959875978373523210987597837352854121303210547343502130321050212130321098b35043b35221304375327554739753)) = box27919_14_gram174_run0 := by decide +kernel

private def box27919_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_14_gram174_run0.bind (run row27919Orientation.signs 7 0x9387739597839873957397537398))).map Grid.toRows)
private def box27919_14_gram174_run32 : Option (Grid 12) := box27919_14_gram174_run32Rows.map Grid.ofRows
private theorem box27919_14_gram174_run32_eq : (box27919_14_gram174_run0.bind (run row27919Orientation.signs 7 0x9387739597839873957397537398)) = box27919_14_gram174_run32 := by decide +kernel

private theorem box27919_14_gram174_run : box27919_14_gram0_right.bind (run row27919Orientation.signs 39 0x938773959783987395739753739853977395978398739753539773959875978373523210987597837352854121303210547343502130321050212130321098b35043b35221304375327554739753) = box27919_14_gram174_run32 :=
  run_from_eq row27919Orientation.signs 32 7 0x938773959783987395739753739853977395978398739753539773959875978373523210987597837352854121303210547343502130321050212130321098b35043b35221304375327554739753 box27919_14_gram174_run0_eq (box27919_14_gram174_run32_eq)

def box27919_14_gram174 : Tree 12 := .close 39 0x938773959783987395739753739853977395978398739753539773959875978373523210987597837352854121303210547343502130321050212130321098b35043b35221304375327554739753
theorem box27919_14_gram174_checked : box27919_14_gram174.checkToFrom row27919Orientation.signs (fun _ => false) box27919_14_gram0_right = true :=
  Tree.checkToFrom_close_eq box27919_14_gram174_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
