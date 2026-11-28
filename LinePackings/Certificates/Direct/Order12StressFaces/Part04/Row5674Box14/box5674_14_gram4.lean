module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box14.Bounds

/-! # Gram checks for row 5674 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram3_left.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932b4987498987493747498719498747490))).map Grid.toRows)
private def box5674_14_gram4_run0 : Option (Grid 12) := box5674_14_gram4_run0Rows.map Grid.ofRows
private theorem box5674_14_gram4_run0_eq : (box5674_14_gram3_left.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932b4987498987493747498719498747490)) = box5674_14_gram4_run0 := by decide +kernel

private def box5674_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram4_run0.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932))).map Grid.toRows)
private def box5674_14_gram4_run8 : Option (Grid 12) := box5674_14_gram4_run8Rows.map Grid.ofRows
private theorem box5674_14_gram4_run8_eq : (box5674_14_gram4_run0.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932)) = box5674_14_gram4_run8 := by decide +kernel

private def box5674_14_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram4_run8.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291))).map Grid.toRows)
private def box5674_14_gram4_run16 : Option (Grid 12) := box5674_14_gram4_run16Rows.map Grid.ofRows
private theorem box5674_14_gram4_run16_eq : (box5674_14_gram4_run8.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291)) = box5674_14_gram4_run16 := by decide +kernel

private def box5674_14_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram4_run16.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498))).map Grid.toRows)
private def box5674_14_gram4_run24 : Option (Grid 12) := box5674_14_gram4_run24Rows.map Grid.ofRows
private theorem box5674_14_gram4_run24_eq : (box5674_14_gram4_run16.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498)) = box5674_14_gram4_run24 := by decide +kernel

private def box5674_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram4_run24.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498))).map Grid.toRows)
private def box5674_14_gram4_run32 : Option (Grid 12) := box5674_14_gram4_run32Rows.map Grid.ofRows
private theorem box5674_14_gram4_run32_eq : (box5674_14_gram4_run24.bind (run row5674Orientation.signs 8 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498)) = box5674_14_gram4_run32 := by decide +kernel

private def box5674_14_gram4_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_14_gram4_run32.bind (run row5674Orientation.signs 7 0x312021b6b1846132326121303210))).map Grid.toRows)
private def box5674_14_gram4_run40 : Option (Grid 12) := box5674_14_gram4_run40Rows.map Grid.ofRows
private theorem box5674_14_gram4_run40_eq : (box5674_14_gram4_run32.bind (run row5674Orientation.signs 7 0x312021b6b1846132326121303210)) = box5674_14_gram4_run40 := by decide +kernel

private theorem box5674_14_gram4_run : box5674_14_gram3_left.bind (run row5674Orientation.signs 47 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932b4987498987493747498719498747490) = box5674_14_gram4_run40 :=
  run_from_eq row5674Orientation.signs 8 39 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932b4987498987493747498719498747490 box5674_14_gram4_run0_eq (run_from_eq row5674Orientation.signs 8 31 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932 box5674_14_gram4_run8_eq (run_from_eq row5674Orientation.signs 8 23 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291 box5674_14_gram4_run16_eq (run_from_eq row5674Orientation.signs 8 15 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498 box5674_14_gram4_run24_eq (run_from_eq row5674Orientation.signs 8 7 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498 box5674_14_gram4_run32_eq (box5674_14_gram4_run40_eq)))))

def box5674_14_gram4 : Tree 12 := .close 47 0x312021b6b1846132326121303210b49821b6b1849874b291b921b4987498b18491849874b162b932b291b4987498b984b184918498749374b162b932b291b4987498b984b184987493748174b932b4987498987493747498719498747490
theorem box5674_14_gram4_checked : box5674_14_gram4.checkToFrom row5674Orientation.signs (fun _ => false) box5674_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box5674_14_gram4_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
