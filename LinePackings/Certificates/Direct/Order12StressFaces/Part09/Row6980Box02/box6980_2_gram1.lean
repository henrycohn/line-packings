module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part09.Row6980Box02.Bounds

/-! # Gram checks for row 6980 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box6980_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram0_left.bind (run row6980Orientation.signs 8 0x538153715361518671856185817565215186718581756521518665215186817551836571537153612130321051835371536121303210518353715361326121303210518353713261518353715170))).map Grid.toRows)
private def box6980_2_gram1_run0 : Option (Grid 12) := box6980_2_gram1_run0Rows.map Grid.ofRows
private theorem box6980_2_gram1_run0_eq : (box6980_2_gram0_left.bind (run row6980Orientation.signs 8 0x538153715361518671856185817565215186718581756521518665215186817551836571537153612130321051835371536121303210518353715361326121303210518353713261518353715170)) = box6980_2_gram1_run0 := by decide +kernel

private def box6980_2_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram1_run0.bind (run row6980Orientation.signs 8 0x5381537153615186718561858175652151867185817565215186652151868175518365715371536121303210518353715361213032105183537153613261))).map Grid.toRows)
private def box6980_2_gram1_run8 : Option (Grid 12) := box6980_2_gram1_run8Rows.map Grid.ofRows
private theorem box6980_2_gram1_run8_eq : (box6980_2_gram1_run0.bind (run row6980Orientation.signs 8 0x5381537153615186718561858175652151867185817565215186652151868175518365715371536121303210518353715361213032105183537153613261)) = box6980_2_gram1_run8 := by decide +kernel

private def box6980_2_gram1_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram1_run8.bind (run row6980Orientation.signs 8 0x53815371536151867185618581756521518671858175652151866521518681755183657153715361213032105183))).map Grid.toRows)
private def box6980_2_gram1_run16 : Option (Grid 12) := box6980_2_gram1_run16Rows.map Grid.ofRows
private theorem box6980_2_gram1_run16_eq : (box6980_2_gram1_run8.bind (run row6980Orientation.signs 8 0x53815371536151867185618581756521518671858175652151866521518681755183657153715361213032105183)) = box6980_2_gram1_run16 := by decide +kernel

private def box6980_2_gram1_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram1_run16.bind (run row6980Orientation.signs 8 0x538153715361518671856185817565215186718581756521518665215186))).map Grid.toRows)
private def box6980_2_gram1_run24 : Option (Grid 12) := box6980_2_gram1_run24Rows.map Grid.ofRows
private theorem box6980_2_gram1_run24_eq : (box6980_2_gram1_run16.bind (run row6980Orientation.signs 8 0x538153715361518671856185817565215186718581756521518665215186)) = box6980_2_gram1_run24 := by decide +kernel

private def box6980_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box6980_2_gram1_run24.bind (run row6980Orientation.signs 7 0x5381537153615186718561858175))).map Grid.toRows)
private def box6980_2_gram1_run32 : Option (Grid 12) := box6980_2_gram1_run32Rows.map Grid.ofRows
private theorem box6980_2_gram1_run32_eq : (box6980_2_gram1_run24.bind (run row6980Orientation.signs 7 0x5381537153615186718561858175)) = box6980_2_gram1_run32 := by decide +kernel

private theorem box6980_2_gram1_run : box6980_2_gram0_left.bind (run row6980Orientation.signs 39 0x538153715361518671856185817565215186718581756521518665215186817551836571537153612130321051835371536121303210518353715361326121303210518353713261518353715170) = box6980_2_gram1_run32 :=
  run_from_eq row6980Orientation.signs 8 31 0x538153715361518671856185817565215186718581756521518665215186817551836571537153612130321051835371536121303210518353715361326121303210518353713261518353715170 box6980_2_gram1_run0_eq (run_from_eq row6980Orientation.signs 8 23 0x5381537153615186718561858175652151867185817565215186652151868175518365715371536121303210518353715361213032105183537153613261 box6980_2_gram1_run8_eq (run_from_eq row6980Orientation.signs 8 15 0x53815371536151867185618581756521518671858175652151866521518681755183657153715361213032105183 box6980_2_gram1_run16_eq (run_from_eq row6980Orientation.signs 8 7 0x538153715361518671856185817565215186718581756521518665215186 box6980_2_gram1_run24_eq (box6980_2_gram1_run32_eq))))

def box6980_2_gram1 : Tree 12 := .close 39 0x538153715361518671856185817565215186718581756521518665215186817551836571537153612130321051835371536121303210518353715361326121303210518353713261518353715170
theorem box6980_2_gram1_checked : box6980_2_gram1.checkToFrom row6980Orientation.signs (fun _ => false) box6980_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box6980_2_gram1_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
