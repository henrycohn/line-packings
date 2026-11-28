module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box01.Bounds

/-! # Gram checks for row 21995 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram1_left.bind (run row21995Orientation.signs 1 0xb751))).map Grid.toRows)
private def box21995_1_gram2_run0 : Option (Grid 12) := box21995_1_gram2_run0Rows.map Grid.ofRows
private theorem box21995_1_gram2_run0_eq : (box21995_1_gram1_left.bind (run row21995Orientation.signs 1 0xb751)) = box21995_1_gram2_run0 := by decide +kernel

private theorem box21995_1_gram2_run : box21995_1_gram1_left.bind (run row21995Orientation.signs 1 0xb751) = box21995_1_gram2_run0 :=
  box21995_1_gram2_run0_eq

private def box21995_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram2_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box21995_1_gram2_left : Option (Grid 12) := box21995_1_gram2_leftRows.map Grid.ofRows
private theorem box21995_1_gram2_left_eq : splitChild? row21995Orientation.signs box21995_1_gram2_run0 0 0 0 5 (161330786046403) false = box21995_1_gram2_left := by decide +kernel

private def box21995_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram2_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box21995_1_gram2_right : Option (Grid 12) := box21995_1_gram2_rightRows.map Grid.ofRows
private theorem box21995_1_gram2_right_eq : splitChild? row21995Orientation.signs box21995_1_gram2_run0 0 0 0 5 (161330786046403) true = box21995_1_gram2_right := by decide +kernel

private def box21995_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram2_left.bind (run row21995Orientation.signs 32 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053b052753271325021b4902150213053103210a1b8a8b7b2838253b052b781b251b321502121508130213053203210b2838253715380538051b321502121505310))).map Grid.toRows)
private def box21995_1_gram3_run0 : Option (Grid 12) := box21995_1_gram3_run0Rows.map Grid.ofRows
private theorem box21995_1_gram3_run0_eq : (box21995_1_gram2_left.bind (run row21995Orientation.signs 32 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053b052753271325021b4902150213053103210a1b8a8b7b2838253b052b781b251b321502121508130213053203210b2838253715380538051b321502121505310)) = box21995_1_gram3_run0 := by decide +kernel

private def box21995_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram3_run0.bind (run row21995Orientation.signs 21 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053))).map Grid.toRows)
private def box21995_1_gram3_run32 : Option (Grid 12) := box21995_1_gram3_run32Rows.map Grid.ofRows
private theorem box21995_1_gram3_run32_eq : (box21995_1_gram3_run0.bind (run row21995Orientation.signs 21 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053)) = box21995_1_gram3_run32 := by decide +kernel

private theorem box21995_1_gram3_run : box21995_1_gram2_left.bind (run row21995Orientation.signs 53 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053b052753271325021b4902150213053103210a1b8a8b7b2838253b052b781b251b321502121508130213053203210b2838253715380538051b321502121505310) = box21995_1_gram3_run32 :=
  run_from_eq row21995Orientation.signs 32 21 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053b052753271325021b4902150213053103210a1b8a8b7b2838253b052b781b251b321502121508130213053203210b2838253715380538051b321502121505310 box21995_1_gram3_run0_eq (box21995_1_gram3_run32_eq)

def box21995_1_gram3 : Tree 12 := .close 53 0xb1a4a1646193637276b1b781b690a690b4906150b6403210a1b8a0877385b1a491a48153715380537053b052753271325021b4902150213053103210a1b8a8b7b2838253b052b781b251b321502121508130213053203210b2838253715380538051b321502121505310
private theorem box21995_1_gram3_checked : box21995_1_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram3_run (by decide +kernel)

private def box21995_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram2_right.bind (run row21995Orientation.signs 21 0x321073857185715321537532321073857532213032107385215375327385753221303210738521535310))).map Grid.toRows)
private def box21995_1_gram4_run0 : Option (Grid 12) := box21995_1_gram4_run0Rows.map Grid.ofRows
private theorem box21995_1_gram4_run0_eq : (box21995_1_gram2_right.bind (run row21995Orientation.signs 21 0x321073857185715321537532321073857532213032107385215375327385753221303210738521535310)) = box21995_1_gram4_run0 := by decide +kernel

private theorem box21995_1_gram4_run : box21995_1_gram2_right.bind (run row21995Orientation.signs 21 0x321073857185715321537532321073857532213032107385215375327385753221303210738521535310) = box21995_1_gram4_run0 :=
  box21995_1_gram4_run0_eq

private def box21995_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram4_run0 0 0 1 11 (38411486819982) false).map Grid.toRows)
private def box21995_1_gram4_left : Option (Grid 12) := box21995_1_gram4_leftRows.map Grid.ofRows
private theorem box21995_1_gram4_left_eq : splitChild? row21995Orientation.signs box21995_1_gram4_run0 0 0 1 11 (38411486819982) false = box21995_1_gram4_left := by decide +kernel

private def box21995_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_1_gram4_run0 0 0 1 11 (38411486819982) true).map Grid.toRows)
private def box21995_1_gram4_right : Option (Grid 12) := box21995_1_gram4_rightRows.map Grid.ofRows
private theorem box21995_1_gram4_right_eq : splitChild? row21995Orientation.signs box21995_1_gram4_run0 0 0 1 11 (38411486819982) true = box21995_1_gram4_right := by decide +kernel

private def box21995_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram4_left.bind (run row21995Orientation.signs 12 0xa490946090a4a094a051a541a1b8a8b7a1b581b554b1b781))).map Grid.toRows)
private def box21995_1_gram5_run0 : Option (Grid 12) := box21995_1_gram5_run0Rows.map Grid.ofRows
private theorem box21995_1_gram5_run0_eq : (box21995_1_gram4_left.bind (run row21995Orientation.signs 12 0xa490946090a4a094a051a541a1b8a8b7a1b581b554b1b781)) = box21995_1_gram5_run0 := by decide +kernel

private theorem box21995_1_gram5_run : box21995_1_gram4_left.bind (run row21995Orientation.signs 12 0xa490946090a4a094a051a541a1b8a8b7a1b581b554b1b781) = box21995_1_gram5_run0 :=
  box21995_1_gram5_run0_eq

def box21995_1_gram5 : Tree 12 := .close 12 0xa490946090a4a094a051a541a1b8a8b7a1b581b554b1b781
private theorem box21995_1_gram5_checked : box21995_1_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box21995_1_gram5_run (by decide +kernel)

private def box21995_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram4_right.bind (run row21995Orientation.signs 32 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051a690b490a1b8a1b4b1a4b4a1b051a051b490a1b8a8b7a1b4b1a4a5b1b4a1b781b051a1b8a8b7a1b4b1a47153b781b690b490a1b8a8b7738571537532b781b051))).map Grid.toRows)
private def box21995_1_gram6_run0 : Option (Grid 12) := box21995_1_gram6_run0Rows.map Grid.ofRows
private theorem box21995_1_gram6_run0_eq : (box21995_1_gram4_right.bind (run row21995Orientation.signs 32 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051a690b490a1b8a1b4b1a4b4a1b051a051b490a1b8a8b7a1b4b1a4a5b1b4a1b781b051a1b8a8b7a1b4b1a47153b781b690b490a1b8a8b7738571537532b781b051)) = box21995_1_gram6_run0 := by decide +kernel

private def box21995_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_1_gram6_run0.bind (run row21995Orientation.signs 23 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051))).map Grid.toRows)
private def box21995_1_gram6_run32 : Option (Grid 12) := box21995_1_gram6_run32Rows.map Grid.ofRows
private theorem box21995_1_gram6_run32_eq : (box21995_1_gram6_run0.bind (run row21995Orientation.signs 23 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051)) = box21995_1_gram6_run32 := by decide +kernel

private theorem box21995_1_gram6_run : box21995_1_gram4_right.bind (run row21995Orientation.signs 55 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051a690b490a1b8a1b4b1a4b4a1b051a051b490a1b8a8b7a1b4b1a4a5b1b4a1b781b051a1b8a8b7a1b4b1a47153b781b690b490a1b8a8b7738571537532b781b051) = box21995_1_gram6_run32 :=
  run_from_eq row21995Orientation.signs 32 23 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051a690b490a1b8a1b4b1a4b4a1b051a051b490a1b8a8b7a1b4b1a4a5b1b4a1b781b051a1b8a8b7a1b4b1a47153b781b690b490a1b8a8b7738571537532b781b051 box21995_1_gram6_run0_eq (box21995_1_gram6_run32_eq)

def box21995_1_gram6 : Tree 12 := .close 55 0xb481b451b49084baa8545481845184b686b154b1b4a1b05161b0b690b49084ba86b9a1b8a1b4b1a461a4b4a1b051a690b490a1b8a1b4b1a4b4a1b051a051b490a1b8a8b7a1b4b1a4a5b1b4a1b781b051a1b8a8b7a1b4b1a47153b781b690b490a1b8a8b7738571537532b781b051
private theorem box21995_1_gram6_checked : box21995_1_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box21995_1_gram6_run (by decide +kernel)

def box21995_1_gram4 : Tree 12 := .split 21 0x321073857185715321537532321073857532213032107385215375327385753221303210738521535310 1 11 (38411486819982) box21995_1_gram5 box21995_1_gram6
private theorem box21995_1_gram4_checked : box21995_1_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_1_gram4_run box21995_1_gram4_left_eq box21995_1_gram4_right_eq box21995_1_gram5_checked box21995_1_gram6_checked

def box21995_1_gram2 : Tree 12 := .split 1 0xb751 0 5 (161330786046403) box21995_1_gram3 box21995_1_gram4
theorem box21995_1_gram2_checked : box21995_1_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_1_gram2_run box21995_1_gram2_left_eq box21995_1_gram2_right_eq box21995_1_gram3_checked box21995_1_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
