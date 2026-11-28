module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17149Box08.Bounds

/-! # Gram checks for row 17149 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17149_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265))).map Grid.toRows)
private def box17149_8_gram22_run0 : Option (Grid 12) := box17149_8_gram22_run0Rows.map Grid.ofRows
private theorem box17149_8_gram22_run0_eq : (box17149_8_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265)) = box17149_8_gram22_run0 := by decide +kernel

private theorem box17149_8_gram22_run : box17149_8_gram4_right.bind (run row17149Orientation.signs 2 0xa2969265) = box17149_8_gram22_run0 :=
  box17149_8_gram22_run0_eq

private def box17149_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram22_run0 0 0 4 5 (45341255885944) false).map Grid.toRows)
private def box17149_8_gram22_left : Option (Grid 12) := box17149_8_gram22_leftRows.map Grid.ofRows
private theorem box17149_8_gram22_left_eq : splitChild? row17149Orientation.signs box17149_8_gram22_run0 0 0 4 5 (45341255885944) false = box17149_8_gram22_left := by decide +kernel

private def box17149_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram22_run0 0 0 4 5 (45341255885944) true).map Grid.toRows)
private def box17149_8_gram22_right : Option (Grid 12) := box17149_8_gram22_rightRows.map Grid.ofRows
private theorem box17149_8_gram22_right_eq : splitChild? row17149Orientation.signs box17149_8_gram22_run0 0 0 4 5 (45341255885944) true = box17149_8_gram22_right := by decide +kernel

private def box17149_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram22_left.bind (run row17149Orientation.signs 1 0xa564))).map Grid.toRows)
private def box17149_8_gram23_run0 : Option (Grid 12) := box17149_8_gram23_run0Rows.map Grid.ofRows
private theorem box17149_8_gram23_run0_eq : (box17149_8_gram22_left.bind (run row17149Orientation.signs 1 0xa564)) = box17149_8_gram23_run0 := by decide +kernel

private theorem box17149_8_gram23_run : box17149_8_gram22_left.bind (run row17149Orientation.signs 1 0xa564) = box17149_8_gram23_run0 :=
  box17149_8_gram23_run0_eq

private def box17149_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram23_run0 0 0 5 6 (185484831182977) false).map Grid.toRows)
private def box17149_8_gram23_left : Option (Grid 12) := box17149_8_gram23_leftRows.map Grid.ofRows
private theorem box17149_8_gram23_left_eq : splitChild? row17149Orientation.signs box17149_8_gram23_run0 0 0 5 6 (185484831182977) false = box17149_8_gram23_left := by decide +kernel

private def box17149_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram23_run0 0 0 5 6 (185484831182977) true).map Grid.toRows)
private def box17149_8_gram23_right : Option (Grid 12) := box17149_8_gram23_rightRows.map Grid.ofRows
private theorem box17149_8_gram23_right_eq : splitChild? row17149Orientation.signs box17149_8_gram23_run0 0 0 5 6 (185484831182977) true = box17149_8_gram23_right := by decide +kernel

private def box17149_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram23_left.bind (run row17149Orientation.signs 32 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a0947054407275425042403143103210705440725042403143107054407240314310705440724021214074a570544072754274a57054a5629462a296509674a594659265a562))).map Grid.toRows)
private def box17149_8_gram24_run0 : Option (Grid 12) := box17149_8_gram24_run0Rows.map Grid.ofRows
private theorem box17149_8_gram24_run0_eq : (box17149_8_gram23_left.bind (run row17149Orientation.signs 32 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a0947054407275425042403143103210705440725042403143107054407240314310705440724021214074a570544072754274a57054a5629462a296509674a594659265a562)) = box17149_8_gram24_run0 := by decide +kernel

private def box17149_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram24_run0.bind (run row17149Orientation.signs 32 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a09470544072))).map Grid.toRows)
private def box17149_8_gram24_run32 : Option (Grid 12) := box17149_8_gram24_run32Rows.map Grid.ofRows
private theorem box17149_8_gram24_run32_eq : (box17149_8_gram24_run0.bind (run row17149Orientation.signs 32 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a09470544072)) = box17149_8_gram24_run32 := by decide +kernel

private def box17149_8_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram24_run32.bind (run row17149Orientation.signs 9 0x51a94296509674a5a2549143a56260529460))).map Grid.toRows)
private def box17149_8_gram24_run64 : Option (Grid 12) := box17149_8_gram24_run64Rows.map Grid.ofRows
private theorem box17149_8_gram24_run64_eq : (box17149_8_gram24_run32.bind (run row17149Orientation.signs 9 0x51a94296509674a5a2549143a56260529460)) = box17149_8_gram24_run64 := by decide +kernel

private theorem box17149_8_gram24_run : box17149_8_gram23_left.bind (run row17149Orientation.signs 73 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a0947054407275425042403143103210705440725042403143107054407240314310705440724021214074a570544072754274a57054a5629462a296509674a594659265a562) = box17149_8_gram24_run64 :=
  run_from_eq row17149Orientation.signs 32 41 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a0947054407275425042403143103210705440725042403143107054407240314310705440724021214074a570544072754274a57054a5629462a296509674a594659265a562 box17149_8_gram24_run0_eq (run_from_eq row17149Orientation.signs 32 9 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a09470544072 box17149_8_gram24_run32_eq (box17149_8_gram24_run64_eq))

private def box17149_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram24_run64 0 0 4 5 (33786145142018) false).map Grid.toRows)
private def box17149_8_gram24_left : Option (Grid 12) := box17149_8_gram24_leftRows.map Grid.ofRows
private theorem box17149_8_gram24_left_eq : splitChild? row17149Orientation.signs box17149_8_gram24_run64 0 0 4 5 (33786145142018) false = box17149_8_gram24_left := by decide +kernel

private def box17149_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17149Orientation.signs box17149_8_gram24_run64 0 0 4 5 (33786145142018) true).map Grid.toRows)
private def box17149_8_gram24_right : Option (Grid 12) := box17149_8_gram24_rightRows.map Grid.ofRows
private theorem box17149_8_gram24_right_eq : splitChild? row17149Orientation.signs box17149_8_gram24_run64 0 0 4 5 (33786145142018) true = box17149_8_gram24_right := by decide +kernel

private def box17149_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram24_left.bind (run row17149Orientation.signs 22 0x4271745121407130731051a940a6429674a571a5a564a072a562605275427042504240319460514071304310))).map Grid.toRows)
private def box17149_8_gram25_run0 : Option (Grid 12) := box17149_8_gram25_run0Rows.map Grid.ofRows
private theorem box17149_8_gram25_run0_eq : (box17149_8_gram24_left.bind (run row17149Orientation.signs 22 0x4271745121407130731051a940a6429674a571a5a564a072a562605275427042504240319460514071304310)) = box17149_8_gram25_run0 := by decide +kernel

private theorem box17149_8_gram25_run : box17149_8_gram24_left.bind (run row17149Orientation.signs 22 0x4271745121407130731051a940a6429674a571a5a564a072a562605275427042504240319460514071304310) = box17149_8_gram25_run0 :=
  box17149_8_gram25_run0_eq

def box17149_8_gram25 : Tree 12 := .close 22 0x4271745121407130731051a940a6429674a571a5a564a072a562605275427042504240319460514071304310
private theorem box17149_8_gram25_checked : box17149_8_gram25.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box17149_8_gram25_run (by decide +kernel)

private def box17149_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram24_right.bind (run row17149Orientation.signs 16 0x42712140743071307310431040a674a571a54265a564a072a562704251407130))).map Grid.toRows)
private def box17149_8_gram26_run0 : Option (Grid 12) := box17149_8_gram26_run0Rows.map Grid.ofRows
private theorem box17149_8_gram26_run0_eq : (box17149_8_gram24_right.bind (run row17149Orientation.signs 16 0x42712140743071307310431040a674a571a54265a564a072a562704251407130)) = box17149_8_gram26_run0 := by decide +kernel

private theorem box17149_8_gram26_run : box17149_8_gram24_right.bind (run row17149Orientation.signs 16 0x42712140743071307310431040a674a571a54265a564a072a562704251407130) = box17149_8_gram26_run0 :=
  box17149_8_gram26_run0_eq

def box17149_8_gram26 : Tree 12 := .close 16 0x42712140743071307310431040a674a571a54265a564a072a562704251407130
private theorem box17149_8_gram26_checked : box17149_8_gram26.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram26_run (by decide +kernel)

def box17149_8_gram24 : Tree 12 := .split 73 0x51a94296509674a5a2549143a56260529460a2605096a0646052734251425042403121404310509660525042403143105096705460525042403143105096a0724072605250424031431074a5a0947054407275425042403143103210705440725042403143107054407240314310705440724021214074a570544072754274a57054a5629462a296509674a594659265a562 4 5 (33786145142018) box17149_8_gram25 box17149_8_gram26
private theorem box17149_8_gram24_checked : box17149_8_gram24.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram24_run box17149_8_gram24_left_eq box17149_8_gram24_right_eq box17149_8_gram25_checked box17149_8_gram26_checked

private def box17149_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram23_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_8_gram27_run0 : Option (Grid 12) := box17149_8_gram27_run0Rows.map Grid.ofRows
private theorem box17149_8_gram27_run0_eq : (box17149_8_gram23_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_8_gram27_run0 := by decide +kernel

private theorem box17149_8_gram27_run : box17149_8_gram23_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_8_gram27_run0 :=
  box17149_8_gram27_run0_eq

def box17149_8_gram27 : Tree 12 := .close 1 0x6054
private theorem box17149_8_gram27_checked : box17149_8_gram27.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram27_run (by decide +kernel)

def box17149_8_gram23 : Tree 12 := .split 1 0xa564 5 6 (185484831182977) box17149_8_gram24 box17149_8_gram27
private theorem box17149_8_gram23_checked : box17149_8_gram23.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box17149_8_gram23_run box17149_8_gram23_left_eq box17149_8_gram23_right_eq box17149_8_gram24_checked box17149_8_gram27_checked

private def box17149_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17149_8_gram22_right.bind (run row17149Orientation.signs 1 0x6054))).map Grid.toRows)
private def box17149_8_gram28_run0 : Option (Grid 12) := box17149_8_gram28_run0Rows.map Grid.ofRows
private theorem box17149_8_gram28_run0_eq : (box17149_8_gram22_right.bind (run row17149Orientation.signs 1 0x6054)) = box17149_8_gram28_run0 := by decide +kernel

private theorem box17149_8_gram28_run : box17149_8_gram22_right.bind (run row17149Orientation.signs 1 0x6054) = box17149_8_gram28_run0 :=
  box17149_8_gram28_run0_eq

def box17149_8_gram28 : Tree 12 := .close 1 0x6054
private theorem box17149_8_gram28_checked : box17149_8_gram28.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box17149_8_gram28_run (by decide +kernel)

def box17149_8_gram22 : Tree 12 := .split 2 0xa2969265 4 5 (45341255885944) box17149_8_gram23 box17149_8_gram28
theorem box17149_8_gram22_checked : box17149_8_gram22.checkToFrom row17149Orientation.signs (fun _ => false) box17149_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17149_8_gram22_run box17149_8_gram22_left_eq box17149_8_gram22_right_eq box17149_8_gram23_checked box17149_8_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
