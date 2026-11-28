module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box15.Bounds

/-! # Gram checks for row 29713 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29713_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram13_left.bind (run row29713Orientation.signs 14 0x40a1a47040a1a47040a1a470a193a093a931903191a3a193a9b190a1))).map Grid.toRows)
private def box29713_15_gram14_run0 : Option (Grid 12) := box29713_15_gram14_run0Rows.map Grid.ofRows
private theorem box29713_15_gram14_run0_eq : (box29713_15_gram13_left.bind (run row29713Orientation.signs 14 0x40a1a47040a1a47040a1a470a193a093a931903191a3a193a9b190a1)) = box29713_15_gram14_run0 := by decide +kernel

private theorem box29713_15_gram14_run : box29713_15_gram13_left.bind (run row29713Orientation.signs 14 0x40a1a47040a1a47040a1a470a193a093a931903191a3a193a9b190a1) = box29713_15_gram14_run0 :=
  box29713_15_gram14_run0_eq

private def box29713_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram14_run0 0 0 5 10 (-69889722618657) false).map Grid.toRows)
private def box29713_15_gram14_left : Option (Grid 12) := box29713_15_gram14_leftRows.map Grid.ofRows
private theorem box29713_15_gram14_left_eq : splitChild? row29713Orientation.signs box29713_15_gram14_run0 0 0 5 10 (-69889722618657) false = box29713_15_gram14_left := by decide +kernel

private def box29713_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_15_gram14_run0 0 0 5 10 (-69889722618657) true).map Grid.toRows)
private def box29713_15_gram14_right : Option (Grid 12) := box29713_15_gram14_rightRows.map Grid.ofRows
private theorem box29713_15_gram14_right_eq : splitChild? row29713Orientation.signs box29713_15_gram14_run0 0 0 5 10 (-69889722618657) true = box29713_15_gram14_right := by decide +kernel

private def box29713_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram14_left.bind (run row29713Orientation.signs 32 0xb451b4a0a470b450b1a9b0a9b16591a36193a0937082a9b187a1b0a180a150a140a1a891a9319031b4a071a0a47096bab16591a3a1936193a9b1b1a561a591a3a193a093a9b196bab1a5a193a9b161bab6a5b1a5))).map Grid.toRows)
private def box29713_15_gram15_run0 : Option (Grid 12) := box29713_15_gram15_run0Rows.map Grid.ofRows
private theorem box29713_15_gram15_run0_eq : (box29713_15_gram14_left.bind (run row29713Orientation.signs 32 0xb451b4a0a470b450b1a9b0a9b16591a36193a0937082a9b187a1b0a180a150a140a1a891a9319031b4a071a0a47096bab16591a3a1936193a9b1b1a561a591a3a193a093a9b196bab1a5a193a9b161bab6a5b1a5)) = box29713_15_gram15_run0 := by decide +kernel

private def box29713_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram15_run0.bind (run row29713Orientation.signs 10 0xb451b4a0a470b450b1a9b0a9b16591a36193a093))).map Grid.toRows)
private def box29713_15_gram15_run32 : Option (Grid 12) := box29713_15_gram15_run32Rows.map Grid.ofRows
private theorem box29713_15_gram15_run32_eq : (box29713_15_gram15_run0.bind (run row29713Orientation.signs 10 0xb451b4a0a470b450b1a9b0a9b16591a36193a093)) = box29713_15_gram15_run32 := by decide +kernel

private theorem box29713_15_gram15_run : box29713_15_gram14_left.bind (run row29713Orientation.signs 42 0xb451b4a0a470b450b1a9b0a9b16591a36193a0937082a9b187a1b0a180a150a140a1a891a9319031b4a071a0a47096bab16591a3a1936193a9b1b1a561a591a3a193a093a9b196bab1a5a193a9b161bab6a5b1a5) = box29713_15_gram15_run32 :=
  run_from_eq row29713Orientation.signs 32 10 0xb451b4a0a470b450b1a9b0a9b16591a36193a0937082a9b187a1b0a180a150a140a1a891a9319031b4a071a0a47096bab16591a3a1936193a9b1b1a561a591a3a193a093a9b196bab1a5a193a9b161bab6a5b1a5 box29713_15_gram15_run0_eq (box29713_15_gram15_run32_eq)

def box29713_15_gram15 : Tree 12 := .close 42 0xb451b4a0a470b450b1a9b0a9b16591a36193a0937082a9b187a1b0a180a150a140a1a891a9319031b4a071a0a47096bab16591a3a1936193a9b1b1a561a591a3a193a093a9b196bab1a5a193a9b161bab6a5b1a5
private theorem box29713_15_gram15_checked : box29713_15_gram15.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box29713_15_gram15_run (by decide +kernel)

private def box29713_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_15_gram14_right.bind (run row29713Orientation.signs 3 0xb6a5a541a470))).map Grid.toRows)
private def box29713_15_gram16_run0 : Option (Grid 12) := box29713_15_gram16_run0Rows.map Grid.ofRows
private theorem box29713_15_gram16_run0_eq : (box29713_15_gram14_right.bind (run row29713Orientation.signs 3 0xb6a5a541a470)) = box29713_15_gram16_run0 := by decide +kernel

private theorem box29713_15_gram16_run : box29713_15_gram14_right.bind (run row29713Orientation.signs 3 0xb6a5a541a470) = box29713_15_gram16_run0 :=
  box29713_15_gram16_run0_eq

def box29713_15_gram16 : Tree 12 := .close 3 0xb6a5a541a470
private theorem box29713_15_gram16_checked : box29713_15_gram16.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box29713_15_gram16_run (by decide +kernel)

def box29713_15_gram14 : Tree 12 := .split 14 0x40a1a47040a1a47040a1a470a193a093a931903191a3a193a9b190a1 5 10 (-69889722618657) box29713_15_gram15 box29713_15_gram16
theorem box29713_15_gram14_checked : box29713_15_gram14.checkToFrom row29713Orientation.signs (fun _ => false) box29713_15_gram13_left = true :=
  Tree.checkToFrom_split_eq box29713_15_gram14_run box29713_15_gram14_left_eq box29713_15_gram14_right_eq box29713_15_gram15_checked box29713_15_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
