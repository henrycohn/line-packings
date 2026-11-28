module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12442_8_start : Option (Grid 12) := box12442_8_startRows.map Grid.ofRows
private theorem box12442_8_start_eq : (some (angleStart row12442Pattern row12442Cuts (206743370393976, 207112806300908))) = box12442_8_start := by decide +kernel

private def box12442_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_8_gram0_run0 : Option (Grid 12) := box12442_8_gram0_run0Rows.map Grid.ofRows
private theorem box12442_8_gram0_run0_eq : (box12442_8_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_8_gram0_run0 := by decide +kernel

private theorem box12442_8_gram0_run : box12442_8_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_8_gram0_run0 :=
  box12442_8_gram0_run0_eq

private def box12442_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram0_run0 0 0 4 6 (-114671920349500) false).map Grid.toRows)
private def box12442_8_gram0_left : Option (Grid 12) := box12442_8_gram0_leftRows.map Grid.ofRows
private theorem box12442_8_gram0_left_eq : splitChild? row12442Orientation.signs box12442_8_gram0_run0 0 0 4 6 (-114671920349500) false = box12442_8_gram0_left := by decide +kernel

private def box12442_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram0_run0 0 0 4 6 (-114671920349500) true).map Grid.toRows)
private def box12442_8_gram0_right : Option (Grid 12) := box12442_8_gram0_rightRows.map Grid.ofRows
private theorem box12442_8_gram0_right_eq : splitChild? row12442Orientation.signs box12442_8_gram0_run0 0 0 4 6 (-114671920349500) true = box12442_8_gram0_right := by decide +kernel

private theorem box12442_8_gram1_run : box12442_8_gram0_left.bind (run row12442Orientation.signs 0 0x0) = box12442_8_gram0_left :=
  run_from_zero row12442Orientation.signs 0 box12442_8_gram0_left

private def box12442_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram0_left 0 0 5 6 (81307731283696) false).map Grid.toRows)
private def box12442_8_gram1_left : Option (Grid 12) := box12442_8_gram1_leftRows.map Grid.ofRows
private theorem box12442_8_gram1_left_eq : splitChild? row12442Orientation.signs box12442_8_gram0_left 0 0 5 6 (81307731283696) false = box12442_8_gram1_left := by decide +kernel

private def box12442_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram0_left 0 0 5 6 (81307731283696) true).map Grid.toRows)
private def box12442_8_gram1_right : Option (Grid 12) := box12442_8_gram1_rightRows.map Grid.ofRows
private theorem box12442_8_gram1_right_eq : splitChild? row12442Orientation.signs box12442_8_gram0_left 0 0 5 6 (81307731283696) true = box12442_8_gram1_right := by decide +kernel

private theorem box12442_8_gram2_run : box12442_8_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_8_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_8_gram1_left

private def box12442_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram1_left 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box12442_8_gram2_left : Option (Grid 12) := box12442_8_gram2_leftRows.map Grid.ofRows
private theorem box12442_8_gram2_left_eq : splitChild? row12442Orientation.signs box12442_8_gram1_left 0 0 4 6 (-160892363325204) false = box12442_8_gram2_left := by decide +kernel

private def box12442_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram1_left 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box12442_8_gram2_right : Option (Grid 12) := box12442_8_gram2_rightRows.map Grid.ofRows
private theorem box12442_8_gram2_right_eq : splitChild? row12442Orientation.signs box12442_8_gram1_left 0 0 4 6 (-160892363325204) true = box12442_8_gram2_right := by decide +kernel

private def box12442_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_8_gram3_run0 : Option (Grid 12) := box12442_8_gram3_run0Rows.map Grid.ofRows
private theorem box12442_8_gram3_run0_eq : (box12442_8_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_8_gram3_run0 := by decide +kernel

private theorem box12442_8_gram3_run : box12442_8_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_8_gram3_run0 :=
  box12442_8_gram3_run0_eq

def box12442_8_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_8_gram3_checked : box12442_8_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram3_run (by decide +kernel)

private def box12442_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_8_gram4_run0 : Option (Grid 12) := box12442_8_gram4_run0Rows.map Grid.ofRows
private theorem box12442_8_gram4_run0_eq : (box12442_8_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_8_gram4_run0 := by decide +kernel

private theorem box12442_8_gram4_run : box12442_8_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_8_gram4_run0 :=
  box12442_8_gram4_run0_eq

private def box12442_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram4_run0 0 0 5 6 (54013229443792) false).map Grid.toRows)
private def box12442_8_gram4_left : Option (Grid 12) := box12442_8_gram4_leftRows.map Grid.ofRows
private theorem box12442_8_gram4_left_eq : splitChild? row12442Orientation.signs box12442_8_gram4_run0 0 0 5 6 (54013229443792) false = box12442_8_gram4_left := by decide +kernel

private def box12442_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram4_run0 0 0 5 6 (54013229443792) true).map Grid.toRows)
private def box12442_8_gram4_right : Option (Grid 12) := box12442_8_gram4_rightRows.map Grid.ofRows
private theorem box12442_8_gram4_right_eq : splitChild? row12442Orientation.signs box12442_8_gram4_run0 0 0 5 6 (54013229443792) true = box12442_8_gram4_right := by decide +kernel

private def box12442_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_8_gram5_run0 : Option (Grid 12) := box12442_8_gram5_run0Rows.map Grid.ofRows
private theorem box12442_8_gram5_run0_eq : (box12442_8_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_8_gram5_run0 := by decide +kernel

private theorem box12442_8_gram5_run : box12442_8_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_8_gram5_run0 :=
  box12442_8_gram5_run0_eq

def box12442_8_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_8_gram5_checked : box12442_8_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram5_run (by decide +kernel)

private def box12442_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_8_gram6_run0 : Option (Grid 12) := box12442_8_gram6_run0Rows.map Grid.ofRows
private theorem box12442_8_gram6_run0_eq : (box12442_8_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_8_gram6_run0 := by decide +kernel

private theorem box12442_8_gram6_run : box12442_8_gram4_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_8_gram6_run0 :=
  box12442_8_gram6_run0_eq

private def box12442_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram6_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box12442_8_gram6_left : Option (Grid 12) := box12442_8_gram6_leftRows.map Grid.ofRows
private theorem box12442_8_gram6_left_eq : splitChild? row12442Orientation.signs box12442_8_gram6_run0 0 0 4 6 (-137782141837352) false = box12442_8_gram6_left := by decide +kernel

private def box12442_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram6_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box12442_8_gram6_right : Option (Grid 12) := box12442_8_gram6_rightRows.map Grid.ofRows
private theorem box12442_8_gram6_right_eq : splitChild? row12442Orientation.signs box12442_8_gram6_run0 0 0 4 6 (-137782141837352) true = box12442_8_gram6_right := by decide +kernel

private def box12442_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram6_left.bind (run row12442Orientation.signs 8 0x516261522130321051a72175a5645164))).map Grid.toRows)
private def box12442_8_gram7_run0 : Option (Grid 12) := box12442_8_gram7_run0Rows.map Grid.ofRows
private theorem box12442_8_gram7_run0_eq : (box12442_8_gram6_left.bind (run row12442Orientation.signs 8 0x516261522130321051a72175a5645164)) = box12442_8_gram7_run0 := by decide +kernel

private theorem box12442_8_gram7_run : box12442_8_gram6_left.bind (run row12442Orientation.signs 8 0x516261522130321051a72175a5645164) = box12442_8_gram7_run0 :=
  box12442_8_gram7_run0_eq

def box12442_8_gram7 : Tree 12 := .close 8 0x516261522130321051a72175a5645164
private theorem box12442_8_gram7_checked : box12442_8_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram7_run (by decide +kernel)

private def box12442_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164))).map Grid.toRows)
private def box12442_8_gram8_run0 : Option (Grid 12) := box12442_8_gram8_run0Rows.map Grid.ofRows
private theorem box12442_8_gram8_run0_eq : (box12442_8_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164)) = box12442_8_gram8_run0 := by decide +kernel

private theorem box12442_8_gram8_run : box12442_8_gram6_right.bind (run row12442Orientation.signs 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164) = box12442_8_gram8_run0 :=
  box12442_8_gram8_run0_eq

def box12442_8_gram8 : Tree 12 := .close 15 0x21b661b4b164b162b15261522130321051a72197a59697a46194a9645164
private theorem box12442_8_gram8_checked : box12442_8_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram8_run (by decide +kernel)

def box12442_8_gram6 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-137782141837352) box12442_8_gram7 box12442_8_gram8
private theorem box12442_8_gram6_checked : box12442_8_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram6_run box12442_8_gram6_left_eq box12442_8_gram6_right_eq box12442_8_gram7_checked box12442_8_gram8_checked

def box12442_8_gram4 : Tree 12 := .split 1 0xa964 5 6 (54013229443792) box12442_8_gram5 box12442_8_gram6
private theorem box12442_8_gram4_checked : box12442_8_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram4_run box12442_8_gram4_left_eq box12442_8_gram4_right_eq box12442_8_gram5_checked box12442_8_gram6_checked

def box12442_8_gram2 : Tree 12 := .split 0 0x0 4 6 (-160892363325204) box12442_8_gram3 box12442_8_gram4
private theorem box12442_8_gram2_checked : box12442_8_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram2_run box12442_8_gram2_left_eq box12442_8_gram2_right_eq box12442_8_gram3_checked box12442_8_gram4_checked

private def box12442_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram1_right.bind (run row12442Orientation.signs 21 0x94616451619791a697a46194a154615471434371a951974191a576a451a4a57451747143437164957465))).map Grid.toRows)
private def box12442_8_gram9_run0 : Option (Grid 12) := box12442_8_gram9_run0Rows.map Grid.ofRows
private theorem box12442_8_gram9_run0_eq : (box12442_8_gram1_right.bind (run row12442Orientation.signs 21 0x94616451619791a697a46194a154615471434371a951974191a576a451a4a57451747143437164957465)) = box12442_8_gram9_run0 := by decide +kernel

private theorem box12442_8_gram9_run : box12442_8_gram1_right.bind (run row12442Orientation.signs 21 0x94616451619791a697a46194a154615471434371a951974191a576a451a4a57451747143437164957465) = box12442_8_gram9_run0 :=
  box12442_8_gram9_run0_eq

def box12442_8_gram9 : Tree 12 := .close 21 0x94616451619791a697a46194a154615471434371a951974191a576a451a4a57451747143437164957465
private theorem box12442_8_gram9_checked : box12442_8_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram9_run (by decide +kernel)

def box12442_8_gram1 : Tree 12 := .split 0 0x0 5 6 (81307731283696) box12442_8_gram2 box12442_8_gram9
private theorem box12442_8_gram1_checked : box12442_8_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram1_run box12442_8_gram1_left_eq box12442_8_gram1_right_eq box12442_8_gram2_checked box12442_8_gram9_checked

private def box12442_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram0_right.bind (run row12442Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box12442_8_gram10_run0 : Option (Grid 12) := box12442_8_gram10_run0Rows.map Grid.ofRows
private theorem box12442_8_gram10_run0_eq : (box12442_8_gram0_right.bind (run row12442Orientation.signs 1 0x61a4)) = box12442_8_gram10_run0 := by decide +kernel

private theorem box12442_8_gram10_run : box12442_8_gram0_right.bind (run row12442Orientation.signs 1 0x61a4) = box12442_8_gram10_run0 :=
  box12442_8_gram10_run0_eq

private def box12442_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram10_run0 0 0 5 6 (114671920349500) false).map Grid.toRows)
private def box12442_8_gram10_left : Option (Grid 12) := box12442_8_gram10_leftRows.map Grid.ofRows
private theorem box12442_8_gram10_left_eq : splitChild? row12442Orientation.signs box12442_8_gram10_run0 0 0 5 6 (114671920349500) false = box12442_8_gram10_left := by decide +kernel

private def box12442_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram10_run0 0 0 5 6 (114671920349500) true).map Grid.toRows)
private def box12442_8_gram10_right : Option (Grid 12) := box12442_8_gram10_rightRows.map Grid.ofRows
private theorem box12442_8_gram10_right_eq : splitChild? row12442Orientation.signs box12442_8_gram10_run0 0 0 5 6 (114671920349500) true = box12442_8_gram10_right := by decide +kernel

private theorem box12442_8_gram11_run : box12442_8_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_8_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_8_gram10_left

private def box12442_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram10_left 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box12442_8_gram11_left : Option (Grid 12) := box12442_8_gram11_leftRows.map Grid.ofRows
private theorem box12442_8_gram11_left_eq : splitChild? row12442Orientation.signs box12442_8_gram10_left 0 0 4 6 (-68451477373796) false = box12442_8_gram11_left := by decide +kernel

private def box12442_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram10_left 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box12442_8_gram11_right : Option (Grid 12) := box12442_8_gram11_rightRows.map Grid.ofRows
private theorem box12442_8_gram11_right_eq : splitChild? row12442Orientation.signs box12442_8_gram10_left 0 0 4 6 (-68451477373796) true = box12442_8_gram11_right := by decide +kernel

private def box12442_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964))).map Grid.toRows)
private def box12442_8_gram12_run0 : Option (Grid 12) := box12442_8_gram12_run0Rows.map Grid.ofRows
private theorem box12442_8_gram12_run0_eq : (box12442_8_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964)) = box12442_8_gram12_run0 := by decide +kernel

private theorem box12442_8_gram12_run : box12442_8_gram11_left.bind (run row12442Orientation.signs 2 0x86b4a964) = box12442_8_gram12_run0 :=
  box12442_8_gram12_run0_eq

private def box12442_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram12_run0 0 0 5 6 (68451477373796) false).map Grid.toRows)
private def box12442_8_gram12_left : Option (Grid 12) := box12442_8_gram12_leftRows.map Grid.ofRows
private theorem box12442_8_gram12_left_eq : splitChild? row12442Orientation.signs box12442_8_gram12_run0 0 0 5 6 (68451477373796) false = box12442_8_gram12_left := by decide +kernel

private def box12442_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram12_run0 0 0 5 6 (68451477373796) true).map Grid.toRows)
private def box12442_8_gram12_right : Option (Grid 12) := box12442_8_gram12_rightRows.map Grid.ofRows
private theorem box12442_8_gram12_right_eq : splitChild? row12442Orientation.signs box12442_8_gram12_run0 0 0 5 6 (68451477373796) true = box12442_8_gram12_right := by decide +kernel

private def box12442_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram12_left.bind (run row12442Orientation.signs 29 0x86b9b265516465b2b26597a4619465b29172437151a792b642b6a596b4657465b26597a465b2b9657465b26565b2b26565b2b26565b2b952b265))).map Grid.toRows)
private def box12442_8_gram13_run0 : Option (Grid 12) := box12442_8_gram13_run0Rows.map Grid.ofRows
private theorem box12442_8_gram13_run0_eq : (box12442_8_gram12_left.bind (run row12442Orientation.signs 29 0x86b9b265516465b2b26597a4619465b29172437151a792b642b6a596b4657465b26597a465b2b9657465b26565b2b26565b2b26565b2b952b265)) = box12442_8_gram13_run0 := by decide +kernel

private theorem box12442_8_gram13_run : box12442_8_gram12_left.bind (run row12442Orientation.signs 29 0x86b9b265516465b2b26597a4619465b29172437151a792b642b6a596b4657465b26597a465b2b9657465b26565b2b26565b2b26565b2b952b265) = box12442_8_gram13_run0 :=
  box12442_8_gram13_run0_eq

private def box12442_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram13_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box12442_8_gram13_left : Option (Grid 12) := box12442_8_gram13_leftRows.map Grid.ofRows
private theorem box12442_8_gram13_left_eq : splitChild? row12442Orientation.signs box12442_8_gram13_run0 0 0 4 6 (-91561698861648) false = box12442_8_gram13_left := by decide +kernel

private def box12442_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram13_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box12442_8_gram13_right : Option (Grid 12) := box12442_8_gram13_rightRows.map Grid.ofRows
private theorem box12442_8_gram13_right_eq : splitChild? row12442Orientation.signs box12442_8_gram13_run0 0 0 4 6 (-91561698861648) true = box12442_8_gram13_right := by decide +kernel

private def box12442_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b342934243212130321021ba82b993b8b398a2b692b682b6ba96b965a265426586b495a4b1a4a194a964a56465b29172b152))).map Grid.toRows)
private def box12442_8_gram14_run0 : Option (Grid 12) := box12442_8_gram14_run0Rows.map Grid.ofRows
private theorem box12442_8_gram14_run0_eq : (box12442_8_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b342934243212130321021ba82b993b8b398a2b692b682b6ba96b965a265426586b495a4b1a4a194a964a56465b29172b152)) = box12442_8_gram14_run0 := by decide +kernel

private theorem box12442_8_gram14_run : box12442_8_gram13_left.bind (run row12442Orientation.signs 27 0xb9839382b342934243212130321021ba82b993b8b398a2b692b682b6ba96b965a265426586b495a4b1a4a194a964a56465b29172b152) = box12442_8_gram14_run0 :=
  box12442_8_gram14_run0_eq

def box12442_8_gram14 : Tree 12 := .close 27 0xb9839382b342934243212130321021ba82b993b8b398a2b692b682b6ba96b965a265426586b495a4b1a4a194a964a56465b29172b152
private theorem box12442_8_gram14_checked : box12442_8_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram14_run (by decide +kernel)

private def box12442_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram13_right.bind (run row12442Orientation.signs 28 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965a265426595a4a964a56465b2b1524031))).map Grid.toRows)
private def box12442_8_gram15_run0 : Option (Grid 12) := box12442_8_gram15_run0Rows.map Grid.ofRows
private theorem box12442_8_gram15_run0_eq : (box12442_8_gram13_right.bind (run row12442Orientation.signs 28 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965a265426595a4a964a56465b2b1524031)) = box12442_8_gram15_run0 := by decide +kernel

private theorem box12442_8_gram15_run : box12442_8_gram13_right.bind (run row12442Orientation.signs 28 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965a265426595a4a964a56465b2b1524031) = box12442_8_gram15_run0 :=
  box12442_8_gram15_run0_eq

def box12442_8_gram15 : Tree 12 := .close 28 0x90b89065908390b29382b062605250423241403121304320321021ba82b993b892b682b6ba96b965a265426595a4a964a56465b2b1524031
private theorem box12442_8_gram15_checked : box12442_8_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram15_run (by decide +kernel)

def box12442_8_gram13 : Tree 12 := .split 29 0x86b9b265516465b2b26597a4619465b29172437151a792b642b6a596b4657465b26597a465b2b9657465b26565b2b26565b2b26565b2b952b265 4 6 (-91561698861648) box12442_8_gram14 box12442_8_gram15
private theorem box12442_8_gram13_checked : box12442_8_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram13_run box12442_8_gram13_left_eq box12442_8_gram13_right_eq box12442_8_gram14_checked box12442_8_gram15_checked

private def box12442_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265))).map Grid.toRows)
private def box12442_8_gram16_run0 : Option (Grid 12) := box12442_8_gram16_run0Rows.map Grid.ofRows
private theorem box12442_8_gram16_run0_eq : (box12442_8_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265)) = box12442_8_gram16_run0 := by decide +kernel

private theorem box12442_8_gram16_run : box12442_8_gram12_right.bind (run row12442Orientation.signs 4 0x917297a47465b265) = box12442_8_gram16_run0 :=
  box12442_8_gram16_run0_eq

private def box12442_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram16_run0 0 0 4 6 (-91561698861648) false).map Grid.toRows)
private def box12442_8_gram16_left : Option (Grid 12) := box12442_8_gram16_leftRows.map Grid.ofRows
private theorem box12442_8_gram16_left_eq : splitChild? row12442Orientation.signs box12442_8_gram16_run0 0 0 4 6 (-91561698861648) false = box12442_8_gram16_left := by decide +kernel

private def box12442_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram16_run0 0 0 4 6 (-91561698861648) true).map Grid.toRows)
private def box12442_8_gram16_right : Option (Grid 12) := box12442_8_gram16_rightRows.map Grid.ofRows
private theorem box12442_8_gram16_right_eq : splitChild? row12442Orientation.signs box12442_8_gram16_run0 0 0 4 6 (-91561698861648) true = box12442_8_gram16_right := by decide +kernel

private def box12442_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram16_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b1526152a2612130321021bab1526152a261213032102176615276a151646152213032102197a27697a4b1a4a19461945164917251a7746597a46194a964a564))).map Grid.toRows)
private def box12442_8_gram17_run0 : Option (Grid 12) := box12442_8_gram17_run0Rows.map Grid.ofRows
private theorem box12442_8_gram17_run0_eq : (box12442_8_gram16_left.bind (run row12442Orientation.signs 32 0x516261522130321021b6b1a2b1526152a2612130321021bab1526152a261213032102176615276a151646152213032102197a27697a4b1a4a19461945164917251a7746597a46194a964a564)) = box12442_8_gram17_run0 := by decide +kernel

private def box12442_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram17_run0.bind (run row12442Orientation.signs 6 0x516261522130321021b6b1a2))).map Grid.toRows)
private def box12442_8_gram17_run32 : Option (Grid 12) := box12442_8_gram17_run32Rows.map Grid.ofRows
private theorem box12442_8_gram17_run32_eq : (box12442_8_gram17_run0.bind (run row12442Orientation.signs 6 0x516261522130321021b6b1a2)) = box12442_8_gram17_run32 := by decide +kernel

private theorem box12442_8_gram17_run : box12442_8_gram16_left.bind (run row12442Orientation.signs 38 0x516261522130321021b6b1a2b1526152a2612130321021bab1526152a261213032102176615276a151646152213032102197a27697a4b1a4a19461945164917251a7746597a46194a964a564) = box12442_8_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 6 0x516261522130321021b6b1a2b1526152a2612130321021bab1526152a261213032102176615276a151646152213032102197a27697a4b1a4a19461945164917251a7746597a46194a964a564 box12442_8_gram17_run0_eq (box12442_8_gram17_run32_eq)

def box12442_8_gram17 : Tree 12 := .close 38 0x516261522130321021b6b1a2b1526152a2612130321021bab1526152a261213032102176615276a151646152213032102197a27697a4b1a4a19461945164917251a7746597a46194a964a564
private theorem box12442_8_gram17_checked : box12442_8_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram17_run (by decide +kernel)

private def box12442_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram16_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564))).map Grid.toRows)
private def box12442_8_gram18_run0 : Option (Grid 12) := box12442_8_gram18_run0Rows.map Grid.ofRows
private theorem box12442_8_gram18_run0_eq : (box12442_8_gram16_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564)) = box12442_8_gram18_run0 := by decide +kernel

private theorem box12442_8_gram18_run : box12442_8_gram16_right.bind (run row12442Orientation.signs 5 0x51a751a46194a964a564) = box12442_8_gram18_run0 :=
  box12442_8_gram18_run0_eq

private def box12442_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram18_run0 0 0 5 6 (91561698861648) false).map Grid.toRows)
private def box12442_8_gram18_left : Option (Grid 12) := box12442_8_gram18_leftRows.map Grid.ofRows
private theorem box12442_8_gram18_left_eq : splitChild? row12442Orientation.signs box12442_8_gram18_run0 0 0 5 6 (91561698861648) false = box12442_8_gram18_left := by decide +kernel

private def box12442_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram18_run0 0 0 5 6 (91561698861648) true).map Grid.toRows)
private def box12442_8_gram18_right : Option (Grid 12) := box12442_8_gram18_rightRows.map Grid.ofRows
private theorem box12442_8_gram18_right_eq : splitChild? row12442Orientation.signs box12442_8_gram18_run0 0 0 5 6 (91561698861648) true = box12442_8_gram18_right := by decide +kernel

private def box12442_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram18_left.bind (run row12442Orientation.signs 6 0xb9a442b6a596b465b2659564))).map Grid.toRows)
private def box12442_8_gram19_run0 : Option (Grid 12) := box12442_8_gram19_run0Rows.map Grid.ofRows
private theorem box12442_8_gram19_run0_eq : (box12442_8_gram18_left.bind (run row12442Orientation.signs 6 0xb9a442b6a596b465b2659564)) = box12442_8_gram19_run0 := by decide +kernel

private theorem box12442_8_gram19_run : box12442_8_gram18_left.bind (run row12442Orientation.signs 6 0xb9a442b6a596b465b2659564) = box12442_8_gram19_run0 :=
  box12442_8_gram19_run0_eq

private def box12442_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram19_run0 0 0 4 6 (-80006588117722) false).map Grid.toRows)
private def box12442_8_gram19_left : Option (Grid 12) := box12442_8_gram19_leftRows.map Grid.ofRows
private theorem box12442_8_gram19_left_eq : splitChild? row12442Orientation.signs box12442_8_gram19_run0 0 0 4 6 (-80006588117722) false = box12442_8_gram19_left := by decide +kernel

private def box12442_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram19_run0 0 0 4 6 (-80006588117722) true).map Grid.toRows)
private def box12442_8_gram19_right : Option (Grid 12) := box12442_8_gram19_rightRows.map Grid.ofRows
private theorem box12442_8_gram19_right_eq : splitChild? row12442Orientation.signs box12442_8_gram19_run0 0 0 4 6 (-80006588117722) true = box12442_8_gram19_right := by decide +kernel

private def box12442_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram19_left.bind (run row12442Orientation.signs 21 0x5162615251422130321021b6b1645164b15261522130321061942154917292b6426597a4b964a9645164))).map Grid.toRows)
private def box12442_8_gram20_run0 : Option (Grid 12) := box12442_8_gram20_run0Rows.map Grid.ofRows
private theorem box12442_8_gram20_run0_eq : (box12442_8_gram19_left.bind (run row12442Orientation.signs 21 0x5162615251422130321021b6b1645164b15261522130321061942154917292b6426597a4b964a9645164)) = box12442_8_gram20_run0 := by decide +kernel

private theorem box12442_8_gram20_run : box12442_8_gram19_left.bind (run row12442Orientation.signs 21 0x5162615251422130321021b6b1645164b15261522130321061942154917292b6426597a4b964a9645164) = box12442_8_gram20_run0 :=
  box12442_8_gram20_run0_eq

def box12442_8_gram20 : Tree 12 := .close 21 0x5162615251422130321021b6b1645164b15261522130321061942154917292b6426597a4b964a9645164
private theorem box12442_8_gram20_checked : box12442_8_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram20_run (by decide +kernel)

private def box12442_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram19_right.bind (run row12442Orientation.signs 22 0x41969164615451622130321021655164615251422130321061942154917292b697a5426595a451a4b964a564))).map Grid.toRows)
private def box12442_8_gram21_run0 : Option (Grid 12) := box12442_8_gram21_run0Rows.map Grid.ofRows
private theorem box12442_8_gram21_run0_eq : (box12442_8_gram19_right.bind (run row12442Orientation.signs 22 0x41969164615451622130321021655164615251422130321061942154917292b697a5426595a451a4b964a564)) = box12442_8_gram21_run0 := by decide +kernel

private theorem box12442_8_gram21_run : box12442_8_gram19_right.bind (run row12442Orientation.signs 22 0x41969164615451622130321021655164615251422130321061942154917292b697a5426595a451a4b964a564) = box12442_8_gram21_run0 :=
  box12442_8_gram21_run0_eq

def box12442_8_gram21 : Tree 12 := .close 22 0x41969164615451622130321021655164615251422130321061942154917292b697a5426595a451a4b964a564
private theorem box12442_8_gram21_checked : box12442_8_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram21_run (by decide +kernel)

def box12442_8_gram19 : Tree 12 := .split 6 0xb9a442b6a596b465b2659564 4 6 (-80006588117722) box12442_8_gram20 box12442_8_gram21
private theorem box12442_8_gram19_checked : box12442_8_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram19_run box12442_8_gram19_left_eq box12442_8_gram19_right_eq box12442_8_gram20_checked box12442_8_gram21_checked

private def box12442_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram18_right.bind (run row12442Orientation.signs 22 0x65212130321021b651766194b152615276a12130321021b691a66194b152615251a791a6b26551a4a5646152))).map Grid.toRows)
private def box12442_8_gram22_run0 : Option (Grid 12) := box12442_8_gram22_run0Rows.map Grid.ofRows
private theorem box12442_8_gram22_run0_eq : (box12442_8_gram18_right.bind (run row12442Orientation.signs 22 0x65212130321021b651766194b152615276a12130321021b691a66194b152615251a791a6b26551a4a5646152)) = box12442_8_gram22_run0 := by decide +kernel

private theorem box12442_8_gram22_run : box12442_8_gram18_right.bind (run row12442Orientation.signs 22 0x65212130321021b651766194b152615276a12130321021b691a66194b152615251a791a6b26551a4a5646152) = box12442_8_gram22_run0 :=
  box12442_8_gram22_run0_eq

def box12442_8_gram22 : Tree 12 := .close 22 0x65212130321021b651766194b152615276a12130321021b691a66194b152615251a791a6b26551a4a5646152
private theorem box12442_8_gram22_checked : box12442_8_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram22_run (by decide +kernel)

def box12442_8_gram18 : Tree 12 := .split 5 0x51a751a46194a964a564 5 6 (91561698861648) box12442_8_gram19 box12442_8_gram22
private theorem box12442_8_gram18_checked : box12442_8_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram18_run box12442_8_gram18_left_eq box12442_8_gram18_right_eq box12442_8_gram19_checked box12442_8_gram22_checked

def box12442_8_gram16 : Tree 12 := .split 4 0x917297a47465b265 4 6 (-91561698861648) box12442_8_gram17 box12442_8_gram18
private theorem box12442_8_gram16_checked : box12442_8_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram16_run box12442_8_gram16_left_eq box12442_8_gram16_right_eq box12442_8_gram17_checked box12442_8_gram18_checked

def box12442_8_gram12 : Tree 12 := .split 2 0x86b4a964 5 6 (68451477373796) box12442_8_gram13 box12442_8_gram16
private theorem box12442_8_gram12_checked : box12442_8_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram12_run box12442_8_gram12_left_eq box12442_8_gram12_right_eq box12442_8_gram13_checked box12442_8_gram16_checked

private def box12442_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram11_right.bind (run row12442Orientation.signs 16 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_8_gram23_run0 : Option (Grid 12) := box12442_8_gram23_run0Rows.map Grid.ofRows
private theorem box12442_8_gram23_run0_eq : (box12442_8_gram11_right.bind (run row12442Orientation.signs 16 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_8_gram23_run0 := by decide +kernel

private theorem box12442_8_gram23_run : box12442_8_gram11_right.bind (run row12442Orientation.signs 16 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_8_gram23_run0 :=
  box12442_8_gram23_run0_eq

private def box12442_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram23_run0 0 0 5 6 (68451477373796) false).map Grid.toRows)
private def box12442_8_gram23_left : Option (Grid 12) := box12442_8_gram23_leftRows.map Grid.ofRows
private theorem box12442_8_gram23_left_eq : splitChild? row12442Orientation.signs box12442_8_gram23_run0 0 0 5 6 (68451477373796) false = box12442_8_gram23_left := by decide +kernel

private def box12442_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram23_run0 0 0 5 6 (68451477373796) true).map Grid.toRows)
private def box12442_8_gram23_right : Option (Grid 12) := box12442_8_gram23_rightRows.map Grid.ofRows
private theorem box12442_8_gram23_right_eq : splitChild? row12442Orientation.signs box12442_8_gram23_run0 0 0 5 6 (68451477373796) true = box12442_8_gram23_right := by decide +kernel

private def box12442_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram23_left.bind (run row12442Orientation.signs 32 0xa87287328231a82121308120321082baa8b92197ba9697a5a2957295b965b265926597a495a4a56465b297a274a2a89282ba64a992b682b642b6ba96a896a596a276b26586b4b964a964))).map Grid.toRows)
private def box12442_8_gram24_run0 : Option (Grid 12) := box12442_8_gram24_run0Rows.map Grid.ofRows
private theorem box12442_8_gram24_run0_eq : (box12442_8_gram23_left.bind (run row12442Orientation.signs 32 0xa87287328231a82121308120321082baa8b92197ba9697a5a2957295b965b265926597a495a4a56465b297a274a2a89282ba64a992b682b642b6ba96a896a596a276b26586b4b964a964)) = box12442_8_gram24_run0 := by decide +kernel

private def box12442_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram24_run0.bind (run row12442Orientation.signs 5 0xa87287328231a8212130))).map Grid.toRows)
private def box12442_8_gram24_run32 : Option (Grid 12) := box12442_8_gram24_run32Rows.map Grid.ofRows
private theorem box12442_8_gram24_run32_eq : (box12442_8_gram24_run0.bind (run row12442Orientation.signs 5 0xa87287328231a8212130)) = box12442_8_gram24_run32 := by decide +kernel

private theorem box12442_8_gram24_run : box12442_8_gram23_left.bind (run row12442Orientation.signs 37 0xa87287328231a82121308120321082baa8b92197ba9697a5a2957295b965b265926597a495a4a56465b297a274a2a89282ba64a992b682b642b6ba96a896a596a276b26586b4b964a964) = box12442_8_gram24_run32 :=
  run_from_eq row12442Orientation.signs 32 5 0xa87287328231a82121308120321082baa8b92197ba9697a5a2957295b965b265926597a495a4a56465b297a274a2a89282ba64a992b682b642b6ba96a896a596a276b26586b4b964a964 box12442_8_gram24_run0_eq (box12442_8_gram24_run32_eq)

def box12442_8_gram24 : Tree 12 := .close 37 0xa87287328231a82121308120321082baa8b92197ba9697a5a2957295b965b265926597a495a4a56465b297a274a2a89282ba64a992b682b642b6ba96a896a596a276b26586b4b964a964
private theorem box12442_8_gram24_checked : box12442_8_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram24_run (by decide +kernel)

private def box12442_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram23_right.bind (run row12442Orientation.signs 26 0x61522130321021b6b1645164b15261522130321021b65164b15261522130321021b6b164b152615264a951a7b265a964a5645164))).map Grid.toRows)
private def box12442_8_gram25_run0 : Option (Grid 12) := box12442_8_gram25_run0Rows.map Grid.ofRows
private theorem box12442_8_gram25_run0_eq : (box12442_8_gram23_right.bind (run row12442Orientation.signs 26 0x61522130321021b6b1645164b15261522130321021b65164b15261522130321021b6b164b152615264a951a7b265a964a5645164)) = box12442_8_gram25_run0 := by decide +kernel

private theorem box12442_8_gram25_run : box12442_8_gram23_right.bind (run row12442Orientation.signs 26 0x61522130321021b6b1645164b15261522130321021b65164b15261522130321021b6b164b152615264a951a7b265a964a5645164) = box12442_8_gram25_run0 :=
  box12442_8_gram25_run0_eq

def box12442_8_gram25 : Tree 12 := .close 26 0x61522130321021b6b1645164b15261522130321021b65164b15261522130321021b6b164b152615264a951a7b265a964a5645164
private theorem box12442_8_gram25_checked : box12442_8_gram25.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram25_run (by decide +kernel)

def box12442_8_gram23 : Tree 12 := .split 16 0x86b964a9b964a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (68451477373796) box12442_8_gram24 box12442_8_gram25
private theorem box12442_8_gram23_checked : box12442_8_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram23_run box12442_8_gram23_left_eq box12442_8_gram23_right_eq box12442_8_gram24_checked box12442_8_gram25_checked

def box12442_8_gram11 : Tree 12 := .split 0 0x0 4 6 (-68451477373796) box12442_8_gram12 box12442_8_gram23
private theorem box12442_8_gram11_checked : box12442_8_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_8_gram11_run box12442_8_gram11_left_eq box12442_8_gram11_right_eq box12442_8_gram12_checked box12442_8_gram23_checked

private def box12442_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram10_right.bind (run row12442Orientation.signs 21 0x517661526597769597a451a491a6a59674656152659797a451a47465659797a451a7a5b6a96597657465))).map Grid.toRows)
private def box12442_8_gram26_run0 : Option (Grid 12) := box12442_8_gram26_run0Rows.map Grid.ofRows
private theorem box12442_8_gram26_run0_eq : (box12442_8_gram10_right.bind (run row12442Orientation.signs 21 0x517661526597769597a451a491a6a59674656152659797a451a47465659797a451a7a5b6a96597657465)) = box12442_8_gram26_run0 := by decide +kernel

private theorem box12442_8_gram26_run : box12442_8_gram10_right.bind (run row12442Orientation.signs 21 0x517661526597769597a451a491a6a59674656152659797a451a47465659797a451a7a5b6a96597657465) = box12442_8_gram26_run0 :=
  box12442_8_gram26_run0_eq

private def box12442_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram26_run0 0 0 4 6 (-68451477373796) false).map Grid.toRows)
private def box12442_8_gram26_left : Option (Grid 12) := box12442_8_gram26_leftRows.map Grid.ofRows
private theorem box12442_8_gram26_left_eq : splitChild? row12442Orientation.signs box12442_8_gram26_run0 0 0 4 6 (-68451477373796) false = box12442_8_gram26_left := by decide +kernel

private def box12442_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_8_gram26_run0 0 0 4 6 (-68451477373796) true).map Grid.toRows)
private def box12442_8_gram26_right : Option (Grid 12) := box12442_8_gram26_rightRows.map Grid.ofRows
private theorem box12442_8_gram26_right_eq : splitChild? row12442Orientation.signs box12442_8_gram26_run0 0 0 4 6 (-68451477373796) true = box12442_8_gram26_right := by decide +kernel

private def box12442_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram26_left.bind (run row12442Orientation.signs 23 0x65212130321021b65176b1a2b1526152b2a1213032106597a2762176769597a4b17451747154746551a46194a564))).map Grid.toRows)
private def box12442_8_gram27_run0 : Option (Grid 12) := box12442_8_gram27_run0Rows.map Grid.ofRows
private theorem box12442_8_gram27_run0_eq : (box12442_8_gram26_left.bind (run row12442Orientation.signs 23 0x65212130321021b65176b1a2b1526152b2a1213032106597a2762176769597a4b17451747154746551a46194a564)) = box12442_8_gram27_run0 := by decide +kernel

private theorem box12442_8_gram27_run : box12442_8_gram26_left.bind (run row12442Orientation.signs 23 0x65212130321021b65176b1a2b1526152b2a1213032106597a2762176769597a4b17451747154746551a46194a564) = box12442_8_gram27_run0 :=
  box12442_8_gram27_run0_eq

def box12442_8_gram27 : Tree 12 := .close 23 0x65212130321021b65176b1a2b1526152b2a1213032106597a2762176769597a4b17451747154746551a46194a564
private theorem box12442_8_gram27_checked : box12442_8_gram27.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box12442_8_gram27_run (by decide +kernel)

private def box12442_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_8_gram26_right.bind (run row12442Orientation.signs 26 0x312021b6b2a6b1a56175a5645162b1526152b2a1a571a2612130321064a9a276517621767695b26561a451a4a964a564b1546152))).map Grid.toRows)
private def box12442_8_gram28_run0 : Option (Grid 12) := box12442_8_gram28_run0Rows.map Grid.ofRows
private theorem box12442_8_gram28_run0_eq : (box12442_8_gram26_right.bind (run row12442Orientation.signs 26 0x312021b6b2a6b1a56175a5645162b1526152b2a1a571a2612130321064a9a276517621767695b26561a451a4a964a564b1546152)) = box12442_8_gram28_run0 := by decide +kernel

private theorem box12442_8_gram28_run : box12442_8_gram26_right.bind (run row12442Orientation.signs 26 0x312021b6b2a6b1a56175a5645162b1526152b2a1a571a2612130321064a9a276517621767695b26561a451a4a964a564b1546152) = box12442_8_gram28_run0 :=
  box12442_8_gram28_run0_eq

def box12442_8_gram28 : Tree 12 := .close 26 0x312021b6b2a6b1a56175a5645162b1526152b2a1a571a2612130321064a9a276517621767695b26561a451a4a964a564b1546152
private theorem box12442_8_gram28_checked : box12442_8_gram28.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box12442_8_gram28_run (by decide +kernel)

def box12442_8_gram26 : Tree 12 := .split 21 0x517661526597769597a451a491a6a59674656152659797a451a47465659797a451a7a5b6a96597657465 4 6 (-68451477373796) box12442_8_gram27 box12442_8_gram28
private theorem box12442_8_gram26_checked : box12442_8_gram26.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram26_run box12442_8_gram26_left_eq box12442_8_gram26_right_eq box12442_8_gram27_checked box12442_8_gram28_checked

def box12442_8_gram10 : Tree 12 := .split 1 0x61a4 5 6 (114671920349500) box12442_8_gram11 box12442_8_gram26
private theorem box12442_8_gram10_checked : box12442_8_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_8_gram10_run box12442_8_gram10_left_eq box12442_8_gram10_right_eq box12442_8_gram11_checked box12442_8_gram26_checked

def box12442_8_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-114671920349500) box12442_8_gram1 box12442_8_gram10
private theorem box12442_8_gram0_checked : box12442_8_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_8_start = true :=
  Tree.checkToFrom_split_eq box12442_8_gram0_run box12442_8_gram0_left_eq box12442_8_gram0_right_eq box12442_8_gram1_checked box12442_8_gram10_checked

def box12442_8 : CoherenceTree 12 := .box box12442_8_gram0

theorem box12442_8_checked : box12442_8.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12442_8_gram0)
    box12442_8_start_eq box12442_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
