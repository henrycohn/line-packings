module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part27.Row11434Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11434 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11434_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11434Pattern row11434Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11434_4_start : Option (Grid 12) := box11434_4_startRows.map Grid.ofRows
private theorem box11434_4_start_eq : (some (angleStart row11434Pattern row11434Cuts (205265626766245, 205635062673177))) = box11434_4_start := by decide +kernel

private def box11434_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_start.bind (run row11434Orientation.signs 3 0x213086ba3270))).map Grid.toRows)
private def box11434_4_gram0_run0 : Option (Grid 12) := box11434_4_gram0_run0Rows.map Grid.ofRows
private theorem box11434_4_gram0_run0_eq : (box11434_4_start.bind (run row11434Orientation.signs 3 0x213086ba3270)) = box11434_4_gram0_run0 := by decide +kernel

private theorem box11434_4_gram0_run : box11434_4_start.bind (run row11434Orientation.signs 3 0x213086ba3270) = box11434_4_gram0_run0 :=
  box11434_4_gram0_run0_eq

private def box11434_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram0_run0 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box11434_4_gram0_left : Option (Grid 12) := box11434_4_gram0_leftRows.map Grid.ofRows
private theorem box11434_4_gram0_left_eq : splitChild? row11434Orientation.signs box11434_4_gram0_run0 0 0 5 6 (111770001300543) false = box11434_4_gram0_left := by decide +kernel

private def box11434_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram0_run0 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box11434_4_gram0_right : Option (Grid 12) := box11434_4_gram0_rightRows.map Grid.ofRows
private theorem box11434_4_gram0_right_eq : splitChild? row11434Orientation.signs box11434_4_gram0_run0 0 0 5 6 (111770001300543) true = box11434_4_gram0_right := by decide +kernel

private def box11434_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265))).map Grid.toRows)
private def box11434_4_gram1_run0 : Option (Grid 12) := box11434_4_gram1_run0Rows.map Grid.ofRows
private theorem box11434_4_gram1_run0_eq : (box11434_4_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265)) = box11434_4_gram1_run0 := by decide +kernel

private theorem box11434_4_gram1_run : box11434_4_gram0_left.bind (run row11434Orientation.signs 3 0x82a642a6a265) = box11434_4_gram1_run0 :=
  box11434_4_gram1_run0_eq

private def box11434_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram1_run0 0 0 5 9 (103887390030451) false).map Grid.toRows)
private def box11434_4_gram1_left : Option (Grid 12) := box11434_4_gram1_leftRows.map Grid.ofRows
private theorem box11434_4_gram1_left_eq : splitChild? row11434Orientation.signs box11434_4_gram1_run0 0 0 5 9 (103887390030451) false = box11434_4_gram1_left := by decide +kernel

private def box11434_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram1_run0 0 0 5 9 (103887390030451) true).map Grid.toRows)
private def box11434_4_gram1_right : Option (Grid 12) := box11434_4_gram1_rightRows.map Grid.ofRows
private theorem box11434_4_gram1_right_eq : splitChild? row11434Orientation.signs box11434_4_gram1_run0 0 0 5 9 (103887390030451) true = box11434_4_gram1_right := by decide +kernel

private theorem box11434_4_gram2_run : box11434_4_gram1_left.bind (run row11434Orientation.signs 0 0x0) = box11434_4_gram1_left :=
  run_from_zero row11434Orientation.signs 0 box11434_4_gram1_left

private def box11434_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram1_left 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box11434_4_gram2_left : Option (Grid 12) := box11434_4_gram2_leftRows.map Grid.ofRows
private theorem box11434_4_gram2_left_eq : splitChild? row11434Orientation.signs box11434_4_gram1_left 0 0 5 6 (64837470614226) false = box11434_4_gram2_left := by decide +kernel

private def box11434_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram1_left 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box11434_4_gram2_right : Option (Grid 12) := box11434_4_gram2_rightRows.map Grid.ofRows
private theorem box11434_4_gram2_right_eq : splitChild? row11434Orientation.signs box11434_4_gram1_left 0 0 5 6 (64837470614226) true = box11434_4_gram2_right := by decide +kernel

private def box11434_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram2_left.bind (run row11434Orientation.signs 32 0x869586a285a28231213086203210a2656054218365a285928172504287323241403140212130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031))).map Grid.toRows)
private def box11434_4_gram3_run0 : Option (Grid 12) := box11434_4_gram3_run0Rows.map Grid.ofRows
private theorem box11434_4_gram3_run0_eq : (box11434_4_gram2_left.bind (run row11434Orientation.signs 32 0x869586a285a28231213086203210a2656054218365a285928172504287323241403140212130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031)) = box11434_4_gram3_run0 := by decide +kernel

private def box11434_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram3_run0.bind (run row11434Orientation.signs 7 0x869586a285a28231213086203210))).map Grid.toRows)
private def box11434_4_gram3_run32 : Option (Grid 12) := box11434_4_gram3_run32Rows.map Grid.ofRows
private theorem box11434_4_gram3_run32_eq : (box11434_4_gram3_run0.bind (run row11434Orientation.signs 7 0x869586a285a28231213086203210)) = box11434_4_gram3_run32 := by decide +kernel

private theorem box11434_4_gram3_run : box11434_4_gram2_left.bind (run row11434Orientation.signs 39 0x869586a285a28231213086203210a2656054218365a285928172504287323241403140212130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031) = box11434_4_gram3_run32 :=
  run_from_eq row11434Orientation.signs 32 7 0x869586a285a28231213086203210a2656054218365a285928172504287323241403140212130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031 box11434_4_gram3_run0_eq (box11434_4_gram3_run32_eq)

def box11434_4_gram3 : Tree 12 := .close 39 0x869586a285a28231213086203210a2656054218365a285928172504287323241403140212130432082bab276a265426576a265a23241403121304320a265426565a232414031432042a6a2654031
private theorem box11434_4_gram3_checked : box11434_4_gram3.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram3_run (by decide +kernel)

private def box11434_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654))).map Grid.toRows)
private def box11434_4_gram4_run0 : Option (Grid 12) := box11434_4_gram4_run0Rows.map Grid.ofRows
private theorem box11434_4_gram4_run0_eq : (box11434_4_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654)) = box11434_4_gram4_run0 := by decide +kernel

private theorem box11434_4_gram4_run : box11434_4_gram2_right.bind (run row11434Orientation.signs 2 0xb2767654) = box11434_4_gram4_run0 :=
  box11434_4_gram4_run0_eq

private def box11434_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_run0 0 0 5 9 (60896164979180) false).map Grid.toRows)
private def box11434_4_gram4_left : Option (Grid 12) := box11434_4_gram4_leftRows.map Grid.ofRows
private theorem box11434_4_gram4_left_eq : splitChild? row11434Orientation.signs box11434_4_gram4_run0 0 0 5 9 (60896164979180) false = box11434_4_gram4_left := by decide +kernel

private def box11434_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_run0 0 0 5 9 (60896164979180) true).map Grid.toRows)
private def box11434_4_gram4_right : Option (Grid 12) := box11434_4_gram4_rightRows.map Grid.ofRows
private theorem box11434_4_gram4_right_eq : splitChild? row11434Orientation.signs box11434_4_gram4_run0 0 0 5 9 (60896164979180) true = box11434_4_gram4_right := by decide +kernel

private theorem box11434_4_gram5_run : box11434_4_gram4_left.bind (run row11434Orientation.signs 0 0x0) = box11434_4_gram4_left :=
  run_from_zero row11434Orientation.signs 0 box11434_4_gram4_left

private def box11434_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_left 0 0 5 6 (88303735957384) false).map Grid.toRows)
private def box11434_4_gram5_left : Option (Grid 12) := box11434_4_gram5_leftRows.map Grid.ofRows
private theorem box11434_4_gram5_left_eq : splitChild? row11434Orientation.signs box11434_4_gram4_left 0 0 5 6 (88303735957384) false = box11434_4_gram5_left := by decide +kernel

private def box11434_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_left 0 0 5 6 (88303735957384) true).map Grid.toRows)
private def box11434_4_gram5_right : Option (Grid 12) := box11434_4_gram5_rightRows.map Grid.ofRows
private theorem box11434_4_gram5_right_eq : splitChild? row11434Orientation.signs box11434_4_gram4_left 0 0 5 6 (88303735957384) true = box11434_4_gram5_right := by decide +kernel

private def box11434_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram5_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031))).map Grid.toRows)
private def box11434_4_gram6_run0 : Option (Grid 12) := box11434_4_gram6_run0Rows.map Grid.ofRows
private theorem box11434_4_gram6_run0_eq : (box11434_4_gram5_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031)) = box11434_4_gram6_run0 := by decide +kernel

private theorem box11434_4_gram6_run : box11434_4_gram5_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031) = box11434_4_gram6_run0 :=
  box11434_4_gram6_run0_eq

def box11434_4_gram6 : Tree 12 := .close 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031
private theorem box11434_4_gram6_checked : box11434_4_gram6.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram6_run (by decide +kernel)

private def box11434_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram5_right.bind (run row11434Orientation.signs 20 0x8231213032102183817232418230213032412130432032414031432042658792403182ba42a6a265))).map Grid.toRows)
private def box11434_4_gram7_run0 : Option (Grid 12) := box11434_4_gram7_run0Rows.map Grid.ofRows
private theorem box11434_4_gram7_run0_eq : (box11434_4_gram5_right.bind (run row11434Orientation.signs 20 0x8231213032102183817232418230213032412130432032414031432042658792403182ba42a6a265)) = box11434_4_gram7_run0 := by decide +kernel

private theorem box11434_4_gram7_run : box11434_4_gram5_right.bind (run row11434Orientation.signs 20 0x8231213032102183817232418230213032412130432032414031432042658792403182ba42a6a265) = box11434_4_gram7_run0 :=
  box11434_4_gram7_run0_eq

def box11434_4_gram7 : Tree 12 := .close 20 0x8231213032102183817232418230213032412130432032414031432042658792403182ba42a6a265
private theorem box11434_4_gram7_checked : box11434_4_gram7.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram7_run (by decide +kernel)

def box11434_4_gram5 : Tree 12 := .split 0 0x0 5 6 (88303735957384) box11434_4_gram6 box11434_4_gram7
private theorem box11434_4_gram5_checked : box11434_4_gram5.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram5_run box11434_4_gram5_left_eq box11434_4_gram5_right_eq box11434_4_gram6_checked box11434_4_gram7_checked

private theorem box11434_4_gram8_run : box11434_4_gram4_right.bind (run row11434Orientation.signs 0 0x0) = box11434_4_gram4_right :=
  run_from_zero row11434Orientation.signs 0 box11434_4_gram4_right

private def box11434_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_right 0 0 5 6 (88303735957384) false).map Grid.toRows)
private def box11434_4_gram8_left : Option (Grid 12) := box11434_4_gram8_leftRows.map Grid.ofRows
private theorem box11434_4_gram8_left_eq : splitChild? row11434Orientation.signs box11434_4_gram4_right 0 0 5 6 (88303735957384) false = box11434_4_gram8_left := by decide +kernel

private def box11434_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram4_right 0 0 5 6 (88303735957384) true).map Grid.toRows)
private def box11434_4_gram8_right : Option (Grid 12) := box11434_4_gram8_rightRows.map Grid.ofRows
private theorem box11434_4_gram8_right_eq : splitChild? row11434Orientation.signs box11434_4_gram4_right 0 0 5 6 (88303735957384) true = box11434_4_gram8_right := by decide +kernel

private def box11434_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram8_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031))).map Grid.toRows)
private def box11434_4_gram9_run0 : Option (Grid 12) := box11434_4_gram9_run0Rows.map Grid.ofRows
private theorem box11434_4_gram9_run0_eq : (box11434_4_gram8_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031)) = box11434_4_gram9_run0 := by decide +kernel

private theorem box11434_4_gram9_run : box11434_4_gram8_left.bind (run row11434Orientation.signs 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031) = box11434_4_gram9_run0 :=
  box11434_4_gram9_run0_eq

def box11434_4_gram9 : Tree 12 := .close 32 0x318281328231213032102183213032102183817232418231214021304320817232414031213043203241403121304320426532414031432082ba42a6a2654031
private theorem box11434_4_gram9_checked : box11434_4_gram9.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram9_run (by decide +kernel)

private def box11434_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram8_right.bind (run row11434Orientation.signs 22 0x823121303210218381723241213043203241403143204265879282ba82a642a6b27686959765a26576544031))).map Grid.toRows)
private def box11434_4_gram10_run0 : Option (Grid 12) := box11434_4_gram10_run0Rows.map Grid.ofRows
private theorem box11434_4_gram10_run0_eq : (box11434_4_gram8_right.bind (run row11434Orientation.signs 22 0x823121303210218381723241213043203241403143204265879282ba82a642a6b27686959765a26576544031)) = box11434_4_gram10_run0 := by decide +kernel

private theorem box11434_4_gram10_run : box11434_4_gram8_right.bind (run row11434Orientation.signs 22 0x823121303210218381723241213043203241403143204265879282ba82a642a6b27686959765a26576544031) = box11434_4_gram10_run0 :=
  box11434_4_gram10_run0_eq

def box11434_4_gram10 : Tree 12 := .close 22 0x823121303210218381723241213043203241403143204265879282ba82a642a6b27686959765a26576544031
private theorem box11434_4_gram10_checked : box11434_4_gram10.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram10_run (by decide +kernel)

def box11434_4_gram8 : Tree 12 := .split 0 0x0 5 6 (88303735957384) box11434_4_gram9 box11434_4_gram10
private theorem box11434_4_gram8_checked : box11434_4_gram8.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box11434_4_gram8_run box11434_4_gram8_left_eq box11434_4_gram8_right_eq box11434_4_gram9_checked box11434_4_gram10_checked

def box11434_4_gram4 : Tree 12 := .split 2 0xb2767654 5 9 (60896164979180) box11434_4_gram5 box11434_4_gram8
private theorem box11434_4_gram4_checked : box11434_4_gram4.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11434_4_gram4_run box11434_4_gram4_left_eq box11434_4_gram4_right_eq box11434_4_gram5_checked box11434_4_gram8_checked

def box11434_4_gram2 : Tree 12 := .split 0 0x0 5 6 (64837470614226) box11434_4_gram3 box11434_4_gram4
private theorem box11434_4_gram2_checked : box11434_4_gram2.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram2_run box11434_4_gram2_left_eq box11434_4_gram2_right_eq box11434_4_gram3_checked box11434_4_gram4_checked

private def box11434_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram1_right.bind (run row11434Orientation.signs 8 0x40314320403143204031432091544031))).map Grid.toRows)
private def box11434_4_gram11_run0 : Option (Grid 12) := box11434_4_gram11_run0Rows.map Grid.ofRows
private theorem box11434_4_gram11_run0_eq : (box11434_4_gram1_right.bind (run row11434Orientation.signs 8 0x40314320403143204031432091544031)) = box11434_4_gram11_run0 := by decide +kernel

private theorem box11434_4_gram11_run : box11434_4_gram1_right.bind (run row11434Orientation.signs 8 0x40314320403143204031432091544031) = box11434_4_gram11_run0 :=
  box11434_4_gram11_run0_eq

private def box11434_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram11_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box11434_4_gram11_left : Option (Grid 12) := box11434_4_gram11_leftRows.map Grid.ofRows
private theorem box11434_4_gram11_left_eq : splitChild? row11434Orientation.signs box11434_4_gram11_run0 0 0 5 6 (64837470614226) false = box11434_4_gram11_left := by decide +kernel

private def box11434_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram11_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box11434_4_gram11_right : Option (Grid 12) := box11434_4_gram11_rightRows.map Grid.ofRows
private theorem box11434_4_gram11_right_eq : splitChild? row11434Orientation.signs box11434_4_gram11_run0 0 0 5 6 (64837470614226) true = box11434_4_gram11_right := by decide +kernel

private def box11434_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram11_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130432082bab0a8b276b085a265426565a28592b062a06260525042324140312130432082ba76b9b596b2769765a265426565a232414031432042a6a26540314320))).map Grid.toRows)
private def box11434_4_gram12_run0 : Option (Grid 12) := box11434_4_gram12_run0Rows.map Grid.ofRows
private theorem box11434_4_gram12_run0_eq : (box11434_4_gram11_left.bind (run row11434Orientation.signs 32 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130432082bab0a8b276b085a265426565a28592b062a06260525042324140312130432082ba76b9b596b2769765a265426565a232414031432042a6a26540314320)) = box11434_4_gram12_run0 := by decide +kernel

private def box11434_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram12_run0.bind (run row11434Orientation.signs 17 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130))).map Grid.toRows)
private def box11434_4_gram12_run32 : Option (Grid 12) := box11434_4_gram12_run32Rows.map Grid.ofRows
private theorem box11434_4_gram12_run32_eq : (box11434_4_gram12_run0.bind (run row11434Orientation.signs 17 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130)) = box11434_4_gram12_run32 := by decide +kernel

private theorem box11434_4_gram12_run : box11434_4_gram11_left.bind (run row11434Orientation.signs 49 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130432082bab0a8b276b085a265426565a28592b062a06260525042324140312130432082ba76b9b596b2769765a265426565a232414031432042a6a26540314320) = box11434_4_gram12_run32 :=
  run_from_eq row11434Orientation.signs 32 17 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130432082bab0a8b276b085a265426565a28592b062a06260525042324140312130432082ba76b9b596b2769765a265426565a232414031432042a6a26540314320 box11434_4_gram12_run0_eq (box11434_4_gram12_run32_eq)

def box11434_4_gram12 : Tree 12 := .close 49 0x318281323241823121304320321082ba4265218365a28172873232414031b2802130432082bab0a8b276b085a265426565a28592b062a06260525042324140312130432082ba76b9b596b2769765a265426565a232414031432042a6a26540314320
private theorem box11434_4_gram12_checked : box11434_4_gram12.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram12_run (by decide +kernel)

private def box11434_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram11_right.bind (run row11434Orientation.signs 32 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b997b6b276829587929582708282ba76b997b676b997b6b27682958792958282ba76b997b676b997b676b997b6b2764031432076b997b6829576b942a69765a265))).map Grid.toRows)
private def box11434_4_gram13_run0 : Option (Grid 12) := box11434_4_gram13_run0Rows.map Grid.ofRows
private theorem box11434_4_gram13_run0_eq : (box11434_4_gram11_right.bind (run row11434Orientation.signs 32 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b997b6b276829587929582708282ba76b997b676b997b6b27682958792958282ba76b997b676b997b676b997b6b2764031432076b997b6829576b942a69765a265)) = box11434_4_gram13_run0 := by decide +kernel

private def box11434_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram13_run0.bind (run row11434Orientation.signs 16 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b9))).map Grid.toRows)
private def box11434_4_gram13_run32 : Option (Grid 12) := box11434_4_gram13_run32Rows.map Grid.ofRows
private theorem box11434_4_gram13_run32_eq : (box11434_4_gram13_run0.bind (run row11434Orientation.signs 16 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b9)) = box11434_4_gram13_run32 := by decide +kernel

private theorem box11434_4_gram13_run : box11434_4_gram11_right.bind (run row11434Orientation.signs 48 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b997b6b276829587929582708282ba76b997b676b997b6b27682958792958282ba76b997b676b997b676b997b6b2764031432076b997b6829576b942a69765a265) = box11434_4_gram13_run32 :=
  run_from_eq row11434Orientation.signs 32 16 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b997b6b276829587929582708282ba76b997b676b997b6b27682958792958282ba76b997b676b997b676b997b6b2764031432076b997b6829576b942a69765a265 box11434_4_gram13_run0_eq (box11434_4_gram13_run32_eq)

private def box11434_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram13_run32 0 0 5 9 (136680619336365) false).map Grid.toRows)
private def box11434_4_gram13_left : Option (Grid 12) := box11434_4_gram13_leftRows.map Grid.ofRows
private theorem box11434_4_gram13_left_eq : splitChild? row11434Orientation.signs box11434_4_gram13_run32 0 0 5 9 (136680619336365) false = box11434_4_gram13_left := by decide +kernel

private def box11434_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram13_run32 0 0 5 9 (136680619336365) true).map Grid.toRows)
private def box11434_4_gram13_right : Option (Grid 12) := box11434_4_gram13_rightRows.map Grid.ofRows
private theorem box11434_4_gram13_right_eq : splitChild? row11434Orientation.signs box11434_4_gram13_run32 0 0 5 9 (136680619336365) true = box11434_4_gram13_right := by decide +kernel

private def box11434_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram13_left.bind (run row11434Orientation.signs 32 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b99175519497514051403197b691755194432076b997b6917551944031432076b997b6917551944031432076b997b6917551944031432076b997b6917551949172403121304320))).map Grid.toRows)
private def box11434_4_gram14_run0 : Option (Grid 12) := box11434_4_gram14_run0Rows.map Grid.ofRows
private theorem box11434_4_gram14_run0_eq : (box11434_4_gram13_left.bind (run row11434Orientation.signs 32 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b99175519497514051403197b691755194432076b997b6917551944031432076b997b6917551944031432076b997b6917551944031432076b997b6917551949172403121304320)) = box11434_4_gram14_run0 := by decide +kernel

private def box11434_4_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram14_run0.bind (run row11434Orientation.signs 21 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b9917551949751))).map Grid.toRows)
private def box11434_4_gram14_run32 : Option (Grid 12) := box11434_4_gram14_run32Rows.map Grid.ofRows
private theorem box11434_4_gram14_run32_eq : (box11434_4_gram14_run0.bind (run row11434Orientation.signs 21 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b9917551949751)) = box11434_4_gram14_run32 := by decide +kernel

private theorem box11434_4_gram14_run : box11434_4_gram13_left.bind (run row11434Orientation.signs 53 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b99175519497514051403197b691755194432076b997b6917551944031432076b997b6917551944031432076b997b6917551944031432076b997b6917551949172403121304320) = box11434_4_gram14_run32 :=
  run_from_eq row11434Orientation.signs 32 21 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b99175519497514051403197b691755194432076b997b6917551944031432076b997b6917551944031432076b997b6917551944031432076b997b6917551949172403121304320 box11434_4_gram14_run0_eq (box11434_4_gram14_run32_eq)

def box11434_4_gram14 : Tree 12 := .close 53 0x9571915097b651949054905150414031431076b997b691755194975140514031431076b99175519497514051403197b691755194432076b997b6917551944031432076b997b6917551944031432076b997b6917551944031432076b997b6917551949172403121304320
private theorem box11434_4_gram14_checked : box11434_4_gram14.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram14_run (by decide +kernel)

private def box11434_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172))).map Grid.toRows)
private def box11434_4_gram15_run0 : Option (Grid 12) := box11434_4_gram15_run0Rows.map Grid.ofRows
private theorem box11434_4_gram15_run0_eq : (box11434_4_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172)) = box11434_4_gram15_run0 := by decide +kernel

private theorem box11434_4_gram15_run : box11434_4_gram13_right.bind (run row11434Orientation.signs 8 0x91755194915451838592539291728172) = box11434_4_gram15_run0 :=
  box11434_4_gram15_run0_eq

def box11434_4_gram15 : Tree 12 := .close 8 0x91755194915451838592539291728172
private theorem box11434_4_gram15_checked : box11434_4_gram15.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram15_run (by decide +kernel)

def box11434_4_gram13 : Tree 12 := .split 48 0x76b997b6327076b997b67082703240313270432082ba76b997b64031432076b997b6b276829587929582708282ba76b997b676b997b6b27682958792958282ba76b997b676b997b676b997b6b2764031432076b997b6829576b942a69765a265 5 9 (136680619336365) box11434_4_gram14 box11434_4_gram15
private theorem box11434_4_gram13_checked : box11434_4_gram13.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11434_4_gram13_run box11434_4_gram13_left_eq box11434_4_gram13_right_eq box11434_4_gram14_checked box11434_4_gram15_checked

def box11434_4_gram11 : Tree 12 := .split 8 0x40314320403143204031432091544031 5 6 (64837470614226) box11434_4_gram12 box11434_4_gram13
private theorem box11434_4_gram11_checked : box11434_4_gram11.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11434_4_gram11_run box11434_4_gram11_left_eq box11434_4_gram11_right_eq box11434_4_gram12_checked box11434_4_gram13_checked

def box11434_4_gram1 : Tree 12 := .split 3 0x82a642a6a265 5 9 (103887390030451) box11434_4_gram2 box11434_4_gram11
private theorem box11434_4_gram1_checked : box11434_4_gram1.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram1_run box11434_4_gram1_left_eq box11434_4_gram1_right_eq box11434_4_gram2_checked box11434_4_gram11_checked

private def box11434_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562))).map Grid.toRows)
private def box11434_4_gram16_run0 : Option (Grid 12) := box11434_4_gram16_run0Rows.map Grid.ofRows
private theorem box11434_4_gram16_run0_eq : (box11434_4_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562)) = box11434_4_gram16_run0 := by decide +kernel

private theorem box11434_4_gram16_run : box11434_4_gram0_right.bind (run row11434Orientation.signs 3 0xb27676549562) = box11434_4_gram16_run0 :=
  box11434_4_gram16_run0_eq

private def box11434_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram16_run0 0 0 5 9 (77887043195766) false).map Grid.toRows)
private def box11434_4_gram16_left : Option (Grid 12) := box11434_4_gram16_leftRows.map Grid.ofRows
private theorem box11434_4_gram16_left_eq : splitChild? row11434Orientation.signs box11434_4_gram16_run0 0 0 5 9 (77887043195766) false = box11434_4_gram16_left := by decide +kernel

private def box11434_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram16_run0 0 0 5 9 (77887043195766) true).map Grid.toRows)
private def box11434_4_gram16_right : Option (Grid 12) := box11434_4_gram16_rightRows.map Grid.ofRows
private theorem box11434_4_gram16_right_eq : splitChild? row11434Orientation.signs box11434_4_gram16_run0 0 0 5 9 (77887043195766) true = box11434_4_gram16_right := by decide +kernel

private def box11434_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295))).map Grid.toRows)
private def box11434_4_gram17_run0 : Option (Grid 12) := box11434_4_gram17_run0Rows.map Grid.ofRows
private theorem box11434_4_gram17_run0_eq : (box11434_4_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295)) = box11434_4_gram17_run0 := by decide +kernel

private theorem box11434_4_gram17_run : box11434_4_gram16_left.bind (run row11434Orientation.signs 2 0x65b98295) = box11434_4_gram17_run0 :=
  box11434_4_gram17_run0_eq

private def box11434_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram17_run0 0 0 5 6 (145348873043153) false).map Grid.toRows)
private def box11434_4_gram17_left : Option (Grid 12) := box11434_4_gram17_leftRows.map Grid.ofRows
private theorem box11434_4_gram17_left_eq : splitChild? row11434Orientation.signs box11434_4_gram17_run0 0 0 5 6 (145348873043153) false = box11434_4_gram17_left := by decide +kernel

private def box11434_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram17_run0 0 0 5 6 (145348873043153) true).map Grid.toRows)
private def box11434_4_gram17_right : Option (Grid 12) := box11434_4_gram17_rightRows.map Grid.ofRows
private theorem box11434_4_gram17_right_eq : splitChild? row11434Orientation.signs box11434_4_gram17_run0 0 0 5 6 (145348873043153) true = box11434_4_gram17_right := by decide +kernel

private def box11434_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265))).map Grid.toRows)
private def box11434_4_gram18_run0 : Option (Grid 12) := box11434_4_gram18_run0Rows.map Grid.ofRows
private theorem box11434_4_gram18_run0_eq : (box11434_4_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265)) = box11434_4_gram18_run0 := by decide +kernel

private theorem box11434_4_gram18_run : box11434_4_gram17_left.bind (run row11434Orientation.signs 3 0x82ba82a6a265) = box11434_4_gram18_run0 :=
  box11434_4_gram18_run0_eq

private def box11434_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram18_run0 0 0 5 9 (47895991561838) false).map Grid.toRows)
private def box11434_4_gram18_left : Option (Grid 12) := box11434_4_gram18_leftRows.map Grid.ofRows
private theorem box11434_4_gram18_left_eq : splitChild? row11434Orientation.signs box11434_4_gram18_run0 0 0 5 9 (47895991561838) false = box11434_4_gram18_left := by decide +kernel

private def box11434_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram18_run0 0 0 5 9 (47895991561838) true).map Grid.toRows)
private def box11434_4_gram18_right : Option (Grid 12) := box11434_4_gram18_rightRows.map Grid.ofRows
private theorem box11434_4_gram18_right_eq : splitChild? row11434Orientation.signs box11434_4_gram18_run0 0 0 5 9 (47895991561838) true = box11434_4_gram18_right := by decide +kernel

private theorem box11434_4_gram19_run : box11434_4_gram18_left.bind (run row11434Orientation.signs 0 0x0) = box11434_4_gram18_left :=
  run_from_zero row11434Orientation.signs 0 box11434_4_gram18_left

private def box11434_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram18_left 0 0 5 6 (128559437171848) false).map Grid.toRows)
private def box11434_4_gram19_left : Option (Grid 12) := box11434_4_gram19_leftRows.map Grid.ofRows
private theorem box11434_4_gram19_left_eq : splitChild? row11434Orientation.signs box11434_4_gram18_left 0 0 5 6 (128559437171848) false = box11434_4_gram19_left := by decide +kernel

private def box11434_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11434Orientation.signs box11434_4_gram18_left 0 0 5 6 (128559437171848) true).map Grid.toRows)
private def box11434_4_gram19_right : Option (Grid 12) := box11434_4_gram19_rightRows.map Grid.ofRows
private theorem box11434_4_gram19_right_eq : splitChild? row11434Orientation.signs box11434_4_gram18_left 0 0 5 6 (128559437171848) true = box11434_4_gram19_right := by decide +kernel

private def box11434_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram19_left.bind (run row11434Orientation.signs 14 0x312021838172324121308792324121304371328082ba42a67465a265))).map Grid.toRows)
private def box11434_4_gram20_run0 : Option (Grid 12) := box11434_4_gram20_run0Rows.map Grid.ofRows
private theorem box11434_4_gram20_run0_eq : (box11434_4_gram19_left.bind (run row11434Orientation.signs 14 0x312021838172324121308792324121304371328082ba42a67465a265)) = box11434_4_gram20_run0 := by decide +kernel

private theorem box11434_4_gram20_run : box11434_4_gram19_left.bind (run row11434Orientation.signs 14 0x312021838172324121308792324121304371328082ba42a67465a265) = box11434_4_gram20_run0 :=
  box11434_4_gram20_run0_eq

def box11434_4_gram20 : Tree 12 := .close 14 0x312021838172324121308792324121304371328082ba42a67465a265
private theorem box11434_4_gram20_checked : box11434_4_gram20.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box11434_4_gram20_run (by decide +kernel)

private def box11434_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram19_right.bind (run row11434Orientation.signs 12 0x87323241872121308792328082ba42a5437597657465a265))).map Grid.toRows)
private def box11434_4_gram21_run0 : Option (Grid 12) := box11434_4_gram21_run0Rows.map Grid.ofRows
private theorem box11434_4_gram21_run0_eq : (box11434_4_gram19_right.bind (run row11434Orientation.signs 12 0x87323241872121308792328082ba42a5437597657465a265)) = box11434_4_gram21_run0 := by decide +kernel

private theorem box11434_4_gram21_run : box11434_4_gram19_right.bind (run row11434Orientation.signs 12 0x87323241872121308792328082ba42a5437597657465a265) = box11434_4_gram21_run0 :=
  box11434_4_gram21_run0_eq

def box11434_4_gram21 : Tree 12 := .close 12 0x87323241872121308792328082ba42a5437597657465a265
private theorem box11434_4_gram21_checked : box11434_4_gram21.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram21_run (by decide +kernel)

def box11434_4_gram19 : Tree 12 := .split 0 0x0 5 6 (128559437171848) box11434_4_gram20 box11434_4_gram21
private theorem box11434_4_gram19_checked : box11434_4_gram19.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram19_run box11434_4_gram19_left_eq box11434_4_gram19_right_eq box11434_4_gram20_checked box11434_4_gram21_checked

private def box11434_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram18_right.bind (run row11434Orientation.signs 10 0x7182817287328230213032102187879282959765))).map Grid.toRows)
private def box11434_4_gram22_run0 : Option (Grid 12) := box11434_4_gram22_run0Rows.map Grid.ofRows
private theorem box11434_4_gram22_run0_eq : (box11434_4_gram18_right.bind (run row11434Orientation.signs 10 0x7182817287328230213032102187879282959765)) = box11434_4_gram22_run0 := by decide +kernel

private theorem box11434_4_gram22_run : box11434_4_gram18_right.bind (run row11434Orientation.signs 10 0x7182817287328230213032102187879282959765) = box11434_4_gram22_run0 :=
  box11434_4_gram22_run0_eq

def box11434_4_gram22 : Tree 12 := .close 10 0x7182817287328230213032102187879282959765
private theorem box11434_4_gram22_checked : box11434_4_gram22.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram22_run (by decide +kernel)

def box11434_4_gram18 : Tree 12 := .split 3 0x82ba82a6a265 5 9 (47895991561838) box11434_4_gram19 box11434_4_gram22
private theorem box11434_4_gram18_checked : box11434_4_gram18.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram17_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram18_run box11434_4_gram18_left_eq box11434_4_gram18_right_eq box11434_4_gram19_checked box11434_4_gram22_checked

private def box11434_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram17_right.bind (run row11434Orientation.signs 8 0x312021878792872182ba82a69765a265))).map Grid.toRows)
private def box11434_4_gram23_run0 : Option (Grid 12) := box11434_4_gram23_run0Rows.map Grid.ofRows
private theorem box11434_4_gram23_run0_eq : (box11434_4_gram17_right.bind (run row11434Orientation.signs 8 0x312021878792872182ba82a69765a265)) = box11434_4_gram23_run0 := by decide +kernel

private theorem box11434_4_gram23_run : box11434_4_gram17_right.bind (run row11434Orientation.signs 8 0x312021878792872182ba82a69765a265) = box11434_4_gram23_run0 :=
  box11434_4_gram23_run0_eq

def box11434_4_gram23 : Tree 12 := .close 8 0x312021878792872182ba82a69765a265
private theorem box11434_4_gram23_checked : box11434_4_gram23.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram23_run (by decide +kernel)

def box11434_4_gram17 : Tree 12 := .split 2 0x65b98295 5 6 (145348873043153) box11434_4_gram18 box11434_4_gram23
private theorem box11434_4_gram17_checked : box11434_4_gram17.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram16_left = true :=
  Tree.checkToFrom_split_eq box11434_4_gram17_run box11434_4_gram17_left_eq box11434_4_gram17_right_eq box11434_4_gram18_checked box11434_4_gram23_checked

private def box11434_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11434_4_gram16_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba218782b6b276a265879282ba76b965b982a686959765a2656592))).map Grid.toRows)
private def box11434_4_gram24_run0 : Option (Grid 12) := box11434_4_gram24_run0Rows.map Grid.ofRows
private theorem box11434_4_gram24_run0_eq : (box11434_4_gram16_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba218782b6b276a265879282ba76b965b982a686959765a2656592)) = box11434_4_gram24_run0 := by decide +kernel

private theorem box11434_4_gram24_run : box11434_4_gram16_right.bind (run row11434Orientation.signs 19 0x8721823021308120321082ba218782b6b276a265879282ba76b965b982a686959765a2656592) = box11434_4_gram24_run0 :=
  box11434_4_gram24_run0_eq

def box11434_4_gram24 : Tree 12 := .close 19 0x8721823021308120321082ba218782b6b276a265879282ba76b965b982a686959765a2656592
private theorem box11434_4_gram24_checked : box11434_4_gram24.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box11434_4_gram24_run (by decide +kernel)

def box11434_4_gram16 : Tree 12 := .split 3 0xb27676549562 5 9 (77887043195766) box11434_4_gram17 box11434_4_gram24
private theorem box11434_4_gram16_checked : box11434_4_gram16.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11434_4_gram16_run box11434_4_gram16_left_eq box11434_4_gram16_right_eq box11434_4_gram17_checked box11434_4_gram24_checked

def box11434_4_gram0 : Tree 12 := .split 3 0x213086ba3270 5 6 (111770001300543) box11434_4_gram1 box11434_4_gram16
private theorem box11434_4_gram0_checked : box11434_4_gram0.checkToFrom row11434Orientation.signs (fun _ => false) box11434_4_start = true :=
  Tree.checkToFrom_split_eq box11434_4_gram0_run box11434_4_gram0_left_eq box11434_4_gram0_right_eq box11434_4_gram1_checked box11434_4_gram16_checked

def box11434_4 : CoherenceTree 12 := .box box11434_4_gram0

theorem box11434_4_checked : box11434_4.withAngles row11434Pattern row11434Orientation.signs row11434Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11434Pattern) (s := row11434Orientation.signs) (cuts := row11434Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11434_4_gram0)
    box11434_4_start_eq box11434_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
