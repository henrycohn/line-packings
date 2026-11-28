module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box12.Bounds

/-! # Gram checks for row 27031 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27031_12_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram199_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_12_gram200_run0 : Option (Grid 12) := box27031_12_gram200_run0Rows.map Grid.ofRows
private theorem box27031_12_gram200_run0_eq : (box27031_12_gram199_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_12_gram200_run0 := by decide +kernel

private theorem box27031_12_gram200_run : box27031_12_gram199_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_12_gram200_run0 :=
  box27031_12_gram200_run0_eq

private def box27031_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_run0 0 0 0 10 (-68557402938540) false).map Grid.toRows)
private def box27031_12_gram200_left : Option (Grid 12) := box27031_12_gram200_leftRows.map Grid.ofRows
private theorem box27031_12_gram200_left_eq : splitChild? row27031Orientation.signs box27031_12_gram200_run0 0 0 0 10 (-68557402938540) false = box27031_12_gram200_left := by decide +kernel

private def box27031_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_run0 0 0 0 10 (-68557402938540) true).map Grid.toRows)
private def box27031_12_gram200_right : Option (Grid 12) := box27031_12_gram200_rightRows.map Grid.ofRows
private theorem box27031_12_gram200_right_eq : splitChild? row27031Orientation.signs box27031_12_gram200_run0 0 0 0 10 (-68557402938540) true = box27031_12_gram200_right := by decide +kernel

private theorem box27031_12_gram201_run : box27031_12_gram200_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram200_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram200_left

private def box27031_12_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_left 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram201_left : Option (Grid 12) := box27031_12_gram201_leftRows.map Grid.ofRows
private theorem box27031_12_gram201_left_eq : splitChild? row27031Orientation.signs box27031_12_gram200_left 0 0 0 7 (163089952817594) false = box27031_12_gram201_left := by decide +kernel

private def box27031_12_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_left 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram201_right : Option (Grid 12) := box27031_12_gram201_rightRows.map Grid.ofRows
private theorem box27031_12_gram201_right_eq : splitChild? row27031Orientation.signs box27031_12_gram200_left 0 0 0 7 (163089952817594) true = box27031_12_gram201_right := by decide +kernel

private theorem box27031_12_gram202_run : box27031_12_gram201_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram201_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram201_left

private def box27031_12_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram201_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram202_left : Option (Grid 12) := box27031_12_gram202_leftRows.map Grid.ofRows
private theorem box27031_12_gram202_left_eq : splitChild? row27031Orientation.signs box27031_12_gram201_left 0 0 4 7 (-163089952817595) false = box27031_12_gram202_left := by decide +kernel

private def box27031_12_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram201_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram202_right : Option (Grid 12) := box27031_12_gram202_rightRows.map Grid.ofRows
private theorem box27031_12_gram202_right_eq : splitChild? row27031Orientation.signs box27031_12_gram201_left 0 0 4 7 (-163089952817595) true = box27031_12_gram202_right := by decide +kernel

private def box27031_12_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram202_left.bind (run row27031Orientation.signs 4 0x9174a49771947140))).map Grid.toRows)
private def box27031_12_gram203_run0 : Option (Grid 12) := box27031_12_gram203_run0Rows.map Grid.ofRows
private theorem box27031_12_gram203_run0_eq : (box27031_12_gram202_left.bind (run row27031Orientation.signs 4 0x9174a49771947140)) = box27031_12_gram203_run0 := by decide +kernel

private theorem box27031_12_gram203_run : box27031_12_gram202_left.bind (run row27031Orientation.signs 4 0x9174a49771947140) = box27031_12_gram203_run0 :=
  box27031_12_gram203_run0_eq

private def box27031_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram203_run0 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram203_left : Option (Grid 12) := box27031_12_gram203_leftRows.map Grid.ofRows
private theorem box27031_12_gram203_left_eq : splitChild? row27031Orientation.signs box27031_12_gram203_run0 0 0 0 10 (-91896260770224) false = box27031_12_gram203_left := by decide +kernel

private def box27031_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram203_run0 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram203_right : Option (Grid 12) := box27031_12_gram203_rightRows.map Grid.ofRows
private theorem box27031_12_gram203_right_eq : splitChild? row27031Orientation.signs box27031_12_gram203_run0 0 0 0 10 (-91896260770224) true = box27031_12_gram203_right := by decide +kernel

private def box27031_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram203_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130))).map Grid.toRows)
private def box27031_12_gram204_run0 : Option (Grid 12) := box27031_12_gram204_run0Rows.map Grid.ofRows
private theorem box27031_12_gram204_run0_eq : (box27031_12_gram203_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130)) = box27031_12_gram204_run0 := by decide +kernel

private theorem box27031_12_gram204_run : box27031_12_gram203_left.bind (run row27031Orientation.signs 5 0x213032a0a270a340a130) = box27031_12_gram204_run0 :=
  box27031_12_gram204_run0_eq

private def box27031_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram204_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram204_left : Option (Grid 12) := box27031_12_gram204_leftRows.map Grid.ofRows
private theorem box27031_12_gram204_left_eq : splitChild? row27031Orientation.signs box27031_12_gram204_run0 0 0 0 7 (140339654262071) false = box27031_12_gram204_left := by decide +kernel

private def box27031_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram204_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram204_right : Option (Grid 12) := box27031_12_gram204_rightRows.map Grid.ofRows
private theorem box27031_12_gram204_right_eq : splitChild? row27031Orientation.signs box27031_12_gram204_run0 0 0 0 7 (140339654262071) true = box27031_12_gram204_right := by decide +kernel

private def box27031_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram204_left.bind (run row27031Orientation.signs 5 0x42312130429732a0a270))).map Grid.toRows)
private def box27031_12_gram205_run0 : Option (Grid 12) := box27031_12_gram205_run0Rows.map Grid.ofRows
private theorem box27031_12_gram205_run0_eq : (box27031_12_gram204_left.bind (run row27031Orientation.signs 5 0x42312130429732a0a270)) = box27031_12_gram205_run0 := by decide +kernel

private theorem box27031_12_gram205_run : box27031_12_gram204_left.bind (run row27031Orientation.signs 5 0x42312130429732a0a270) = box27031_12_gram205_run0 :=
  box27031_12_gram205_run0_eq

private def box27031_12_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram205_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram205_left : Option (Grid 12) := box27031_12_gram205_leftRows.map Grid.ofRows
private theorem box27031_12_gram205_left_eq : splitChild? row27031Orientation.signs box27031_12_gram205_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram205_left := by decide +kernel

private def box27031_12_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram205_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram205_right : Option (Grid 12) := box27031_12_gram205_rightRows.map Grid.ofRows
private theorem box27031_12_gram205_right_eq : splitChild? row27031Orientation.signs box27031_12_gram205_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram205_right := by decide +kernel

private def box27031_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram205_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140))).map Grid.toRows)
private def box27031_12_gram206_run0 : Option (Grid 12) := box27031_12_gram206_run0Rows.map Grid.ofRows
private theorem box27031_12_gram206_run0_eq : (box27031_12_gram205_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140)) = box27031_12_gram206_run0 := by decide +kernel

private theorem box27031_12_gram206_run : box27031_12_gram205_left.bind (run row27031Orientation.signs 11 0x90439372907292a1a971907193419174719473407140) = box27031_12_gram206_run0 :=
  box27031_12_gram206_run0_eq

def box27031_12_gram206 : Tree 12 := .close 11 0x90439372907292a1a971907193419174719473407140
private theorem box27031_12_gram206_checked : box27031_12_gram206.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram205_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram206_run (by decide +kernel)

private def box27031_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram205_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_12_gram207_run0 : Option (Grid 12) := box27031_12_gram207_run0Rows.map Grid.ofRows
private theorem box27031_12_gram207_run0_eq : (box27031_12_gram205_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_12_gram207_run0 := by decide +kernel

private theorem box27031_12_gram207_run : box27031_12_gram205_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_12_gram207_run0 :=
  box27031_12_gram207_run0_eq

def box27031_12_gram207 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_12_gram207_checked : box27031_12_gram207.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram205_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram207_run (by decide +kernel)

def box27031_12_gram205 : Tree 12 := .split 5 0x42312130429732a0a270 4 7 (-185840251373118) box27031_12_gram206 box27031_12_gram207
private theorem box27031_12_gram205_checked : box27031_12_gram205.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram204_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram205_run box27031_12_gram205_left_eq box27031_12_gram205_right_eq box27031_12_gram206_checked box27031_12_gram207_checked

private def box27031_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram204_right.bind (run row27031Orientation.signs 32 0x21402130321042979243214393723240429792a44231a4902130429792a4907292a1a97190719341423132a0a430a13071302130a3204297917492a1a97132a0a370a270734071407320))).map Grid.toRows)
private def box27031_12_gram208_run0 : Option (Grid 12) := box27031_12_gram208_run0Rows.map Grid.ofRows
private theorem box27031_12_gram208_run0_eq : (box27031_12_gram204_right.bind (run row27031Orientation.signs 32 0x21402130321042979243214393723240429792a44231a4902130429792a4907292a1a97190719341423132a0a430a13071302130a3204297917492a1a97132a0a370a270734071407320)) = box27031_12_gram208_run0 := by decide +kernel

private def box27031_12_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram208_run0.bind (run row27031Orientation.signs 5 0x21402130321042979243))).map Grid.toRows)
private def box27031_12_gram208_run32 : Option (Grid 12) := box27031_12_gram208_run32Rows.map Grid.ofRows
private theorem box27031_12_gram208_run32_eq : (box27031_12_gram208_run0.bind (run row27031Orientation.signs 5 0x21402130321042979243)) = box27031_12_gram208_run32 := by decide +kernel

private theorem box27031_12_gram208_run : box27031_12_gram204_right.bind (run row27031Orientation.signs 37 0x21402130321042979243214393723240429792a44231a4902130429792a4907292a1a97190719341423132a0a430a13071302130a3204297917492a1a97132a0a370a270734071407320) = box27031_12_gram208_run32 :=
  run_from_eq row27031Orientation.signs 32 5 0x21402130321042979243214393723240429792a44231a4902130429792a4907292a1a97190719341423132a0a430a13071302130a3204297917492a1a97132a0a370a270734071407320 box27031_12_gram208_run0_eq (box27031_12_gram208_run32_eq)

def box27031_12_gram208 : Tree 12 := .close 37 0x21402130321042979243214393723240429792a44231a4902130429792a4907292a1a97190719341423132a0a430a13071302130a3204297917492a1a97132a0a370a270734071407320
private theorem box27031_12_gram208_checked : box27031_12_gram208.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram204_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram208_run (by decide +kernel)

def box27031_12_gram204 : Tree 12 := .split 5 0x213032a0a270a340a130 0 7 (140339654262071) box27031_12_gram205 box27031_12_gram208
private theorem box27031_12_gram204_checked : box27031_12_gram204.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram203_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram204_run box27031_12_gram204_left_eq box27031_12_gram204_right_eq box27031_12_gram205_checked box27031_12_gram208_checked

private def box27031_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram203_right.bind (run row27031Orientation.signs 2 0xa340a130))).map Grid.toRows)
private def box27031_12_gram209_run0 : Option (Grid 12) := box27031_12_gram209_run0Rows.map Grid.ofRows
private theorem box27031_12_gram209_run0_eq : (box27031_12_gram203_right.bind (run row27031Orientation.signs 2 0xa340a130)) = box27031_12_gram209_run0 := by decide +kernel

private theorem box27031_12_gram209_run : box27031_12_gram203_right.bind (run row27031Orientation.signs 2 0xa340a130) = box27031_12_gram209_run0 :=
  box27031_12_gram209_run0_eq

private def box27031_12_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram209_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram209_left : Option (Grid 12) := box27031_12_gram209_leftRows.map Grid.ofRows
private theorem box27031_12_gram209_left_eq : splitChild? row27031Orientation.signs box27031_12_gram209_run0 0 0 0 7 (140339654262071) false = box27031_12_gram209_left := by decide +kernel

private def box27031_12_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram209_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram209_right : Option (Grid 12) := box27031_12_gram209_rightRows.map Grid.ofRows
private theorem box27031_12_gram209_right_eq : splitChild? row27031Orientation.signs box27031_12_gram209_run0 0 0 0 7 (140339654262071) true = box27031_12_gram209_right := by decide +kernel

private def box27031_12_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram209_left.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_12_gram210_run0 : Option (Grid 12) := box27031_12_gram210_run0Rows.map Grid.ofRows
private theorem box27031_12_gram210_run0_eq : (box27031_12_gram209_left.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_12_gram210_run0 := by decide +kernel

private theorem box27031_12_gram210_run : box27031_12_gram209_left.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_12_gram210_run0 :=
  box27031_12_gram210_run0_eq

private def box27031_12_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram210_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram210_left : Option (Grid 12) := box27031_12_gram210_leftRows.map Grid.ofRows
private theorem box27031_12_gram210_left_eq : splitChild? row27031Orientation.signs box27031_12_gram210_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram210_left := by decide +kernel

private def box27031_12_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram210_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram210_right : Option (Grid 12) := box27031_12_gram210_rightRows.map Grid.ofRows
private theorem box27031_12_gram210_right_eq : splitChild? row27031Orientation.signs box27031_12_gram210_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram210_right := by decide +kernel

private def box27031_12_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram210_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140))).map Grid.toRows)
private def box27031_12_gram211_run0 : Option (Grid 12) := box27031_12_gram211_run0Rows.map Grid.ofRows
private theorem box27031_12_gram211_run0_eq : (box27031_12_gram210_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140)) = box27031_12_gram211_run0 := by decide +kernel

private theorem box27031_12_gram211_run : box27031_12_gram210_left.bind (run row27031Orientation.signs 12 0x90439372907292a1a97190719341a1309174719473407140) = box27031_12_gram211_run0 :=
  box27031_12_gram211_run0_eq

def box27031_12_gram211 : Tree 12 := .close 12 0x90439372907292a1a97190719341a1309174719473407140
private theorem box27031_12_gram211_checked : box27031_12_gram211.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram210_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram211_run (by decide +kernel)

private def box27031_12_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram210_right.bind (run row27031Orientation.signs 9 0x93109074907292a1a9719071934191747140))).map Grid.toRows)
private def box27031_12_gram212_run0 : Option (Grid 12) := box27031_12_gram212_run0Rows.map Grid.ofRows
private theorem box27031_12_gram212_run0_eq : (box27031_12_gram210_right.bind (run row27031Orientation.signs 9 0x93109074907292a1a9719071934191747140)) = box27031_12_gram212_run0 := by decide +kernel

private theorem box27031_12_gram212_run : box27031_12_gram210_right.bind (run row27031Orientation.signs 9 0x93109074907292a1a9719071934191747140) = box27031_12_gram212_run0 :=
  box27031_12_gram212_run0_eq

def box27031_12_gram212 : Tree 12 := .close 9 0x93109074907292a1a9719071934191747140
private theorem box27031_12_gram212_checked : box27031_12_gram212.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram210_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram212_run (by decide +kernel)

def box27031_12_gram210 : Tree 12 := .split 3 0x213032a0a270 4 7 (-185840251373118) box27031_12_gram211 box27031_12_gram212
private theorem box27031_12_gram210_checked : box27031_12_gram210.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram209_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram210_run box27031_12_gram210_left_eq box27031_12_gram210_right_eq box27031_12_gram211_checked box27031_12_gram212_checked

private def box27031_12_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram209_right.bind (run row27031Orientation.signs 5 0x213032a0a27073407320))).map Grid.toRows)
private def box27031_12_gram213_run0 : Option (Grid 12) := box27031_12_gram213_run0Rows.map Grid.ofRows
private theorem box27031_12_gram213_run0_eq : (box27031_12_gram209_right.bind (run row27031Orientation.signs 5 0x213032a0a27073407320)) = box27031_12_gram213_run0 := by decide +kernel

private theorem box27031_12_gram213_run : box27031_12_gram209_right.bind (run row27031Orientation.signs 5 0x213032a0a27073407320) = box27031_12_gram213_run0 :=
  box27031_12_gram213_run0_eq

private def box27031_12_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram213_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram213_left : Option (Grid 12) := box27031_12_gram213_leftRows.map Grid.ofRows
private theorem box27031_12_gram213_left_eq : splitChild? row27031Orientation.signs box27031_12_gram213_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram213_left := by decide +kernel

private def box27031_12_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram213_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram213_right : Option (Grid 12) := box27031_12_gram213_rightRows.map Grid.ofRows
private theorem box27031_12_gram213_right_eq : splitChild? row27031Orientation.signs box27031_12_gram213_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram213_right := by decide +kernel

private def box27031_12_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram213_left.bind (run row27031Orientation.signs 2 0x72107194))).map Grid.toRows)
private def box27031_12_gram214_run0 : Option (Grid 12) := box27031_12_gram214_run0Rows.map Grid.ofRows
private theorem box27031_12_gram214_run0_eq : (box27031_12_gram213_left.bind (run row27031Orientation.signs 2 0x72107194)) = box27031_12_gram214_run0 := by decide +kernel

private theorem box27031_12_gram214_run : box27031_12_gram213_left.bind (run row27031Orientation.signs 2 0x72107194) = box27031_12_gram214_run0 :=
  box27031_12_gram214_run0_eq

def box27031_12_gram214 : Tree 12 := .close 2 0x72107194
private theorem box27031_12_gram214_checked : box27031_12_gram214.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram213_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram214_run (by decide +kernel)

private def box27031_12_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram213_right.bind (run row27031Orientation.signs 12 0x4210429721979143937292a1a97193414231429791747140))).map Grid.toRows)
private def box27031_12_gram215_run0 : Option (Grid 12) := box27031_12_gram215_run0Rows.map Grid.ofRows
private theorem box27031_12_gram215_run0_eq : (box27031_12_gram213_right.bind (run row27031Orientation.signs 12 0x4210429721979143937292a1a97193414231429791747140)) = box27031_12_gram215_run0 := by decide +kernel

private theorem box27031_12_gram215_run : box27031_12_gram213_right.bind (run row27031Orientation.signs 12 0x4210429721979143937292a1a97193414231429791747140) = box27031_12_gram215_run0 :=
  box27031_12_gram215_run0_eq

def box27031_12_gram215 : Tree 12 := .close 12 0x4210429721979143937292a1a97193414231429791747140
private theorem box27031_12_gram215_checked : box27031_12_gram215.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram213_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram215_run (by decide +kernel)

def box27031_12_gram213 : Tree 12 := .split 5 0x213032a0a27073407320 4 7 (-185840251373118) box27031_12_gram214 box27031_12_gram215
private theorem box27031_12_gram213_checked : box27031_12_gram213.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram209_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram213_run box27031_12_gram213_left_eq box27031_12_gram213_right_eq box27031_12_gram214_checked box27031_12_gram215_checked

def box27031_12_gram209 : Tree 12 := .split 2 0xa340a130 0 7 (140339654262071) box27031_12_gram210 box27031_12_gram213
private theorem box27031_12_gram209_checked : box27031_12_gram209.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram203_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram209_run box27031_12_gram209_left_eq box27031_12_gram209_right_eq box27031_12_gram210_checked box27031_12_gram213_checked

def box27031_12_gram203 : Tree 12 := .split 4 0x9174a49771947140 0 10 (-91896260770224) box27031_12_gram204 box27031_12_gram209
private theorem box27031_12_gram203_checked : box27031_12_gram203.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram202_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram203_run box27031_12_gram203_left_eq box27031_12_gram203_right_eq box27031_12_gram204_checked box27031_12_gram209_checked

private theorem box27031_12_gram216_run : box27031_12_gram202_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram202_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram202_right

private def box27031_12_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram202_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram216_left : Option (Grid 12) := box27031_12_gram216_leftRows.map Grid.ofRows
private theorem box27031_12_gram216_left_eq : splitChild? row27031Orientation.signs box27031_12_gram202_right 0 0 0 10 (-91896260770224) false = box27031_12_gram216_left := by decide +kernel

private def box27031_12_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram202_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram216_right : Option (Grid 12) := box27031_12_gram216_rightRows.map Grid.ofRows
private theorem box27031_12_gram216_right_eq : splitChild? row27031Orientation.signs box27031_12_gram202_right 0 0 0 10 (-91896260770224) true = box27031_12_gram216_right := by decide +kernel

private def box27031_12_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram216_left.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a130a310))).map Grid.toRows)
private def box27031_12_gram217_run0 : Option (Grid 12) := box27031_12_gram217_run0Rows.map Grid.ofRows
private theorem box27031_12_gram217_run0_eq : (box27031_12_gram216_left.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a130a310)) = box27031_12_gram217_run0 := by decide +kernel

private theorem box27031_12_gram217_run : box27031_12_gram216_left.bind (run row27031Orientation.signs 7 0x42314230213032a0a270a130a310) = box27031_12_gram217_run0 :=
  box27031_12_gram217_run0_eq

private def box27031_12_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram217_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram217_left : Option (Grid 12) := box27031_12_gram217_leftRows.map Grid.ofRows
private theorem box27031_12_gram217_left_eq : splitChild? row27031Orientation.signs box27031_12_gram217_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram217_left := by decide +kernel

private def box27031_12_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram217_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram217_right : Option (Grid 12) := box27031_12_gram217_rightRows.map Grid.ofRows
private theorem box27031_12_gram217_right_eq : splitChild? row27031Orientation.signs box27031_12_gram217_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram217_right := by decide +kernel

private def box27031_12_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram217_left.bind (run row27031Orientation.signs 18 0x432132402140429792a09031907292a1a971934190412130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_12_gram218_run0 : Option (Grid 12) := box27031_12_gram218_run0Rows.map Grid.ofRows
private theorem box27031_12_gram218_run0_eq : (box27031_12_gram217_left.bind (run row27031Orientation.signs 18 0x432132402140429792a09031907292a1a971934190412130917432a0a340a49771947140)) = box27031_12_gram218_run0 := by decide +kernel

private theorem box27031_12_gram218_run : box27031_12_gram217_left.bind (run row27031Orientation.signs 18 0x432132402140429792a09031907292a1a971934190412130917432a0a340a49771947140) = box27031_12_gram218_run0 :=
  box27031_12_gram218_run0_eq

def box27031_12_gram218 : Tree 12 := .close 18 0x432132402140429792a09031907292a1a971934190412130917432a0a340a49771947140
private theorem box27031_12_gram218_checked : box27031_12_gram218.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram217_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram218_run (by decide +kernel)

private def box27031_12_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram217_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_12_gram219_run0 : Option (Grid 12) := box27031_12_gram219_run0Rows.map Grid.ofRows
private theorem box27031_12_gram219_run0_eq : (box27031_12_gram217_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_12_gram219_run0 := by decide +kernel

private theorem box27031_12_gram219_run : box27031_12_gram217_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_12_gram219_run0 :=
  box27031_12_gram219_run0_eq

private def box27031_12_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram219_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram219_left : Option (Grid 12) := box27031_12_gram219_leftRows.map Grid.ofRows
private theorem box27031_12_gram219_left_eq : splitChild? row27031Orientation.signs box27031_12_gram219_run0 0 0 0 7 (140339654262071) false = box27031_12_gram219_left := by decide +kernel

private def box27031_12_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram219_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram219_right : Option (Grid 12) := box27031_12_gram219_rightRows.map Grid.ofRows
private theorem box27031_12_gram219_right_eq : splitChild? row27031Orientation.signs box27031_12_gram219_run0 0 0 0 7 (140339654262071) true = box27031_12_gram219_right := by decide +kernel

private def box27031_12_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram219_left.bind (run row27031Orientation.signs 10 0x40a990a49074907292a1a971a4719071a2707140))).map Grid.toRows)
private def box27031_12_gram220_run0 : Option (Grid 12) := box27031_12_gram220_run0Rows.map Grid.ofRows
private theorem box27031_12_gram220_run0_eq : (box27031_12_gram219_left.bind (run row27031Orientation.signs 10 0x40a990a49074907292a1a971a4719071a2707140)) = box27031_12_gram220_run0 := by decide +kernel

private theorem box27031_12_gram220_run : box27031_12_gram219_left.bind (run row27031Orientation.signs 10 0x40a990a49074907292a1a971a4719071a2707140) = box27031_12_gram220_run0 :=
  box27031_12_gram220_run0_eq

def box27031_12_gram220 : Tree 12 := .close 10 0x40a990a49074907292a1a971a4719071a2707140
private theorem box27031_12_gram220_checked : box27031_12_gram220.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram219_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram220_run (by decide +kernel)

private def box27031_12_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram219_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140))).map Grid.toRows)
private def box27031_12_gram221_run0 : Option (Grid 12) := box27031_12_gram221_run0Rows.map Grid.ofRows
private theorem box27031_12_gram221_run0_eq : (box27031_12_gram219_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140)) = box27031_12_gram221_run0 := by decide +kernel

private theorem box27031_12_gram221_run : box27031_12_gram219_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971a27042707140) = box27031_12_gram221_run0 :=
  box27031_12_gram221_run0_eq

def box27031_12_gram221 : Tree 12 := .close 7 0x7420429792a1a971a27042707140
private theorem box27031_12_gram221_checked : box27031_12_gram221.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram219_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram221_run (by decide +kernel)

def box27031_12_gram219 : Tree 12 := .split 2 0x91747140 0 7 (140339654262071) box27031_12_gram220 box27031_12_gram221
private theorem box27031_12_gram219_checked : box27031_12_gram219.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram217_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram219_run box27031_12_gram219_left_eq box27031_12_gram219_right_eq box27031_12_gram220_checked box27031_12_gram221_checked

def box27031_12_gram217 : Tree 12 := .split 7 0x42314230213032a0a270a130a310 4 7 (-140339654262072) box27031_12_gram218 box27031_12_gram219
private theorem box27031_12_gram217_checked : box27031_12_gram217.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram216_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram217_run box27031_12_gram217_left_eq box27031_12_gram217_right_eq box27031_12_gram218_checked box27031_12_gram219_checked

private def box27031_12_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram216_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130))).map Grid.toRows)
private def box27031_12_gram222_run0 : Option (Grid 12) := box27031_12_gram222_run0Rows.map Grid.ofRows
private theorem box27031_12_gram222_run0_eq : (box27031_12_gram216_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130)) = box27031_12_gram222_run0 := by decide +kernel

private theorem box27031_12_gram222_run : box27031_12_gram216_right.bind (run row27031Orientation.signs 8 0x42a04230213032a0a270a340a430a130) = box27031_12_gram222_run0 :=
  box27031_12_gram222_run0_eq

private def box27031_12_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram222_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram222_left : Option (Grid 12) := box27031_12_gram222_leftRows.map Grid.ofRows
private theorem box27031_12_gram222_left_eq : splitChild? row27031Orientation.signs box27031_12_gram222_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram222_left := by decide +kernel

private def box27031_12_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram222_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram222_right : Option (Grid 12) := box27031_12_gram222_rightRows.map Grid.ofRows
private theorem box27031_12_gram222_right_eq : splitChild? row27031Orientation.signs box27031_12_gram222_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram222_right := by decide +kernel

private def box27031_12_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram222_left.bind (run row27031Orientation.signs 13 0x907292319031a971934190412130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_12_gram223_run0 : Option (Grid 12) := box27031_12_gram223_run0Rows.map Grid.ofRows
private theorem box27031_12_gram223_run0_eq : (box27031_12_gram222_left.bind (run row27031Orientation.signs 13 0x907292319031a971934190412130917432a0a340a49771947140)) = box27031_12_gram223_run0 := by decide +kernel

private theorem box27031_12_gram223_run : box27031_12_gram222_left.bind (run row27031Orientation.signs 13 0x907292319031a971934190412130917432a0a340a49771947140) = box27031_12_gram223_run0 :=
  box27031_12_gram223_run0_eq

private def box27031_12_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram223_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram223_left : Option (Grid 12) := box27031_12_gram223_leftRows.map Grid.ofRows
private theorem box27031_12_gram223_left_eq : splitChild? row27031Orientation.signs box27031_12_gram223_run0 0 0 0 7 (140339654262071) false = box27031_12_gram223_left := by decide +kernel

private def box27031_12_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram223_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram223_right : Option (Grid 12) := box27031_12_gram223_rightRows.map Grid.ofRows
private theorem box27031_12_gram223_right_eq : splitChild? row27031Orientation.signs box27031_12_gram223_run0 0 0 0 7 (140339654262071) true = box27031_12_gram223_right := by decide +kernel

private def box27031_12_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram223_left.bind (run row27031Orientation.signs 4 0x9074907292a0a270))).map Grid.toRows)
private def box27031_12_gram224_run0 : Option (Grid 12) := box27031_12_gram224_run0Rows.map Grid.ofRows
private theorem box27031_12_gram224_run0_eq : (box27031_12_gram223_left.bind (run row27031Orientation.signs 4 0x9074907292a0a270)) = box27031_12_gram224_run0 := by decide +kernel

private theorem box27031_12_gram224_run : box27031_12_gram223_left.bind (run row27031Orientation.signs 4 0x9074907292a0a270) = box27031_12_gram224_run0 :=
  box27031_12_gram224_run0_eq

def box27031_12_gram224 : Tree 12 := .close 4 0x9074907292a0a270
private theorem box27031_12_gram224_checked : box27031_12_gram224.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram223_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram224_run (by decide +kernel)

private def box27031_12_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram223_right.bind (run row27031Orientation.signs 5 0x7240429792a0a2704270))).map Grid.toRows)
private def box27031_12_gram225_run0 : Option (Grid 12) := box27031_12_gram225_run0Rows.map Grid.ofRows
private theorem box27031_12_gram225_run0_eq : (box27031_12_gram223_right.bind (run row27031Orientation.signs 5 0x7240429792a0a2704270)) = box27031_12_gram225_run0 := by decide +kernel

private theorem box27031_12_gram225_run : box27031_12_gram223_right.bind (run row27031Orientation.signs 5 0x7240429792a0a2704270) = box27031_12_gram225_run0 :=
  box27031_12_gram225_run0_eq

def box27031_12_gram225 : Tree 12 := .close 5 0x7240429792a0a2704270
private theorem box27031_12_gram225_checked : box27031_12_gram225.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram223_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram225_run (by decide +kernel)

def box27031_12_gram223 : Tree 12 := .split 13 0x907292319031a971934190412130917432a0a340a49771947140 0 7 (140339654262071) box27031_12_gram224 box27031_12_gram225
private theorem box27031_12_gram223_checked : box27031_12_gram223.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram222_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram223_run box27031_12_gram223_left_eq box27031_12_gram223_right_eq box27031_12_gram224_checked box27031_12_gram225_checked

private def box27031_12_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram222_right.bind (run row27031Orientation.signs 2 0x91747140))).map Grid.toRows)
private def box27031_12_gram226_run0 : Option (Grid 12) := box27031_12_gram226_run0Rows.map Grid.ofRows
private theorem box27031_12_gram226_run0_eq : (box27031_12_gram222_right.bind (run row27031Orientation.signs 2 0x91747140)) = box27031_12_gram226_run0 := by decide +kernel

private theorem box27031_12_gram226_run : box27031_12_gram222_right.bind (run row27031Orientation.signs 2 0x91747140) = box27031_12_gram226_run0 :=
  box27031_12_gram226_run0_eq

private def box27031_12_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram226_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram226_left : Option (Grid 12) := box27031_12_gram226_leftRows.map Grid.ofRows
private theorem box27031_12_gram226_left_eq : splitChild? row27031Orientation.signs box27031_12_gram226_run0 0 0 0 7 (140339654262071) false = box27031_12_gram226_left := by decide +kernel

private def box27031_12_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram226_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram226_right : Option (Grid 12) := box27031_12_gram226_rightRows.map Grid.ofRows
private theorem box27031_12_gram226_right_eq : splitChild? row27031Orientation.signs box27031_12_gram226_run0 0 0 0 7 (140339654262071) true = box27031_12_gram226_right := by decide +kernel

private def box27031_12_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram226_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram227_run0 : Option (Grid 12) := box27031_12_gram227_run0Rows.map Grid.ofRows
private theorem box27031_12_gram227_run0_eq : (box27031_12_gram226_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram227_run0 := by decide +kernel

private theorem box27031_12_gram227_run : box27031_12_gram226_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram227_run0 :=
  box27031_12_gram227_run0_eq

def box27031_12_gram227 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram227_checked : box27031_12_gram227.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram226_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram227_run (by decide +kernel)

private def box27031_12_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram226_right.bind (run row27031Orientation.signs 16 0x927492a1a97142a0a470a430a1304297917492a1a971a370a270734071407320))).map Grid.toRows)
private def box27031_12_gram228_run0 : Option (Grid 12) := box27031_12_gram228_run0Rows.map Grid.ofRows
private theorem box27031_12_gram228_run0_eq : (box27031_12_gram226_right.bind (run row27031Orientation.signs 16 0x927492a1a97142a0a470a430a1304297917492a1a971a370a270734071407320)) = box27031_12_gram228_run0 := by decide +kernel

private theorem box27031_12_gram228_run : box27031_12_gram226_right.bind (run row27031Orientation.signs 16 0x927492a1a97142a0a470a430a1304297917492a1a971a370a270734071407320) = box27031_12_gram228_run0 :=
  box27031_12_gram228_run0_eq

def box27031_12_gram228 : Tree 12 := .close 16 0x927492a1a97142a0a470a430a1304297917492a1a971a370a270734071407320
private theorem box27031_12_gram228_checked : box27031_12_gram228.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram226_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram228_run (by decide +kernel)

def box27031_12_gram226 : Tree 12 := .split 2 0x91747140 0 7 (140339654262071) box27031_12_gram227 box27031_12_gram228
private theorem box27031_12_gram226_checked : box27031_12_gram226.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram222_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram226_run box27031_12_gram226_left_eq box27031_12_gram226_right_eq box27031_12_gram227_checked box27031_12_gram228_checked

def box27031_12_gram222 : Tree 12 := .split 8 0x42a04230213032a0a270a340a430a130 4 7 (-140339654262072) box27031_12_gram223 box27031_12_gram226
private theorem box27031_12_gram222_checked : box27031_12_gram222.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram216_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram222_run box27031_12_gram222_left_eq box27031_12_gram222_right_eq box27031_12_gram223_checked box27031_12_gram226_checked

def box27031_12_gram216 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram217 box27031_12_gram222
private theorem box27031_12_gram216_checked : box27031_12_gram216.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram202_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram216_run box27031_12_gram216_left_eq box27031_12_gram216_right_eq box27031_12_gram217_checked box27031_12_gram222_checked

def box27031_12_gram202 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram203 box27031_12_gram216
private theorem box27031_12_gram202_checked : box27031_12_gram202.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram201_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram202_run box27031_12_gram202_left_eq box27031_12_gram202_right_eq box27031_12_gram203_checked box27031_12_gram216_checked

private def box27031_12_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram201_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram229_run0 : Option (Grid 12) := box27031_12_gram229_run0Rows.map Grid.ofRows
private theorem box27031_12_gram229_run0_eq : (box27031_12_gram201_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram229_run0 := by decide +kernel

private theorem box27031_12_gram229_run : box27031_12_gram201_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram229_run0 :=
  box27031_12_gram229_run0_eq

private def box27031_12_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram229_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram229_left : Option (Grid 12) := box27031_12_gram229_leftRows.map Grid.ofRows
private theorem box27031_12_gram229_left_eq : splitChild? row27031Orientation.signs box27031_12_gram229_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram229_left := by decide +kernel

private def box27031_12_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram229_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram229_right : Option (Grid 12) := box27031_12_gram229_rightRows.map Grid.ofRows
private theorem box27031_12_gram229_right_eq : splitChild? row27031Orientation.signs box27031_12_gram229_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram229_right := by decide +kernel

private def box27031_12_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram229_left.bind (run row27031Orientation.signs 1 0x3074))).map Grid.toRows)
private def box27031_12_gram230_run0 : Option (Grid 12) := box27031_12_gram230_run0Rows.map Grid.ofRows
private theorem box27031_12_gram230_run0_eq : (box27031_12_gram229_left.bind (run row27031Orientation.signs 1 0x3074)) = box27031_12_gram230_run0 := by decide +kernel

private theorem box27031_12_gram230_run : box27031_12_gram229_left.bind (run row27031Orientation.signs 1 0x3074) = box27031_12_gram230_run0 :=
  box27031_12_gram230_run0_eq

def box27031_12_gram230 : Tree 12 := .close 1 0x3074
private theorem box27031_12_gram230_checked : box27031_12_gram230.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram229_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram230_run (by decide +kernel)

private theorem box27031_12_gram231_run : box27031_12_gram229_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram229_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram229_right

private def box27031_12_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram229_right 0 0 0 10 (-91896260770224) false).map Grid.toRows)
private def box27031_12_gram231_left : Option (Grid 12) := box27031_12_gram231_leftRows.map Grid.ofRows
private theorem box27031_12_gram231_left_eq : splitChild? row27031Orientation.signs box27031_12_gram229_right 0 0 0 10 (-91896260770224) false = box27031_12_gram231_left := by decide +kernel

private def box27031_12_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram229_right 0 0 0 10 (-91896260770224) true).map Grid.toRows)
private def box27031_12_gram231_right : Option (Grid 12) := box27031_12_gram231_rightRows.map Grid.ofRows
private theorem box27031_12_gram231_right_eq : splitChild? row27031Orientation.signs box27031_12_gram229_right 0 0 0 10 (-91896260770224) true = box27031_12_gram231_right := by decide +kernel

private def box27031_12_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram231_left.bind (run row27031Orientation.signs 3 0x427332a0a270))).map Grid.toRows)
private def box27031_12_gram232_run0 : Option (Grid 12) := box27031_12_gram232_run0Rows.map Grid.ofRows
private theorem box27031_12_gram232_run0_eq : (box27031_12_gram231_left.bind (run row27031Orientation.signs 3 0x427332a0a270)) = box27031_12_gram232_run0 := by decide +kernel

private theorem box27031_12_gram232_run : box27031_12_gram231_left.bind (run row27031Orientation.signs 3 0x427332a0a270) = box27031_12_gram232_run0 :=
  box27031_12_gram232_run0_eq

private def box27031_12_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram232_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram232_left : Option (Grid 12) := box27031_12_gram232_leftRows.map Grid.ofRows
private theorem box27031_12_gram232_left_eq : splitChild? row27031Orientation.signs box27031_12_gram232_run0 0 0 0 7 (185840251373117) false = box27031_12_gram232_left := by decide +kernel

private def box27031_12_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram232_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram232_right : Option (Grid 12) := box27031_12_gram232_rightRows.map Grid.ofRows
private theorem box27031_12_gram232_right_eq : splitChild? row27031Orientation.signs box27031_12_gram232_run0 0 0 0 7 (185840251373117) true = box27031_12_gram232_right := by decide +kernel

private def box27031_12_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram232_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270))).map Grid.toRows)
private def box27031_12_gram233_run0 : Option (Grid 12) := box27031_12_gram233_run0Rows.map Grid.ofRows
private theorem box27031_12_gram233_run0_eq : (box27031_12_gram232_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270)) = box27031_12_gram233_run0 := by decide +kernel

private theorem box27031_12_gram233_run : box27031_12_gram232_left.bind (run row27031Orientation.signs 7 0x213042a032a0a430a130a320a270) = box27031_12_gram233_run0 :=
  box27031_12_gram233_run0_eq

private def box27031_12_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram233_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram233_left : Option (Grid 12) := box27031_12_gram233_leftRows.map Grid.ofRows
private theorem box27031_12_gram233_left_eq : splitChild? row27031Orientation.signs box27031_12_gram233_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram233_left := by decide +kernel

private def box27031_12_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram233_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram233_right : Option (Grid 12) := box27031_12_gram233_rightRows.map Grid.ofRows
private theorem box27031_12_gram233_right_eq : splitChild? row27031Orientation.signs box27031_12_gram233_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram233_right := by decide +kernel

private def box27031_12_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram233_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140))).map Grid.toRows)
private def box27031_12_gram234_run0 : Option (Grid 12) := box27031_12_gram234_run0Rows.map Grid.ofRows
private theorem box27031_12_gram234_run0_eq : (box27031_12_gram233_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140)) = box27031_12_gram234_run0 := by decide +kernel

private theorem box27031_12_gram234_run : box27031_12_gram233_left.bind (run row27031Orientation.signs 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140) = box27031_12_gram234_run0 :=
  box27031_12_gram234_run0_eq

def box27031_12_gram234 : Tree 12 := .close 17 0x42104297214392a132a0a3402130a4204297917492a1a97132a0a340719491747140
private theorem box27031_12_gram234_checked : box27031_12_gram234.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram233_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram234_run (by decide +kernel)

private def box27031_12_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram233_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140))).map Grid.toRows)
private def box27031_12_gram235_run0 : Option (Grid 12) := box27031_12_gram235_run0Rows.map Grid.ofRows
private theorem box27031_12_gram235_run0_eq : (box27031_12_gram233_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140)) = box27031_12_gram235_run0 := by decide +kernel

private theorem box27031_12_gram235_run : box27031_12_gram233_right.bind (run row27031Orientation.signs 6 0x429792a1a971917442707140) = box27031_12_gram235_run0 :=
  box27031_12_gram235_run0_eq

def box27031_12_gram235 : Tree 12 := .close 6 0x429792a1a971917442707140
private theorem box27031_12_gram235_checked : box27031_12_gram235.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram233_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram235_run (by decide +kernel)

def box27031_12_gram233 : Tree 12 := .split 7 0x213042a032a0a430a130a320a270 4 7 (-140339654262072) box27031_12_gram234 box27031_12_gram235
private theorem box27031_12_gram233_checked : box27031_12_gram233.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram232_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram233_run box27031_12_gram233_left_eq box27031_12_gram233_right_eq box27031_12_gram234_checked box27031_12_gram235_checked

private def box27031_12_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram232_right.bind (run row27031Orientation.signs 4 0x2130327073407320))).map Grid.toRows)
private def box27031_12_gram236_run0 : Option (Grid 12) := box27031_12_gram236_run0Rows.map Grid.ofRows
private theorem box27031_12_gram236_run0_eq : (box27031_12_gram232_right.bind (run row27031Orientation.signs 4 0x2130327073407320)) = box27031_12_gram236_run0 := by decide +kernel

private theorem box27031_12_gram236_run : box27031_12_gram232_right.bind (run row27031Orientation.signs 4 0x2130327073407320) = box27031_12_gram236_run0 :=
  box27031_12_gram236_run0_eq

private def box27031_12_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram236_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram236_left : Option (Grid 12) := box27031_12_gram236_leftRows.map Grid.ofRows
private theorem box27031_12_gram236_left_eq : splitChild? row27031Orientation.signs box27031_12_gram236_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram236_left := by decide +kernel

private def box27031_12_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram236_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram236_right : Option (Grid 12) := box27031_12_gram236_rightRows.map Grid.ofRows
private theorem box27031_12_gram236_right_eq : splitChild? row27031Orientation.signs box27031_12_gram236_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram236_right := by decide +kernel

private def box27031_12_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram236_left.bind (run row27031Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27031_12_gram237_run0 : Option (Grid 12) := box27031_12_gram237_run0Rows.map Grid.ofRows
private theorem box27031_12_gram237_run0_eq : (box27031_12_gram236_left.bind (run row27031Orientation.signs 1 0x7043)) = box27031_12_gram237_run0 := by decide +kernel

private theorem box27031_12_gram237_run : box27031_12_gram236_left.bind (run row27031Orientation.signs 1 0x7043) = box27031_12_gram237_run0 :=
  box27031_12_gram237_run0_eq

def box27031_12_gram237 : Tree 12 := .close 1 0x7043
private theorem box27031_12_gram237_checked : box27031_12_gram237.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram236_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram237_run (by decide +kernel)

private def box27031_12_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram236_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140))).map Grid.toRows)
private def box27031_12_gram238_run0 : Option (Grid 12) := box27031_12_gram238_run0Rows.map Grid.ofRows
private theorem box27031_12_gram238_run0_eq : (box27031_12_gram236_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140)) = box27031_12_gram238_run0 := by decide +kernel

private theorem box27031_12_gram238_run : box27031_12_gram236_right.bind (run row27031Orientation.signs 9 0x421042972197923142319374917421737140) = box27031_12_gram238_run0 :=
  box27031_12_gram238_run0_eq

def box27031_12_gram238 : Tree 12 := .close 9 0x421042972197923142319374917421737140
private theorem box27031_12_gram238_checked : box27031_12_gram238.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram236_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram238_run (by decide +kernel)

def box27031_12_gram236 : Tree 12 := .split 4 0x2130327073407320 4 7 (-140339654262072) box27031_12_gram237 box27031_12_gram238
private theorem box27031_12_gram236_checked : box27031_12_gram236.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram232_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram236_run box27031_12_gram236_left_eq box27031_12_gram236_right_eq box27031_12_gram237_checked box27031_12_gram238_checked

def box27031_12_gram232 : Tree 12 := .split 3 0x427332a0a270 0 7 (185840251373117) box27031_12_gram233 box27031_12_gram236
private theorem box27031_12_gram232_checked : box27031_12_gram232.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram231_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram232_run box27031_12_gram232_left_eq box27031_12_gram232_right_eq box27031_12_gram233_checked box27031_12_gram236_checked

private def box27031_12_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram231_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130))).map Grid.toRows)
private def box27031_12_gram239_run0 : Option (Grid 12) := box27031_12_gram239_run0Rows.map Grid.ofRows
private theorem box27031_12_gram239_run0_eq : (box27031_12_gram231_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130)) = box27031_12_gram239_run0 := by decide +kernel

private theorem box27031_12_gram239_run : box27031_12_gram231_right.bind (run row27031Orientation.signs 5 0x427332a0a270a340a130) = box27031_12_gram239_run0 :=
  box27031_12_gram239_run0_eq

private def box27031_12_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram239_run0 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram239_left : Option (Grid 12) := box27031_12_gram239_leftRows.map Grid.ofRows
private theorem box27031_12_gram239_left_eq : splitChild? row27031Orientation.signs box27031_12_gram239_run0 0 0 0 7 (185840251373117) false = box27031_12_gram239_left := by decide +kernel

private def box27031_12_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram239_run0 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram239_right : Option (Grid 12) := box27031_12_gram239_rightRows.map Grid.ofRows
private theorem box27031_12_gram239_right_eq : splitChild? row27031Orientation.signs box27031_12_gram239_run0 0 0 0 7 (185840251373117) true = box27031_12_gram239_right := by decide +kernel

private def box27031_12_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram239_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270))).map Grid.toRows)
private def box27031_12_gram240_run0 : Option (Grid 12) := box27031_12_gram240_run0Rows.map Grid.ofRows
private theorem box27031_12_gram240_run0_eq : (box27031_12_gram239_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270)) = box27031_12_gram240_run0 := by decide +kernel

private theorem box27031_12_gram240_run : box27031_12_gram239_left.bind (run row27031Orientation.signs 4 0x4231213032a0a270) = box27031_12_gram240_run0 :=
  box27031_12_gram240_run0_eq

private def box27031_12_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram240_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram240_left : Option (Grid 12) := box27031_12_gram240_leftRows.map Grid.ofRows
private theorem box27031_12_gram240_left_eq : splitChild? row27031Orientation.signs box27031_12_gram240_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram240_left := by decide +kernel

private def box27031_12_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram240_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram240_right : Option (Grid 12) := box27031_12_gram240_rightRows.map Grid.ofRows
private theorem box27031_12_gram240_right_eq : splitChild? row27031Orientation.signs box27031_12_gram240_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram240_right := by decide +kernel

private def box27031_12_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram240_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140))).map Grid.toRows)
private def box27031_12_gram241_run0 : Option (Grid 12) := box27031_12_gram241_run0Rows.map Grid.ofRows
private theorem box27031_12_gram241_run0_eq : (box27031_12_gram240_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140)) = box27031_12_gram241_run0 := by decide +kernel

private theorem box27031_12_gram241_run : box27031_12_gram240_left.bind (run row27031Orientation.signs 12 0x42104297219792a1a9712130917432a0a3407194a4707140) = box27031_12_gram241_run0 :=
  box27031_12_gram241_run0_eq

def box27031_12_gram241 : Tree 12 := .close 12 0x42104297219792a1a9712130917432a0a3407194a4707140
private theorem box27031_12_gram241_checked : box27031_12_gram241.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram240_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram241_run (by decide +kernel)

private def box27031_12_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram240_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140))).map Grid.toRows)
private def box27031_12_gram242_run0 : Option (Grid 12) := box27031_12_gram242_run0Rows.map Grid.ofRows
private theorem box27031_12_gram242_run0_eq : (box27031_12_gram240_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140)) = box27031_12_gram242_run0 := by decide +kernel

private theorem box27031_12_gram242_run : box27031_12_gram240_right.bind (run row27031Orientation.signs 7 0x7420429792a1a971917442707140) = box27031_12_gram242_run0 :=
  box27031_12_gram242_run0_eq

def box27031_12_gram242 : Tree 12 := .close 7 0x7420429792a1a971917442707140
private theorem box27031_12_gram242_checked : box27031_12_gram242.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram240_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram242_run (by decide +kernel)

def box27031_12_gram240 : Tree 12 := .split 4 0x4231213032a0a270 4 7 (-140339654262072) box27031_12_gram241 box27031_12_gram242
private theorem box27031_12_gram240_checked : box27031_12_gram240.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram239_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram240_run box27031_12_gram240_left_eq box27031_12_gram240_right_eq box27031_12_gram241_checked box27031_12_gram242_checked

private def box27031_12_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram239_right.bind (run row27031Orientation.signs 32 0x429792a4a974423132a0a3402140a4302130a420421042972143a3729231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320))).map Grid.toRows)
private def box27031_12_gram243_run0 : Option (Grid 12) := box27031_12_gram243_run0Rows.map Grid.ofRows
private theorem box27031_12_gram243_run0_eq : (box27031_12_gram239_right.bind (run row27031Orientation.signs 32 0x429792a4a974423132a0a3402140a4302130a420421042972143a3729231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320)) = box27031_12_gram243_run0 := by decide +kernel

private def box27031_12_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram243_run0.bind (run row27031Orientation.signs 3 0x429792a4a974))).map Grid.toRows)
private def box27031_12_gram243_run32 : Option (Grid 12) := box27031_12_gram243_run32Rows.map Grid.ofRows
private theorem box27031_12_gram243_run32_eq : (box27031_12_gram243_run0.bind (run row27031Orientation.signs 3 0x429792a4a974)) = box27031_12_gram243_run32 := by decide +kernel

private theorem box27031_12_gram243_run : box27031_12_gram239_right.bind (run row27031Orientation.signs 35 0x429792a4a974423132a0a3402140a4302130a420421042972143a3729231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320) = box27031_12_gram243_run32 :=
  run_from_eq row27031Orientation.signs 32 3 0x429792a4a974423132a0a3402140a4302130a420421042972143a3729231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320 box27031_12_gram243_run0_eq (box27031_12_gram243_run32_eq)

def box27031_12_gram243 : Tree 12 := .close 35 0x429792a4a974423132a0a3402140a4302130a420421042972143a3729231423132a0a340a4204297923121309174217332a0a270a34073407130937470a2a470a27073407320
private theorem box27031_12_gram243_checked : box27031_12_gram243.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram239_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram243_run (by decide +kernel)

def box27031_12_gram239 : Tree 12 := .split 5 0x427332a0a270a340a130 0 7 (185840251373117) box27031_12_gram240 box27031_12_gram243
private theorem box27031_12_gram239_checked : box27031_12_gram239.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram231_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram239_run box27031_12_gram239_left_eq box27031_12_gram239_right_eq box27031_12_gram240_checked box27031_12_gram243_checked

def box27031_12_gram231 : Tree 12 := .split 0 0x0 0 10 (-91896260770224) box27031_12_gram232 box27031_12_gram239
private theorem box27031_12_gram231_checked : box27031_12_gram231.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram229_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram231_run box27031_12_gram231_left_eq box27031_12_gram231_right_eq box27031_12_gram232_checked box27031_12_gram239_checked

def box27031_12_gram229 : Tree 12 := .split 1 0x7320 4 7 (-163089952817595) box27031_12_gram230 box27031_12_gram231
private theorem box27031_12_gram229_checked : box27031_12_gram229.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram201_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram229_run box27031_12_gram229_left_eq box27031_12_gram229_right_eq box27031_12_gram230_checked box27031_12_gram231_checked

def box27031_12_gram201 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27031_12_gram202 box27031_12_gram229
private theorem box27031_12_gram201_checked : box27031_12_gram201.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram200_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram201_run box27031_12_gram201_left_eq box27031_12_gram201_right_eq box27031_12_gram202_checked box27031_12_gram229_checked

private theorem box27031_12_gram244_run : box27031_12_gram200_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram200_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram200_right

private def box27031_12_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_right 0 0 0 7 (163089952817594) false).map Grid.toRows)
private def box27031_12_gram244_left : Option (Grid 12) := box27031_12_gram244_leftRows.map Grid.ofRows
private theorem box27031_12_gram244_left_eq : splitChild? row27031Orientation.signs box27031_12_gram200_right 0 0 0 7 (163089952817594) false = box27031_12_gram244_left := by decide +kernel

private def box27031_12_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram200_right 0 0 0 7 (163089952817594) true).map Grid.toRows)
private def box27031_12_gram244_right : Option (Grid 12) := box27031_12_gram244_rightRows.map Grid.ofRows
private theorem box27031_12_gram244_right_eq : splitChild? row27031Orientation.signs box27031_12_gram200_right 0 0 0 7 (163089952817594) true = box27031_12_gram244_right := by decide +kernel

private theorem box27031_12_gram245_run : box27031_12_gram244_left.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram244_left :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram244_left

private def box27031_12_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram244_left 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram245_left : Option (Grid 12) := box27031_12_gram245_leftRows.map Grid.ofRows
private theorem box27031_12_gram245_left_eq : splitChild? row27031Orientation.signs box27031_12_gram244_left 0 0 4 7 (-163089952817595) false = box27031_12_gram245_left := by decide +kernel

private def box27031_12_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram244_left 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram245_right : Option (Grid 12) := box27031_12_gram245_rightRows.map Grid.ofRows
private theorem box27031_12_gram245_right_eq : splitChild? row27031Orientation.signs box27031_12_gram244_left 0 0 4 7 (-163089952817595) true = box27031_12_gram245_right := by decide +kernel

private def box27031_12_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram245_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140))).map Grid.toRows)
private def box27031_12_gram246_run0 : Option (Grid 12) := box27031_12_gram246_run0Rows.map Grid.ofRows
private theorem box27031_12_gram246_run0_eq : (box27031_12_gram245_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140)) = box27031_12_gram246_run0 := by decide +kernel

private theorem box27031_12_gram246_run : box27031_12_gram245_left.bind (run row27031Orientation.signs 5 0x917442a7a49771947140) = box27031_12_gram246_run0 :=
  box27031_12_gram246_run0_eq

private def box27031_12_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram246_run0 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram246_left : Option (Grid 12) := box27031_12_gram246_leftRows.map Grid.ofRows
private theorem box27031_12_gram246_left_eq : splitChild? row27031Orientation.signs box27031_12_gram246_run0 0 0 0 10 (-45218545106857) false = box27031_12_gram246_left := by decide +kernel

private def box27031_12_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram246_run0 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram246_right : Option (Grid 12) := box27031_12_gram246_rightRows.map Grid.ofRows
private theorem box27031_12_gram246_right_eq : splitChild? row27031Orientation.signs box27031_12_gram246_run0 0 0 0 10 (-45218545106857) true = box27031_12_gram246_right := by decide +kernel

private def box27031_12_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram246_left.bind (run row27031Orientation.signs 3 0xa130a340a430))).map Grid.toRows)
private def box27031_12_gram247_run0 : Option (Grid 12) := box27031_12_gram247_run0Rows.map Grid.ofRows
private theorem box27031_12_gram247_run0_eq : (box27031_12_gram246_left.bind (run row27031Orientation.signs 3 0xa130a340a430)) = box27031_12_gram247_run0 := by decide +kernel

private theorem box27031_12_gram247_run : box27031_12_gram246_left.bind (run row27031Orientation.signs 3 0xa130a340a430) = box27031_12_gram247_run0 :=
  box27031_12_gram247_run0_eq

private def box27031_12_gram247_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram247_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram247_left : Option (Grid 12) := box27031_12_gram247_leftRows.map Grid.ofRows
private theorem box27031_12_gram247_left_eq : splitChild? row27031Orientation.signs box27031_12_gram247_run0 0 0 0 7 (140339654262071) false = box27031_12_gram247_left := by decide +kernel

private def box27031_12_gram247_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram247_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram247_right : Option (Grid 12) := box27031_12_gram247_rightRows.map Grid.ofRows
private theorem box27031_12_gram247_right_eq : splitChild? row27031Orientation.signs box27031_12_gram247_run0 0 0 0 7 (140339654262071) true = box27031_12_gram247_right := by decide +kernel

private def box27031_12_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram247_left.bind (run row27031Orientation.signs 3 0x90a7a971a270))).map Grid.toRows)
private def box27031_12_gram248_run0 : Option (Grid 12) := box27031_12_gram248_run0Rows.map Grid.ofRows
private theorem box27031_12_gram248_run0_eq : (box27031_12_gram247_left.bind (run row27031Orientation.signs 3 0x90a7a971a270)) = box27031_12_gram248_run0 := by decide +kernel

private theorem box27031_12_gram248_run : box27031_12_gram247_left.bind (run row27031Orientation.signs 3 0x90a7a971a270) = box27031_12_gram248_run0 :=
  box27031_12_gram248_run0_eq

private def box27031_12_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram248_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram248_left : Option (Grid 12) := box27031_12_gram248_leftRows.map Grid.ofRows
private theorem box27031_12_gram248_left_eq : splitChild? row27031Orientation.signs box27031_12_gram248_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram248_left := by decide +kernel

private def box27031_12_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram248_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram248_right : Option (Grid 12) := box27031_12_gram248_rightRows.map Grid.ofRows
private theorem box27031_12_gram248_right_eq : splitChild? row27031Orientation.signs box27031_12_gram248_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram248_right := by decide +kernel

private def box27031_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram248_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a491749072a971907132a0a497719473407140))).map Grid.toRows)
private def box27031_12_gram249_run0 : Option (Grid 12) := box27031_12_gram249_run0Rows.map Grid.ofRows
private theorem box27031_12_gram249_run0_eq : (box27031_12_gram248_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a491749072a971907132a0a497719473407140)) = box27031_12_gram249_run0 := by decide +kernel

private theorem box27031_12_gram249_run : box27031_12_gram248_left.bind (run row27031Orientation.signs 15 0x904393729072934192a090a491749072a971907132a0a497719473407140) = box27031_12_gram249_run0 :=
  box27031_12_gram249_run0_eq

def box27031_12_gram249 : Tree 12 := .close 15 0x904393729072934192a090a491749072a971907132a0a497719473407140
private theorem box27031_12_gram249_checked : box27031_12_gram249.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram248_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram249_run (by decide +kernel)

private def box27031_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram248_right.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470))).map Grid.toRows)
private def box27031_12_gram250_run0 : Option (Grid 12) := box27031_12_gram250_run0Rows.map Grid.ofRows
private theorem box27031_12_gram250_run0_eq : (box27031_12_gram248_right.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470)) = box27031_12_gram250_run0 := by decide +kernel

private theorem box27031_12_gram250_run : box27031_12_gram248_right.bind (run row27031Orientation.signs 7 0x9074907292a0a97090a4a974a470) = box27031_12_gram250_run0 :=
  box27031_12_gram250_run0_eq

def box27031_12_gram250 : Tree 12 := .close 7 0x9074907292a0a97090a4a974a470
private theorem box27031_12_gram250_checked : box27031_12_gram250.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram248_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram250_run (by decide +kernel)

def box27031_12_gram248 : Tree 12 := .split 3 0x90a7a971a270 4 7 (-185840251373118) box27031_12_gram249 box27031_12_gram250
private theorem box27031_12_gram248_checked : box27031_12_gram248.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram247_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram248_run box27031_12_gram248_left_eq box27031_12_gram248_right_eq box27031_12_gram249_checked box27031_12_gram250_checked

private def box27031_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram247_right.bind (run row27031Orientation.signs 18 0x319493a0a940a340a4204297907292a090a49072a971907192a79174a971a470a2707140))).map Grid.toRows)
private def box27031_12_gram251_run0 : Option (Grid 12) := box27031_12_gram251_run0Rows.map Grid.ofRows
private theorem box27031_12_gram251_run0_eq : (box27031_12_gram247_right.bind (run row27031Orientation.signs 18 0x319493a0a940a340a4204297907292a090a49072a971907192a79174a971a470a2707140)) = box27031_12_gram251_run0 := by decide +kernel

private theorem box27031_12_gram251_run : box27031_12_gram247_right.bind (run row27031Orientation.signs 18 0x319493a0a940a340a4204297907292a090a49072a971907192a79174a971a470a2707140) = box27031_12_gram251_run0 :=
  box27031_12_gram251_run0_eq

def box27031_12_gram251 : Tree 12 := .close 18 0x319493a0a940a340a4204297907292a090a49072a971907192a79174a971a470a2707140
private theorem box27031_12_gram251_checked : box27031_12_gram251.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram247_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram251_run (by decide +kernel)

def box27031_12_gram247 : Tree 12 := .split 3 0xa130a340a430 0 7 (140339654262071) box27031_12_gram248 box27031_12_gram251
private theorem box27031_12_gram247_checked : box27031_12_gram247.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram246_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram247_run box27031_12_gram247_left_eq box27031_12_gram247_right_eq box27031_12_gram248_checked box27031_12_gram251_checked

private def box27031_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram246_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram252_run0 : Option (Grid 12) := box27031_12_gram252_run0Rows.map Grid.ofRows
private theorem box27031_12_gram252_run0_eq : (box27031_12_gram246_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram252_run0 := by decide +kernel

private theorem box27031_12_gram252_run : box27031_12_gram246_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram252_run0 :=
  box27031_12_gram252_run0_eq

private def box27031_12_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram252_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram252_left : Option (Grid 12) := box27031_12_gram252_leftRows.map Grid.ofRows
private theorem box27031_12_gram252_left_eq : splitChild? row27031Orientation.signs box27031_12_gram252_run0 0 0 0 7 (140339654262071) false = box27031_12_gram252_left := by decide +kernel

private def box27031_12_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram252_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram252_right : Option (Grid 12) := box27031_12_gram252_rightRows.map Grid.ofRows
private theorem box27031_12_gram252_right_eq : splitChild? row27031Orientation.signs box27031_12_gram252_run0 0 0 0 7 (140339654262071) true = box27031_12_gram252_right := by decide +kernel

private def box27031_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram252_left.bind (run row27031Orientation.signs 2 0x42a0a270))).map Grid.toRows)
private def box27031_12_gram253_run0 : Option (Grid 12) := box27031_12_gram253_run0Rows.map Grid.ofRows
private theorem box27031_12_gram253_run0_eq : (box27031_12_gram252_left.bind (run row27031Orientation.signs 2 0x42a0a270)) = box27031_12_gram253_run0 := by decide +kernel

private theorem box27031_12_gram253_run : box27031_12_gram252_left.bind (run row27031Orientation.signs 2 0x42a0a270) = box27031_12_gram253_run0 :=
  box27031_12_gram253_run0_eq

private def box27031_12_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram253_run0 0 0 4 7 (-185840251373118) false).map Grid.toRows)
private def box27031_12_gram253_left : Option (Grid 12) := box27031_12_gram253_leftRows.map Grid.ofRows
private theorem box27031_12_gram253_left_eq : splitChild? row27031Orientation.signs box27031_12_gram253_run0 0 0 4 7 (-185840251373118) false = box27031_12_gram253_left := by decide +kernel

private def box27031_12_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram253_run0 0 0 4 7 (-185840251373118) true).map Grid.toRows)
private def box27031_12_gram253_right : Option (Grid 12) := box27031_12_gram253_rightRows.map Grid.ofRows
private theorem box27031_12_gram253_right_eq : splitChild? row27031Orientation.signs box27031_12_gram253_run0 0 0 4 7 (-185840251373118) true = box27031_12_gram253_right := by decide +kernel

private def box27031_12_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram253_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470))).map Grid.toRows)
private def box27031_12_gram254_run0 : Option (Grid 12) := box27031_12_gram254_run0Rows.map Grid.ofRows
private theorem box27031_12_gram254_run0_eq : (box27031_12_gram253_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470)) = box27031_12_gram254_run0 := by decide +kernel

private theorem box27031_12_gram254_run : box27031_12_gram253_left.bind (run row27031Orientation.signs 5 0xa094907292a7a974a470) = box27031_12_gram254_run0 :=
  box27031_12_gram254_run0_eq

def box27031_12_gram254 : Tree 12 := .close 5 0xa094907292a7a974a470
private theorem box27031_12_gram254_checked : box27031_12_gram254.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram253_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram254_run (by decide +kernel)

private def box27031_12_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram253_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974))).map Grid.toRows)
private def box27031_12_gram255_run0 : Option (Grid 12) := box27031_12_gram255_run0Rows.map Grid.ofRows
private theorem box27031_12_gram255_run0_eq : (box27031_12_gram253_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974)) = box27031_12_gram255_run0 := by decide +kernel

private theorem box27031_12_gram255_run : box27031_12_gram253_right.bind (run row27031Orientation.signs 4 0x7240429792a7a974) = box27031_12_gram255_run0 :=
  box27031_12_gram255_run0_eq

def box27031_12_gram255 : Tree 12 := .close 4 0x7240429792a7a974
private theorem box27031_12_gram255_checked : box27031_12_gram255.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram253_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram255_run (by decide +kernel)

def box27031_12_gram253 : Tree 12 := .split 2 0x42a0a270 4 7 (-185840251373118) box27031_12_gram254 box27031_12_gram255
private theorem box27031_12_gram253_checked : box27031_12_gram253.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram252_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram253_run box27031_12_gram253_left_eq box27031_12_gram253_right_eq box27031_12_gram254_checked box27031_12_gram255_checked

private def box27031_12_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram252_right.bind (run row27031Orientation.signs 10 0xa940907292a0907292a790a4a9749071a470a270))).map Grid.toRows)
private def box27031_12_gram256_run0 : Option (Grid 12) := box27031_12_gram256_run0Rows.map Grid.ofRows
private theorem box27031_12_gram256_run0_eq : (box27031_12_gram252_right.bind (run row27031Orientation.signs 10 0xa940907292a0907292a790a4a9749071a470a270)) = box27031_12_gram256_run0 := by decide +kernel

private theorem box27031_12_gram256_run : box27031_12_gram252_right.bind (run row27031Orientation.signs 10 0xa940907292a0907292a790a4a9749071a470a270) = box27031_12_gram256_run0 :=
  box27031_12_gram256_run0_eq

def box27031_12_gram256 : Tree 12 := .close 10 0xa940907292a0907292a790a4a9749071a470a270
private theorem box27031_12_gram256_checked : box27031_12_gram256.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram252_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram256_run (by decide +kernel)

def box27031_12_gram252 : Tree 12 := .split 1 0xa430 0 7 (140339654262071) box27031_12_gram253 box27031_12_gram256
private theorem box27031_12_gram252_checked : box27031_12_gram252.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram246_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram252_run box27031_12_gram252_left_eq box27031_12_gram252_right_eq box27031_12_gram253_checked box27031_12_gram256_checked

def box27031_12_gram246 : Tree 12 := .split 5 0x917442a7a49771947140 0 10 (-45218545106857) box27031_12_gram247 box27031_12_gram252
private theorem box27031_12_gram246_checked : box27031_12_gram246.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram245_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram246_run box27031_12_gram246_left_eq box27031_12_gram246_right_eq box27031_12_gram247_checked box27031_12_gram252_checked

private theorem box27031_12_gram257_run : box27031_12_gram245_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram245_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram245_right

private def box27031_12_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram245_right 0 0 0 10 (-45218545106857) false).map Grid.toRows)
private def box27031_12_gram257_left : Option (Grid 12) := box27031_12_gram257_leftRows.map Grid.ofRows
private theorem box27031_12_gram257_left_eq : splitChild? row27031Orientation.signs box27031_12_gram245_right 0 0 0 10 (-45218545106857) false = box27031_12_gram257_left := by decide +kernel

private def box27031_12_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram245_right 0 0 0 10 (-45218545106857) true).map Grid.toRows)
private def box27031_12_gram257_right : Option (Grid 12) := box27031_12_gram257_rightRows.map Grid.ofRows
private theorem box27031_12_gram257_right_eq : splitChild? row27031Orientation.signs box27031_12_gram245_right 0 0 0 10 (-45218545106857) true = box27031_12_gram257_right := by decide +kernel

private def box27031_12_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram257_left.bind (run row27031Orientation.signs 2 0xa270a430))).map Grid.toRows)
private def box27031_12_gram258_run0 : Option (Grid 12) := box27031_12_gram258_run0Rows.map Grid.ofRows
private theorem box27031_12_gram258_run0_eq : (box27031_12_gram257_left.bind (run row27031Orientation.signs 2 0xa270a430)) = box27031_12_gram258_run0 := by decide +kernel

private theorem box27031_12_gram258_run : box27031_12_gram257_left.bind (run row27031Orientation.signs 2 0xa270a430) = box27031_12_gram258_run0 :=
  box27031_12_gram258_run0_eq

private def box27031_12_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram258_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram258_left : Option (Grid 12) := box27031_12_gram258_leftRows.map Grid.ofRows
private theorem box27031_12_gram258_left_eq : splitChild? row27031Orientation.signs box27031_12_gram258_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram258_left := by decide +kernel

private def box27031_12_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram258_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram258_right : Option (Grid 12) := box27031_12_gram258_rightRows.map Grid.ofRows
private theorem box27031_12_gram258_right_eq : splitChild? row27031Orientation.signs box27031_12_gram258_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram258_right := by decide +kernel

private def box27031_12_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram258_left.bind (run row27031Orientation.signs 11 0x903193419041a1302130917432a0a340a49771947140))).map Grid.toRows)
private def box27031_12_gram259_run0 : Option (Grid 12) := box27031_12_gram259_run0Rows.map Grid.ofRows
private theorem box27031_12_gram259_run0_eq : (box27031_12_gram258_left.bind (run row27031Orientation.signs 11 0x903193419041a1302130917432a0a340a49771947140)) = box27031_12_gram259_run0 := by decide +kernel

private theorem box27031_12_gram259_run : box27031_12_gram258_left.bind (run row27031Orientation.signs 11 0x903193419041a1302130917432a0a340a49771947140) = box27031_12_gram259_run0 :=
  box27031_12_gram259_run0_eq

private def box27031_12_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram259_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram259_left : Option (Grid 12) := box27031_12_gram259_leftRows.map Grid.ofRows
private theorem box27031_12_gram259_left_eq : splitChild? row27031Orientation.signs box27031_12_gram259_run0 0 0 0 7 (140339654262071) false = box27031_12_gram259_left := by decide +kernel

private def box27031_12_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram259_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram259_right : Option (Grid 12) := box27031_12_gram259_rightRows.map Grid.ofRows
private theorem box27031_12_gram259_right_eq : splitChild? row27031Orientation.signs box27031_12_gram259_run0 0 0 0 7 (140339654262071) true = box27031_12_gram259_right := by decide +kernel

private def box27031_12_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram259_left.bind (run row27031Orientation.signs 7 0x4097709490749072923132a0a270))).map Grid.toRows)
private def box27031_12_gram260_run0 : Option (Grid 12) := box27031_12_gram260_run0Rows.map Grid.ofRows
private theorem box27031_12_gram260_run0_eq : (box27031_12_gram259_left.bind (run row27031Orientation.signs 7 0x4097709490749072923132a0a270)) = box27031_12_gram260_run0 := by decide +kernel

private theorem box27031_12_gram260_run : box27031_12_gram259_left.bind (run row27031Orientation.signs 7 0x4097709490749072923132a0a270) = box27031_12_gram260_run0 :=
  box27031_12_gram260_run0_eq

def box27031_12_gram260 : Tree 12 := .close 7 0x4097709490749072923132a0a270
private theorem box27031_12_gram260_checked : box27031_12_gram260.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram259_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram260_run (by decide +kernel)

private def box27031_12_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram259_right.bind (run row27031Orientation.signs 11 0xa094a9749074907292a09072a971923132a0a470a270))).map Grid.toRows)
private def box27031_12_gram261_run0 : Option (Grid 12) := box27031_12_gram261_run0Rows.map Grid.ofRows
private theorem box27031_12_gram261_run0_eq : (box27031_12_gram259_right.bind (run row27031Orientation.signs 11 0xa094a9749074907292a09072a971923132a0a470a270)) = box27031_12_gram261_run0 := by decide +kernel

private theorem box27031_12_gram261_run : box27031_12_gram259_right.bind (run row27031Orientation.signs 11 0xa094a9749074907292a09072a971923132a0a470a270) = box27031_12_gram261_run0 :=
  box27031_12_gram261_run0_eq

def box27031_12_gram261 : Tree 12 := .close 11 0xa094a9749074907292a09072a971923132a0a470a270
private theorem box27031_12_gram261_checked : box27031_12_gram261.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram259_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram261_run (by decide +kernel)

def box27031_12_gram259 : Tree 12 := .split 11 0x903193419041a1302130917432a0a340a49771947140 0 7 (140339654262071) box27031_12_gram260 box27031_12_gram261
private theorem box27031_12_gram259_checked : box27031_12_gram259.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram258_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram259_run box27031_12_gram259_left_eq box27031_12_gram259_right_eq box27031_12_gram260_checked box27031_12_gram261_checked

private theorem box27031_12_gram262_run : box27031_12_gram258_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram258_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram258_right

private def box27031_12_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram258_right 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram262_left : Option (Grid 12) := box27031_12_gram262_leftRows.map Grid.ofRows
private theorem box27031_12_gram262_left_eq : splitChild? row27031Orientation.signs box27031_12_gram258_right 0 0 0 7 (140339654262071) false = box27031_12_gram262_left := by decide +kernel

private def box27031_12_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram258_right 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram262_right : Option (Grid 12) := box27031_12_gram262_rightRows.map Grid.ofRows
private theorem box27031_12_gram262_right_eq : splitChild? row27031Orientation.signs box27031_12_gram258_right 0 0 0 7 (140339654262071) true = box27031_12_gram262_right := by decide +kernel

private def box27031_12_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram262_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram263_run0 : Option (Grid 12) := box27031_12_gram263_run0Rows.map Grid.ofRows
private theorem box27031_12_gram263_run0_eq : (box27031_12_gram262_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram263_run0 := by decide +kernel

private theorem box27031_12_gram263_run : box27031_12_gram262_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram263_run0 :=
  box27031_12_gram263_run0_eq

def box27031_12_gram263 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram263_checked : box27031_12_gram263.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram262_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram263_run (by decide +kernel)

private def box27031_12_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram262_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140))).map Grid.toRows)
private def box27031_12_gram264_run0 : Option (Grid 12) := box27031_12_gram264_run0Rows.map Grid.ofRows
private theorem box27031_12_gram264_run0_eq : (box27031_12_gram262_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140)) = box27031_12_gram264_run0 := by decide +kernel

private theorem box27031_12_gram264_run : box27031_12_gram262_right.bind (run row27031Orientation.signs 10 0xa094907292a1a971a1402140917442a0a4707140) = box27031_12_gram264_run0 :=
  box27031_12_gram264_run0_eq

def box27031_12_gram264 : Tree 12 := .close 10 0xa094907292a1a971a1402140917442a0a4707140
private theorem box27031_12_gram264_checked : box27031_12_gram264.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram262_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram264_run (by decide +kernel)

def box27031_12_gram262 : Tree 12 := .split 0 0x0 0 7 (140339654262071) box27031_12_gram263 box27031_12_gram264
private theorem box27031_12_gram262_checked : box27031_12_gram262.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram258_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram262_run box27031_12_gram262_left_eq box27031_12_gram262_right_eq box27031_12_gram263_checked box27031_12_gram264_checked

def box27031_12_gram258 : Tree 12 := .split 2 0xa270a430 4 7 (-140339654262072) box27031_12_gram259 box27031_12_gram262
private theorem box27031_12_gram258_checked : box27031_12_gram258.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram257_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram258_run box27031_12_gram258_left_eq box27031_12_gram258_right_eq box27031_12_gram259_checked box27031_12_gram262_checked

private def box27031_12_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram257_right.bind (run row27031Orientation.signs 1 0xa430))).map Grid.toRows)
private def box27031_12_gram265_run0 : Option (Grid 12) := box27031_12_gram265_run0Rows.map Grid.ofRows
private theorem box27031_12_gram265_run0_eq : (box27031_12_gram257_right.bind (run row27031Orientation.signs 1 0xa430)) = box27031_12_gram265_run0 := by decide +kernel

private theorem box27031_12_gram265_run : box27031_12_gram257_right.bind (run row27031Orientation.signs 1 0xa430) = box27031_12_gram265_run0 :=
  box27031_12_gram265_run0_eq

private def box27031_12_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram265_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram265_left : Option (Grid 12) := box27031_12_gram265_leftRows.map Grid.ofRows
private theorem box27031_12_gram265_left_eq : splitChild? row27031Orientation.signs box27031_12_gram265_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram265_left := by decide +kernel

private def box27031_12_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram265_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram265_right : Option (Grid 12) := box27031_12_gram265_rightRows.map Grid.ofRows
private theorem box27031_12_gram265_right_eq : splitChild? row27031Orientation.signs box27031_12_gram265_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram265_right := by decide +kernel

private def box27031_12_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram265_left.bind (run row27031Orientation.signs 6 0x903193419041917471947140))).map Grid.toRows)
private def box27031_12_gram266_run0 : Option (Grid 12) := box27031_12_gram266_run0Rows.map Grid.ofRows
private theorem box27031_12_gram266_run0_eq : (box27031_12_gram265_left.bind (run row27031Orientation.signs 6 0x903193419041917471947140)) = box27031_12_gram266_run0 := by decide +kernel

private theorem box27031_12_gram266_run : box27031_12_gram265_left.bind (run row27031Orientation.signs 6 0x903193419041917471947140) = box27031_12_gram266_run0 :=
  box27031_12_gram266_run0_eq

private def box27031_12_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram266_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram266_left : Option (Grid 12) := box27031_12_gram266_leftRows.map Grid.ofRows
private theorem box27031_12_gram266_left_eq : splitChild? row27031Orientation.signs box27031_12_gram266_run0 0 0 0 7 (140339654262071) false = box27031_12_gram266_left := by decide +kernel

private def box27031_12_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram266_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram266_right : Option (Grid 12) := box27031_12_gram266_rightRows.map Grid.ofRows
private theorem box27031_12_gram266_right_eq : splitChild? row27031Orientation.signs box27031_12_gram266_run0 0 0 0 7 (140339654262071) true = box27031_12_gram266_right := by decide +kernel

private def box27031_12_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram266_left.bind (run row27031Orientation.signs 8 0xa970a92092a7a97490749072a470a270))).map Grid.toRows)
private def box27031_12_gram267_run0 : Option (Grid 12) := box27031_12_gram267_run0Rows.map Grid.ofRows
private theorem box27031_12_gram267_run0_eq : (box27031_12_gram266_left.bind (run row27031Orientation.signs 8 0xa970a92092a7a97490749072a470a270)) = box27031_12_gram267_run0 := by decide +kernel

private theorem box27031_12_gram267_run : box27031_12_gram266_left.bind (run row27031Orientation.signs 8 0xa970a92092a7a97490749072a470a270) = box27031_12_gram267_run0 :=
  box27031_12_gram267_run0_eq

def box27031_12_gram267 : Tree 12 := .close 8 0xa970a92092a7a97490749072a470a270
private theorem box27031_12_gram267_checked : box27031_12_gram267.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram266_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram267_run (by decide +kernel)

private def box27031_12_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram266_right.bind (run row27031Orientation.signs 8 0xa0949074907292a092a7a974a470a270))).map Grid.toRows)
private def box27031_12_gram268_run0 : Option (Grid 12) := box27031_12_gram268_run0Rows.map Grid.ofRows
private theorem box27031_12_gram268_run0_eq : (box27031_12_gram266_right.bind (run row27031Orientation.signs 8 0xa0949074907292a092a7a974a470a270)) = box27031_12_gram268_run0 := by decide +kernel

private theorem box27031_12_gram268_run : box27031_12_gram266_right.bind (run row27031Orientation.signs 8 0xa0949074907292a092a7a974a470a270) = box27031_12_gram268_run0 :=
  box27031_12_gram268_run0_eq

def box27031_12_gram268 : Tree 12 := .close 8 0xa0949074907292a092a7a974a470a270
private theorem box27031_12_gram268_checked : box27031_12_gram268.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram266_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram268_run (by decide +kernel)

def box27031_12_gram266 : Tree 12 := .split 6 0x903193419041917471947140 0 7 (140339654262071) box27031_12_gram267 box27031_12_gram268
private theorem box27031_12_gram266_checked : box27031_12_gram266.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram265_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram266_run box27031_12_gram266_left_eq box27031_12_gram266_right_eq box27031_12_gram267_checked box27031_12_gram268_checked

private def box27031_12_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram265_right.bind (run row27031Orientation.signs 3 0x90a7a974a470))).map Grid.toRows)
private def box27031_12_gram269_run0 : Option (Grid 12) := box27031_12_gram269_run0Rows.map Grid.ofRows
private theorem box27031_12_gram269_run0_eq : (box27031_12_gram265_right.bind (run row27031Orientation.signs 3 0x90a7a974a470)) = box27031_12_gram269_run0 := by decide +kernel

private theorem box27031_12_gram269_run : box27031_12_gram265_right.bind (run row27031Orientation.signs 3 0x90a7a974a470) = box27031_12_gram269_run0 :=
  box27031_12_gram269_run0_eq

private def box27031_12_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram269_run0 0 0 0 7 (140339654262071) false).map Grid.toRows)
private def box27031_12_gram269_left : Option (Grid 12) := box27031_12_gram269_leftRows.map Grid.ofRows
private theorem box27031_12_gram269_left_eq : splitChild? row27031Orientation.signs box27031_12_gram269_run0 0 0 0 7 (140339654262071) false = box27031_12_gram269_left := by decide +kernel

private def box27031_12_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram269_run0 0 0 0 7 (140339654262071) true).map Grid.toRows)
private def box27031_12_gram269_right : Option (Grid 12) := box27031_12_gram269_rightRows.map Grid.ofRows
private theorem box27031_12_gram269_right_eq : splitChild? row27031Orientation.signs box27031_12_gram269_run0 0 0 0 7 (140339654262071) true = box27031_12_gram269_right := by decide +kernel

private def box27031_12_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram269_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270))).map Grid.toRows)
private def box27031_12_gram270_run0 : Option (Grid 12) := box27031_12_gram270_run0Rows.map Grid.ofRows
private theorem box27031_12_gram270_run0_eq : (box27031_12_gram269_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270)) = box27031_12_gram270_run0 := by decide +kernel

private theorem box27031_12_gram270_run : box27031_12_gram269_left.bind (run row27031Orientation.signs 5 0x4297927442a0a470a270) = box27031_12_gram270_run0 :=
  box27031_12_gram270_run0_eq

def box27031_12_gram270 : Tree 12 := .close 5 0x4297927442a0a470a270
private theorem box27031_12_gram270_checked : box27031_12_gram270.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram269_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram270_run (by decide +kernel)

private def box27031_12_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram269_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a974a470a270))).map Grid.toRows)
private def box27031_12_gram271_run0 : Option (Grid 12) := box27031_12_gram271_run0Rows.map Grid.ofRows
private theorem box27031_12_gram271_run0_eq : (box27031_12_gram269_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a974a470a270)) = box27031_12_gram271_run0 := by decide +kernel

private theorem box27031_12_gram271_run : box27031_12_gram269_right.bind (run row27031Orientation.signs 7 0x9074907292a790a4a974a470a270) = box27031_12_gram271_run0 :=
  box27031_12_gram271_run0_eq

def box27031_12_gram271 : Tree 12 := .close 7 0x9074907292a790a4a974a470a270
private theorem box27031_12_gram271_checked : box27031_12_gram271.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram269_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram271_run (by decide +kernel)

def box27031_12_gram269 : Tree 12 := .split 3 0x90a7a974a470 0 7 (140339654262071) box27031_12_gram270 box27031_12_gram271
private theorem box27031_12_gram269_checked : box27031_12_gram269.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram265_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram269_run box27031_12_gram269_left_eq box27031_12_gram269_right_eq box27031_12_gram270_checked box27031_12_gram271_checked

def box27031_12_gram265 : Tree 12 := .split 1 0xa430 4 7 (-140339654262072) box27031_12_gram266 box27031_12_gram269
private theorem box27031_12_gram265_checked : box27031_12_gram265.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram257_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram265_run box27031_12_gram265_left_eq box27031_12_gram265_right_eq box27031_12_gram266_checked box27031_12_gram269_checked

def box27031_12_gram257 : Tree 12 := .split 0 0x0 0 10 (-45218545106857) box27031_12_gram258 box27031_12_gram265
private theorem box27031_12_gram257_checked : box27031_12_gram257.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram245_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram257_run box27031_12_gram257_left_eq box27031_12_gram257_right_eq box27031_12_gram258_checked box27031_12_gram265_checked

def box27031_12_gram245 : Tree 12 := .split 0 0x0 4 7 (-163089952817595) box27031_12_gram246 box27031_12_gram257
private theorem box27031_12_gram245_checked : box27031_12_gram245.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram244_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram245_run box27031_12_gram245_left_eq box27031_12_gram245_right_eq box27031_12_gram246_checked box27031_12_gram257_checked

private def box27031_12_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram244_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_12_gram272_run0 : Option (Grid 12) := box27031_12_gram272_run0Rows.map Grid.ofRows
private theorem box27031_12_gram272_run0_eq : (box27031_12_gram244_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_12_gram272_run0 := by decide +kernel

private theorem box27031_12_gram272_run : box27031_12_gram244_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_12_gram272_run0 :=
  box27031_12_gram272_run0_eq

private def box27031_12_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram272_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27031_12_gram272_left : Option (Grid 12) := box27031_12_gram272_leftRows.map Grid.ofRows
private theorem box27031_12_gram272_left_eq : splitChild? row27031Orientation.signs box27031_12_gram272_run0 0 0 4 7 (-163089952817595) false = box27031_12_gram272_left := by decide +kernel

private def box27031_12_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram272_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27031_12_gram272_right : Option (Grid 12) := box27031_12_gram272_rightRows.map Grid.ofRows
private theorem box27031_12_gram272_right_eq : splitChild? row27031Orientation.signs box27031_12_gram272_run0 0 0 4 7 (-163089952817595) true = box27031_12_gram272_right := by decide +kernel

private def box27031_12_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram272_left.bind (run row27031Orientation.signs 1 0x3074))).map Grid.toRows)
private def box27031_12_gram273_run0 : Option (Grid 12) := box27031_12_gram273_run0Rows.map Grid.ofRows
private theorem box27031_12_gram273_run0_eq : (box27031_12_gram272_left.bind (run row27031Orientation.signs 1 0x3074)) = box27031_12_gram273_run0 := by decide +kernel

private theorem box27031_12_gram273_run : box27031_12_gram272_left.bind (run row27031Orientation.signs 1 0x3074) = box27031_12_gram273_run0 :=
  box27031_12_gram273_run0_eq

def box27031_12_gram273 : Tree 12 := .close 1 0x3074
private theorem box27031_12_gram273_checked : box27031_12_gram273.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram272_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram273_run (by decide +kernel)

private theorem box27031_12_gram274_run : box27031_12_gram272_right.bind (run row27031Orientation.signs 0 0x0) = box27031_12_gram272_right :=
  run_from_zero row27031Orientation.signs 0 box27031_12_gram272_right

private def box27031_12_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram272_right 0 0 0 7 (185840251373117) false).map Grid.toRows)
private def box27031_12_gram274_left : Option (Grid 12) := box27031_12_gram274_leftRows.map Grid.ofRows
private theorem box27031_12_gram274_left_eq : splitChild? row27031Orientation.signs box27031_12_gram272_right 0 0 0 7 (185840251373117) false = box27031_12_gram274_left := by decide +kernel

private def box27031_12_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram272_right 0 0 0 7 (185840251373117) true).map Grid.toRows)
private def box27031_12_gram274_right : Option (Grid 12) := box27031_12_gram274_rightRows.map Grid.ofRows
private theorem box27031_12_gram274_right_eq : splitChild? row27031Orientation.signs box27031_12_gram272_right 0 0 0 7 (185840251373117) true = box27031_12_gram274_right := by decide +kernel

private def box27031_12_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram274_left.bind (run row27031Orientation.signs 8 0xa27042a0a4304273a072a27032707340))).map Grid.toRows)
private def box27031_12_gram275_run0 : Option (Grid 12) := box27031_12_gram275_run0Rows.map Grid.ofRows
private theorem box27031_12_gram275_run0_eq : (box27031_12_gram274_left.bind (run row27031Orientation.signs 8 0xa27042a0a4304273a072a27032707340)) = box27031_12_gram275_run0 := by decide +kernel

private theorem box27031_12_gram275_run : box27031_12_gram274_left.bind (run row27031Orientation.signs 8 0xa27042a0a4304273a072a27032707340) = box27031_12_gram275_run0 :=
  box27031_12_gram275_run0_eq

private def box27031_12_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram275_run0 0 0 4 7 (-140339654262072) false).map Grid.toRows)
private def box27031_12_gram275_left : Option (Grid 12) := box27031_12_gram275_leftRows.map Grid.ofRows
private theorem box27031_12_gram275_left_eq : splitChild? row27031Orientation.signs box27031_12_gram275_run0 0 0 4 7 (-140339654262072) false = box27031_12_gram275_left := by decide +kernel

private def box27031_12_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_12_gram275_run0 0 0 4 7 (-140339654262072) true).map Grid.toRows)
private def box27031_12_gram275_right : Option (Grid 12) := box27031_12_gram275_rightRows.map Grid.ofRows
private theorem box27031_12_gram275_right_eq : splitChild? row27031Orientation.signs box27031_12_gram275_run0 0 0 4 7 (-140339654262072) true = box27031_12_gram275_right := by decide +kernel

private def box27031_12_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram275_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140))).map Grid.toRows)
private def box27031_12_gram276_run0 : Option (Grid 12) := box27031_12_gram276_run0Rows.map Grid.ofRows
private theorem box27031_12_gram276_run0_eq : (box27031_12_gram275_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140)) = box27031_12_gram276_run0 := by decide +kernel

private theorem box27031_12_gram276_run : box27031_12_gram275_left.bind (run row27031Orientation.signs 13 0x214021304297219792a09174907292a790a77194a974a4707140) = box27031_12_gram276_run0 :=
  box27031_12_gram276_run0_eq

def box27031_12_gram276 : Tree 12 := .close 13 0x214021304297219792a09174907292a790a77194a974a4707140
private theorem box27031_12_gram276_checked : box27031_12_gram276.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram275_left = true :=
  Tree.checkToFrom_close_eq box27031_12_gram276_run (by decide +kernel)

private def box27031_12_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram275_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140))).map Grid.toRows)
private def box27031_12_gram277_run0 : Option (Grid 12) := box27031_12_gram277_run0Rows.map Grid.ofRows
private theorem box27031_12_gram277_run0_eq : (box27031_12_gram275_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140)) = box27031_12_gram277_run0 := by decide +kernel

private theorem box27031_12_gram277_run : box27031_12_gram275_right.bind (run row27031Orientation.signs 7 0x7240429792319341213091747140) = box27031_12_gram277_run0 :=
  box27031_12_gram277_run0_eq

def box27031_12_gram277 : Tree 12 := .close 7 0x7240429792319341213091747140
private theorem box27031_12_gram277_checked : box27031_12_gram277.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram275_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram277_run (by decide +kernel)

def box27031_12_gram275 : Tree 12 := .split 8 0xa27042a0a4304273a072a27032707340 4 7 (-140339654262072) box27031_12_gram276 box27031_12_gram277
private theorem box27031_12_gram275_checked : box27031_12_gram275.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram274_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram275_run box27031_12_gram275_left_eq box27031_12_gram275_right_eq box27031_12_gram276_checked box27031_12_gram277_checked

private def box27031_12_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_12_gram274_right.bind (run row27031Orientation.signs 23 0x429792a4a974923142a0a470a270a430743021309374917470a2a07232a0a270a34070a2a072a470a27071307320))).map Grid.toRows)
private def box27031_12_gram278_run0 : Option (Grid 12) := box27031_12_gram278_run0Rows.map Grid.ofRows
private theorem box27031_12_gram278_run0_eq : (box27031_12_gram274_right.bind (run row27031Orientation.signs 23 0x429792a4a974923142a0a470a270a430743021309374917470a2a07232a0a270a34070a2a072a470a27071307320)) = box27031_12_gram278_run0 := by decide +kernel

private theorem box27031_12_gram278_run : box27031_12_gram274_right.bind (run row27031Orientation.signs 23 0x429792a4a974923142a0a470a270a430743021309374917470a2a07232a0a270a34070a2a072a470a27071307320) = box27031_12_gram278_run0 :=
  box27031_12_gram278_run0_eq

def box27031_12_gram278 : Tree 12 := .close 23 0x429792a4a974923142a0a470a270a430743021309374917470a2a07232a0a270a34070a2a072a470a27071307320
private theorem box27031_12_gram278_checked : box27031_12_gram278.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram274_right = true :=
  Tree.checkToFrom_close_eq box27031_12_gram278_run (by decide +kernel)

def box27031_12_gram274 : Tree 12 := .split 0 0x0 0 7 (185840251373117) box27031_12_gram275 box27031_12_gram278
private theorem box27031_12_gram274_checked : box27031_12_gram274.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram272_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram274_run box27031_12_gram274_left_eq box27031_12_gram274_right_eq box27031_12_gram275_checked box27031_12_gram278_checked

def box27031_12_gram272 : Tree 12 := .split 1 0x7320 4 7 (-163089952817595) box27031_12_gram273 box27031_12_gram274
private theorem box27031_12_gram272_checked : box27031_12_gram272.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram244_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram272_run box27031_12_gram272_left_eq box27031_12_gram272_right_eq box27031_12_gram273_checked box27031_12_gram274_checked

def box27031_12_gram244 : Tree 12 := .split 0 0x0 0 7 (163089952817594) box27031_12_gram245 box27031_12_gram272
private theorem box27031_12_gram244_checked : box27031_12_gram244.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram200_right = true :=
  Tree.checkToFrom_split_eq box27031_12_gram244_run box27031_12_gram244_left_eq box27031_12_gram244_right_eq box27031_12_gram245_checked box27031_12_gram272_checked

def box27031_12_gram200 : Tree 12 := .split 2 0xa4977194 0 10 (-68557402938540) box27031_12_gram201 box27031_12_gram244
theorem box27031_12_gram200_checked : box27031_12_gram200.checkToFrom row27031Orientation.signs (fun _ => false) box27031_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box27031_12_gram200_run box27031_12_gram200_left_eq box27031_12_gram200_right_eq box27031_12_gram201_checked box27031_12_gram244_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
