module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11136Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11136 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11136_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11136Pattern row11136Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11136_3_start : Option (Grid 12) := box11136_3_startRows.map Grid.ofRows
private theorem box11136_3_start_eq : (some (angleStart row11136Pattern row11136Cuts (206004498580110, 206373934487043))) = box11136_3_start := by decide +kernel

private def box11136_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_start.bind (run row11136Orientation.signs 7 0x321054b62140402186b993a853a7))).map Grid.toRows)
private def box11136_3_gram0_run0 : Option (Grid 12) := box11136_3_gram0_run0Rows.map Grid.ofRows
private theorem box11136_3_gram0_run0_eq : (box11136_3_start.bind (run row11136Orientation.signs 7 0x321054b62140402186b993a853a7)) = box11136_3_gram0_run0 := by decide +kernel

private theorem box11136_3_gram0_run : box11136_3_start.bind (run row11136Orientation.signs 7 0x321054b62140402186b993a853a7) = box11136_3_gram0_run0 :=
  box11136_3_gram0_run0_eq

private def box11136_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram0_run0 0 0 4 7 (-128094201590957) false).map Grid.toRows)
private def box11136_3_gram0_left : Option (Grid 12) := box11136_3_gram0_leftRows.map Grid.ofRows
private theorem box11136_3_gram0_left_eq : splitChild? row11136Orientation.signs box11136_3_gram0_run0 0 0 4 7 (-128094201590957) false = box11136_3_gram0_left := by decide +kernel

private def box11136_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram0_run0 0 0 4 7 (-128094201590957) true).map Grid.toRows)
private def box11136_3_gram0_right : Option (Grid 12) := box11136_3_gram0_rightRows.map Grid.ofRows
private theorem box11136_3_gram0_right_eq : splitChild? row11136Orientation.signs box11136_3_gram0_run0 0 0 4 7 (-128094201590957) true = box11136_3_gram0_right := by decide +kernel

private theorem box11136_3_gram1_run : box11136_3_gram0_left.bind (run row11136Orientation.signs 0 0x0) = box11136_3_gram0_left :=
  run_from_zero row11136Orientation.signs 0 box11136_3_gram0_left

private def box11136_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram0_left 0 0 4 7 (-167234068039000) false).map Grid.toRows)
private def box11136_3_gram1_left : Option (Grid 12) := box11136_3_gram1_leftRows.map Grid.ofRows
private theorem box11136_3_gram1_left_eq : splitChild? row11136Orientation.signs box11136_3_gram0_left 0 0 4 7 (-167234068039000) false = box11136_3_gram1_left := by decide +kernel

private def box11136_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram0_left 0 0 4 7 (-167234068039000) true).map Grid.toRows)
private def box11136_3_gram1_right : Option (Grid 12) := box11136_3_gram1_rightRows.map Grid.ofRows
private theorem box11136_3_gram1_right_eq : splitChild? row11136Orientation.signs box11136_3_gram0_left 0 0 4 7 (-167234068039000) true = box11136_3_gram1_right := by decide +kernel

private def box11136_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram1_left.bind (run row11136Orientation.signs 16 0x40535043435253425042403153bab398b9a754a743766394b374937497434371))).map Grid.toRows)
private def box11136_3_gram2_run0 : Option (Grid 12) := box11136_3_gram2_run0Rows.map Grid.ofRows
private theorem box11136_3_gram2_run0_eq : (box11136_3_gram1_left.bind (run row11136Orientation.signs 16 0x40535043435253425042403153bab398b9a754a743766394b374937497434371)) = box11136_3_gram2_run0 := by decide +kernel

private theorem box11136_3_gram2_run : box11136_3_gram1_left.bind (run row11136Orientation.signs 16 0x40535043435253425042403153bab398b9a754a743766394b374937497434371) = box11136_3_gram2_run0 :=
  box11136_3_gram2_run0_eq

def box11136_3_gram2 : Tree 12 := .close 16 0x40535043435253425042403153bab398b9a754a743766394b374937497434371
private theorem box11136_3_gram2_checked : box11136_3_gram2.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box11136_3_gram2_run (by decide +kernel)

private def box11136_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram1_right.bind (run row11136Orientation.signs 32 0x312032a882b621b6b1868694b183b34281428241213032a8b698a39784b682b684968296a2b5b174b964a964b2548193924386a993a8b698b9a7b4a754a7a697a3974397a67491749764))).map Grid.toRows)
private def box11136_3_gram3_run0 : Option (Grid 12) := box11136_3_gram3_run0Rows.map Grid.ofRows
private theorem box11136_3_gram3_run0_eq : (box11136_3_gram1_right.bind (run row11136Orientation.signs 32 0x312032a882b621b6b1868694b183b34281428241213032a8b698a39784b682b684968296a2b5b174b964a964b2548193924386a993a8b698b9a7b4a754a7a697a3974397a67491749764)) = box11136_3_gram3_run0 := by decide +kernel

private def box11136_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram3_run0.bind (run row11136Orientation.signs 5 0x312032a882b621b6b186))).map Grid.toRows)
private def box11136_3_gram3_run32 : Option (Grid 12) := box11136_3_gram3_run32Rows.map Grid.ofRows
private theorem box11136_3_gram3_run32_eq : (box11136_3_gram3_run0.bind (run row11136Orientation.signs 5 0x312032a882b621b6b186)) = box11136_3_gram3_run32 := by decide +kernel

private theorem box11136_3_gram3_run : box11136_3_gram1_right.bind (run row11136Orientation.signs 37 0x312032a882b621b6b1868694b183b34281428241213032a8b698a39784b682b684968296a2b5b174b964a964b2548193924386a993a8b698b9a7b4a754a7a697a3974397a67491749764) = box11136_3_gram3_run32 :=
  run_from_eq row11136Orientation.signs 32 5 0x312032a882b621b6b1868694b183b34281428241213032a8b698a39784b682b684968296a2b5b174b964a964b2548193924386a993a8b698b9a7b4a754a7a697a3974397a67491749764 box11136_3_gram3_run0_eq (box11136_3_gram3_run32_eq)

def box11136_3_gram3 : Tree 12 := .close 37 0x312032a882b621b6b1868694b183b34281428241213032a8b698a39784b682b684968296a2b5b174b964a964b2548193924386a993a8b698b9a7b4a754a7a697a3974397a67491749764
private theorem box11136_3_gram3_checked : box11136_3_gram3.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box11136_3_gram3_run (by decide +kernel)

def box11136_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-167234068039000) box11136_3_gram2 box11136_3_gram3
private theorem box11136_3_gram1_checked : box11136_3_gram1.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box11136_3_gram1_run box11136_3_gram1_left_eq box11136_3_gram1_right_eq box11136_3_gram2_checked box11136_3_gram3_checked

private def box11136_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram0_right.bind (run row11136Orientation.signs 7 0x74b6b6a7a675a67465a774b6a674))).map Grid.toRows)
private def box11136_3_gram4_run0 : Option (Grid 12) := box11136_3_gram4_run0Rows.map Grid.ofRows
private theorem box11136_3_gram4_run0_eq : (box11136_3_gram0_right.bind (run row11136Orientation.signs 7 0x74b6b6a7a675a67465a774b6a674)) = box11136_3_gram4_run0 := by decide +kernel

private theorem box11136_3_gram4_run : box11136_3_gram0_right.bind (run row11136Orientation.signs 7 0x74b6b6a7a675a67465a774b6a674) = box11136_3_gram4_run0 :=
  box11136_3_gram4_run0_eq

private def box11136_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram4_run0 0 0 4 7 (-96667970840770) false).map Grid.toRows)
private def box11136_3_gram4_left : Option (Grid 12) := box11136_3_gram4_leftRows.map Grid.ofRows
private theorem box11136_3_gram4_left_eq : splitChild? row11136Orientation.signs box11136_3_gram4_run0 0 0 4 7 (-96667970840770) false = box11136_3_gram4_left := by decide +kernel

private def box11136_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11136Orientation.signs box11136_3_gram4_run0 0 0 4 7 (-96667970840770) true).map Grid.toRows)
private def box11136_3_gram4_right : Option (Grid 12) := box11136_3_gram4_rightRows.map Grid.ofRows
private theorem box11136_3_gram4_right_eq : splitChild? row11136Orientation.signs box11136_3_gram4_run0 0 0 4 7 (-96667970840770) true = box11136_3_gram4_right := by decide +kernel

private def box11136_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram4_left.bind (run row11136Orientation.signs 8 0xb476b698b964b698b9a7b4a7a9649764))).map Grid.toRows)
private def box11136_3_gram5_run0 : Option (Grid 12) := box11136_3_gram5_run0Rows.map Grid.ofRows
private theorem box11136_3_gram5_run0_eq : (box11136_3_gram4_left.bind (run row11136Orientation.signs 8 0xb476b698b964b698b9a7b4a7a9649764)) = box11136_3_gram5_run0 := by decide +kernel

private theorem box11136_3_gram5_run : box11136_3_gram4_left.bind (run row11136Orientation.signs 8 0xb476b698b964b698b9a7b4a7a9649764) = box11136_3_gram5_run0 :=
  box11136_3_gram5_run0_eq

def box11136_3_gram5 : Tree 12 := .close 8 0xb476b698b964b698b9a7b4a7a9649764
private theorem box11136_3_gram5_checked : box11136_3_gram5.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box11136_3_gram5_run (by decide +kernel)

private def box11136_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11136_3_gram4_right.bind (run row11136Orientation.signs 14 0x321032a993a8a3972196a27661a4a194a67492749174a96497647264))).map Grid.toRows)
private def box11136_3_gram6_run0 : Option (Grid 12) := box11136_3_gram6_run0Rows.map Grid.ofRows
private theorem box11136_3_gram6_run0_eq : (box11136_3_gram4_right.bind (run row11136Orientation.signs 14 0x321032a993a8a3972196a27661a4a194a67492749174a96497647264)) = box11136_3_gram6_run0 := by decide +kernel

private theorem box11136_3_gram6_run : box11136_3_gram4_right.bind (run row11136Orientation.signs 14 0x321032a993a8a3972196a27661a4a194a67492749174a96497647264) = box11136_3_gram6_run0 :=
  box11136_3_gram6_run0_eq

def box11136_3_gram6 : Tree 12 := .close 14 0x321032a993a8a3972196a27661a4a194a67492749174a96497647264
private theorem box11136_3_gram6_checked : box11136_3_gram6.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box11136_3_gram6_run (by decide +kernel)

def box11136_3_gram4 : Tree 12 := .split 7 0x74b6b6a7a675a67465a774b6a674 4 7 (-96667970840770) box11136_3_gram5 box11136_3_gram6
private theorem box11136_3_gram4_checked : box11136_3_gram4.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box11136_3_gram4_run box11136_3_gram4_left_eq box11136_3_gram4_right_eq box11136_3_gram5_checked box11136_3_gram6_checked

def box11136_3_gram0 : Tree 12 := .split 7 0x321054b62140402186b993a853a7 4 7 (-128094201590957) box11136_3_gram1 box11136_3_gram4
private theorem box11136_3_gram0_checked : box11136_3_gram0.checkToFrom row11136Orientation.signs (fun _ => false) box11136_3_start = true :=
  Tree.checkToFrom_split_eq box11136_3_gram0_run box11136_3_gram0_left_eq box11136_3_gram0_right_eq box11136_3_gram1_checked box11136_3_gram4_checked

def box11136_3 : CoherenceTree 12 := .box box11136_3_gram0

theorem box11136_3_checked : box11136_3.withAngles row11136Pattern row11136Orientation.signs row11136Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11136Pattern) (s := row11136Orientation.signs) (cuts := row11136Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11136_3_gram0)
    box11136_3_start_eq box11136_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
