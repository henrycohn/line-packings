module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box12076_12_start : Option (Grid 12) := box12076_12_startRows.map Grid.ofRows
private theorem box12076_12_start_eq : (some (angleStart row12076Pattern row12076Cuts (208221114021707, 208590549928640))) = box12076_12_start := by decide +kernel

private def box12076_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_start.bind (run row12076Orientation.signs 7 0x61302130a3b73260a17472636032))).map Grid.toRows)
private def box12076_12_gram0_run0 : Option (Grid 12) := box12076_12_gram0_run0Rows.map Grid.ofRows
private theorem box12076_12_gram0_run0_eq : (box12076_12_start.bind (run row12076Orientation.signs 7 0x61302130a3b73260a17472636032)) = box12076_12_gram0_run0 := by decide +kernel

private theorem box12076_12_gram0_run : box12076_12_start.bind (run row12076Orientation.signs 7 0x61302130a3b73260a17472636032) = box12076_12_gram0_run0 :=
  box12076_12_gram0_run0_eq

private def box12076_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram0_run0 0 0 6 10 (-117589355706549) false).map Grid.toRows)
private def box12076_12_gram0_left : Option (Grid 12) := box12076_12_gram0_leftRows.map Grid.ofRows
private theorem box12076_12_gram0_left_eq : splitChild? row12076Orientation.signs box12076_12_gram0_run0 0 0 6 10 (-117589355706549) false = box12076_12_gram0_left := by decide +kernel

private def box12076_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram0_run0 0 0 6 10 (-117589355706549) true).map Grid.toRows)
private def box12076_12_gram0_right : Option (Grid 12) := box12076_12_gram0_rightRows.map Grid.ofRows
private theorem box12076_12_gram0_right_eq : splitChild? row12076Orientation.signs box12076_12_gram0_run0 0 0 6 10 (-117589355706549) true = box12076_12_gram0_right := by decide +kernel

private def box12076_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba))).map Grid.toRows)
private def box12076_12_gram1_run0 : Option (Grid 12) := box12076_12_gram1_run0Rows.map Grid.ofRows
private theorem box12076_12_gram1_run0_eq : (box12076_12_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba)) = box12076_12_gram1_run0 := by decide +kernel

private theorem box12076_12_gram1_run : box12076_12_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba) = box12076_12_gram1_run0 :=
  box12076_12_gram1_run0_eq

def box12076_12_gram1 : Tree 12 := .close 5 0xa7b6a6b776baa6b776ba
private theorem box12076_12_gram1_checked : box12076_12_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram1_run (by decide +kernel)

private theorem box12076_12_gram2_run : box12076_12_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram0_right

private def box12076_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram0_right 0 0 8 10 (-102363927392846) false).map Grid.toRows)
private def box12076_12_gram2_left : Option (Grid 12) := box12076_12_gram2_leftRows.map Grid.ofRows
private theorem box12076_12_gram2_left_eq : splitChild? row12076Orientation.signs box12076_12_gram0_right 0 0 8 10 (-102363927392846) false = box12076_12_gram2_left := by decide +kernel

private def box12076_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram0_right 0 0 8 10 (-102363927392846) true).map Grid.toRows)
private def box12076_12_gram2_right : Option (Grid 12) := box12076_12_gram2_rightRows.map Grid.ofRows
private theorem box12076_12_gram2_right_eq : splitChild? row12076Orientation.signs box12076_12_gram0_right 0 0 8 10 (-102363927392846) true = box12076_12_gram2_right := by decide +kernel

private def box12076_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8))).map Grid.toRows)
private def box12076_12_gram3_run0 : Option (Grid 12) := box12076_12_gram3_run0Rows.map Grid.ofRows
private theorem box12076_12_gram3_run0_eq : (box12076_12_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8)) = box12076_12_gram3_run0 := by decide +kernel

private theorem box12076_12_gram3_run : box12076_12_gram2_left.bind (run row12076Orientation.signs 1 0xb4a8) = box12076_12_gram3_run0 :=
  box12076_12_gram3_run0_eq

private def box12076_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram3_run0 0 0 6 10 (-72088758595504) false).map Grid.toRows)
private def box12076_12_gram3_left : Option (Grid 12) := box12076_12_gram3_leftRows.map Grid.ofRows
private theorem box12076_12_gram3_left_eq : splitChild? row12076Orientation.signs box12076_12_gram3_run0 0 0 6 10 (-72088758595504) false = box12076_12_gram3_left := by decide +kernel

private def box12076_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram3_run0 0 0 6 10 (-72088758595504) true).map Grid.toRows)
private def box12076_12_gram3_right : Option (Grid 12) := box12076_12_gram3_rightRows.map Grid.ofRows
private theorem box12076_12_gram3_right_eq : splitChild? row12076Orientation.signs box12076_12_gram3_run0 0 0 6 10 (-72088758595504) true = box12076_12_gram3_right := by decide +kernel

private def box12076_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386))).map Grid.toRows)
private def box12076_12_gram4_run0 : Option (Grid 12) := box12076_12_gram4_run0Rows.map Grid.ofRows
private theorem box12076_12_gram4_run0_eq : (box12076_12_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386)) = box12076_12_gram4_run0 := by decide +kernel

private theorem box12076_12_gram4_run : box12076_12_gram3_left.bind (run row12076Orientation.signs 3 0xa67376baa386) = box12076_12_gram4_run0 :=
  box12076_12_gram4_run0_eq

def box12076_12_gram4 : Tree 12 := .close 3 0xa67376baa386
private theorem box12076_12_gram4_checked : box12076_12_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram4_run (by decide +kernel)

private def box12076_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram3_right.bind (run row12076Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box12076_12_gram5_run0 : Option (Grid 12) := box12076_12_gram5_run0Rows.map Grid.ofRows
private theorem box12076_12_gram5_run0_eq : (box12076_12_gram3_right.bind (run row12076Orientation.signs 1 0x82a6)) = box12076_12_gram5_run0 := by decide +kernel

private theorem box12076_12_gram5_run : box12076_12_gram3_right.bind (run row12076Orientation.signs 1 0x82a6) = box12076_12_gram5_run0 :=
  box12076_12_gram5_run0_eq

private def box12076_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram5_run0 0 0 8 10 (-133003127764581) false).map Grid.toRows)
private def box12076_12_gram5_left : Option (Grid 12) := box12076_12_gram5_leftRows.map Grid.ofRows
private theorem box12076_12_gram5_left_eq : splitChild? row12076Orientation.signs box12076_12_gram5_run0 0 0 8 10 (-133003127764581) false = box12076_12_gram5_left := by decide +kernel

private def box12076_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram5_run0 0 0 8 10 (-133003127764581) true).map Grid.toRows)
private def box12076_12_gram5_right : Option (Grid 12) := box12076_12_gram5_rightRows.map Grid.ofRows
private theorem box12076_12_gram5_right_eq : splitChild? row12076Orientation.signs box12076_12_gram5_run0 0 0 8 10 (-133003127764581) true = box12076_12_gram5_right := by decide +kernel

private def box12076_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram5_left.bind (run row12076Orientation.signs 30 0x312032a621a6a2856194a6836173a16391a263a86498a3b7b3a7a89684969286a2856194a17391a264a86498a3b7b3a782a6a986a38684a582a5a285))).map Grid.toRows)
private def box12076_12_gram6_run0 : Option (Grid 12) := box12076_12_gram6_run0Rows.map Grid.ofRows
private theorem box12076_12_gram6_run0_eq : (box12076_12_gram5_left.bind (run row12076Orientation.signs 30 0x312032a621a6a2856194a6836173a16391a263a86498a3b7b3a7a89684969286a2856194a17391a264a86498a3b7b3a782a6a986a38684a582a5a285)) = box12076_12_gram6_run0 := by decide +kernel

private theorem box12076_12_gram6_run : box12076_12_gram5_left.bind (run row12076Orientation.signs 30 0x312032a621a6a2856194a6836173a16391a263a86498a3b7b3a7a89684969286a2856194a17391a264a86498a3b7b3a782a6a986a38684a582a5a285) = box12076_12_gram6_run0 :=
  box12076_12_gram6_run0_eq

def box12076_12_gram6 : Tree 12 := .close 30 0x312032a621a6a2856194a6836173a16391a263a86498a3b7b3a7a89684969286a2856194a17391a264a86498a3b7b3a782a6a986a38684a582a5a285
private theorem box12076_12_gram6_checked : box12076_12_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram6_run (by decide +kernel)

private theorem box12076_12_gram7_run : box12076_12_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram5_right

private def box12076_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram5_right 0 0 6 10 (-49338460039981) false).map Grid.toRows)
private def box12076_12_gram7_left : Option (Grid 12) := box12076_12_gram7_leftRows.map Grid.ofRows
private theorem box12076_12_gram7_left_eq : splitChild? row12076Orientation.signs box12076_12_gram5_right 0 0 6 10 (-49338460039981) false = box12076_12_gram7_left := by decide +kernel

private def box12076_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram5_right 0 0 6 10 (-49338460039981) true).map Grid.toRows)
private def box12076_12_gram7_right : Option (Grid 12) := box12076_12_gram7_rightRows.map Grid.ofRows
private theorem box12076_12_gram7_right_eq : splitChild? row12076Orientation.signs box12076_12_gram5_right 0 0 6 10 (-49338460039981) true = box12076_12_gram7_right := by decide +kernel

private def box12076_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram7_left.bind (run row12076Orientation.signs 28 0xa096a98690a46074a6b376a3a073a9637063a0436043603290314031326043ba6498b3a763a7b3a693a68496a986a386a376603276ba64a8))).map Grid.toRows)
private def box12076_12_gram8_run0 : Option (Grid 12) := box12076_12_gram8_run0Rows.map Grid.ofRows
private theorem box12076_12_gram8_run0_eq : (box12076_12_gram7_left.bind (run row12076Orientation.signs 28 0xa096a98690a46074a6b376a3a073a9637063a0436043603290314031326043ba6498b3a763a7b3a693a68496a986a386a376603276ba64a8)) = box12076_12_gram8_run0 := by decide +kernel

private theorem box12076_12_gram8_run : box12076_12_gram7_left.bind (run row12076Orientation.signs 28 0xa096a98690a46074a6b376a3a073a9637063a0436043603290314031326043ba6498b3a763a7b3a693a68496a986a386a376603276ba64a8) = box12076_12_gram8_run0 :=
  box12076_12_gram8_run0_eq

def box12076_12_gram8 : Tree 12 := .close 28 0xa096a98690a46074a6b376a3a073a9637063a0436043603290314031326043ba6498b3a763a7b3a693a68496a986a386a376603276ba64a8
private theorem box12076_12_gram8_checked : box12076_12_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram8_run (by decide +kernel)

private def box12076_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram7_right.bind (run row12076Orientation.signs 2 0xa28582a6))).map Grid.toRows)
private def box12076_12_gram9_run0 : Option (Grid 12) := box12076_12_gram9_run0Rows.map Grid.ofRows
private theorem box12076_12_gram9_run0_eq : (box12076_12_gram7_right.bind (run row12076Orientation.signs 2 0xa28582a6)) = box12076_12_gram9_run0 := by decide +kernel

private theorem box12076_12_gram9_run : box12076_12_gram7_right.bind (run row12076Orientation.signs 2 0xa28582a6) = box12076_12_gram9_run0 :=
  box12076_12_gram9_run0_eq

private def box12076_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram9_run0 0 0 8 10 (-117683527578714) false).map Grid.toRows)
private def box12076_12_gram9_left : Option (Grid 12) := box12076_12_gram9_leftRows.map Grid.ofRows
private theorem box12076_12_gram9_left_eq : splitChild? row12076Orientation.signs box12076_12_gram9_run0 0 0 8 10 (-117683527578714) false = box12076_12_gram9_left := by decide +kernel

private def box12076_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram9_run0 0 0 8 10 (-117683527578714) true).map Grid.toRows)
private def box12076_12_gram9_right : Option (Grid 12) := box12076_12_gram9_rightRows.map Grid.ofRows
private theorem box12076_12_gram9_right_eq : splitChild? row12076Orientation.signs box12076_12_gram9_run0 0 0 8 10 (-117683527578714) true = box12076_12_gram9_right := by decide +kernel

private def box12076_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram9_left.bind (run row12076Orientation.signs 21 0xa163213063a832a8a3b7b3a7a3b7b3a792a6a285619491a264a964a8a3b7b3a792a682a6a986a386a285))).map Grid.toRows)
private def box12076_12_gram10_run0 : Option (Grid 12) := box12076_12_gram10_run0Rows.map Grid.ofRows
private theorem box12076_12_gram10_run0_eq : (box12076_12_gram9_left.bind (run row12076Orientation.signs 21 0xa163213063a832a8a3b7b3a7a3b7b3a792a6a285619491a264a964a8a3b7b3a792a682a6a986a386a285)) = box12076_12_gram10_run0 := by decide +kernel

private theorem box12076_12_gram10_run : box12076_12_gram9_left.bind (run row12076Orientation.signs 21 0xa163213063a832a8a3b7b3a7a3b7b3a792a6a285619491a264a964a8a3b7b3a792a682a6a986a386a285) = box12076_12_gram10_run0 :=
  box12076_12_gram10_run0_eq

private def box12076_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram10_run0 0 0 6 10 (-37963310762220) false).map Grid.toRows)
private def box12076_12_gram10_left : Option (Grid 12) := box12076_12_gram10_leftRows.map Grid.ofRows
private theorem box12076_12_gram10_left_eq : splitChild? row12076Orientation.signs box12076_12_gram10_run0 0 0 6 10 (-37963310762220) false = box12076_12_gram10_left := by decide +kernel

private def box12076_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram10_run0 0 0 6 10 (-37963310762220) true).map Grid.toRows)
private def box12076_12_gram10_right : Option (Grid 12) := box12076_12_gram10_rightRows.map Grid.ofRows
private theorem box12076_12_gram10_right_eq : splitChild? row12076Orientation.signs box12076_12_gram10_run0 0 0 6 10 (-37963310762220) true = box12076_12_gram10_right := by decide +kernel

private def box12076_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram10_left.bind (run row12076Orientation.signs 3 0x63a7a38676ba))).map Grid.toRows)
private def box12076_12_gram11_run0 : Option (Grid 12) := box12076_12_gram11_run0Rows.map Grid.ofRows
private theorem box12076_12_gram11_run0_eq : (box12076_12_gram10_left.bind (run row12076Orientation.signs 3 0x63a7a38676ba)) = box12076_12_gram11_run0 := by decide +kernel

private theorem box12076_12_gram11_run : box12076_12_gram10_left.bind (run row12076Orientation.signs 3 0x63a7a38676ba) = box12076_12_gram11_run0 :=
  box12076_12_gram11_run0_eq

def box12076_12_gram11 : Tree 12 := .close 3 0x63a7a38676ba
private theorem box12076_12_gram11_checked : box12076_12_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram11_run (by decide +kernel)

private def box12076_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram10_right.bind (run row12076Orientation.signs 14 0xa19491a2a192213032a8a3b7b3a792a682a632a6a986a386a16391a2))).map Grid.toRows)
private def box12076_12_gram12_run0 : Option (Grid 12) := box12076_12_gram12_run0Rows.map Grid.ofRows
private theorem box12076_12_gram12_run0_eq : (box12076_12_gram10_right.bind (run row12076Orientation.signs 14 0xa19491a2a192213032a8a3b7b3a792a682a632a6a986a386a16391a2)) = box12076_12_gram12_run0 := by decide +kernel

private theorem box12076_12_gram12_run : box12076_12_gram10_right.bind (run row12076Orientation.signs 14 0xa19491a2a192213032a8a3b7b3a792a682a632a6a986a386a16391a2) = box12076_12_gram12_run0 :=
  box12076_12_gram12_run0_eq

def box12076_12_gram12 : Tree 12 := .close 14 0xa19491a2a192213032a8a3b7b3a792a682a632a6a986a386a16391a2
private theorem box12076_12_gram12_checked : box12076_12_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram12_run (by decide +kernel)

def box12076_12_gram10 : Tree 12 := .split 21 0xa163213063a832a8a3b7b3a7a3b7b3a792a6a285619491a264a964a8a3b7b3a792a682a6a986a386a285 6 10 (-37963310762220) box12076_12_gram11 box12076_12_gram12
private theorem box12076_12_gram10_checked : box12076_12_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram10_run box12076_12_gram10_left_eq box12076_12_gram10_right_eq box12076_12_gram11_checked box12076_12_gram12_checked

private def box12076_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram9_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_12_gram13_run0 : Option (Grid 12) := box12076_12_gram13_run0Rows.map Grid.ofRows
private theorem box12076_12_gram13_run0_eq : (box12076_12_gram9_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_12_gram13_run0 := by decide +kernel

private theorem box12076_12_gram13_run : box12076_12_gram9_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_12_gram13_run0 :=
  box12076_12_gram13_run0_eq

private def box12076_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram13_run0 0 0 6 10 (-37963310762220) false).map Grid.toRows)
private def box12076_12_gram13_left : Option (Grid 12) := box12076_12_gram13_leftRows.map Grid.ofRows
private theorem box12076_12_gram13_left_eq : splitChild? row12076Orientation.signs box12076_12_gram13_run0 0 0 6 10 (-37963310762220) false = box12076_12_gram13_left := by decide +kernel

private def box12076_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram13_run0 0 0 6 10 (-37963310762220) true).map Grid.toRows)
private def box12076_12_gram13_right : Option (Grid 12) := box12076_12_gram13_rightRows.map Grid.ofRows
private theorem box12076_12_gram13_right_eq : splitChild? row12076Orientation.signs box12076_12_gram13_run0 0 0 6 10 (-37963310762220) true = box12076_12_gram13_right := by decide +kernel

private def box12076_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram13_left.bind (run row12076Orientation.signs 22 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28597ba76ba64a982a6a986a386))).map Grid.toRows)
private def box12076_12_gram14_run0 : Option (Grid 12) := box12076_12_gram14_run0Rows.map Grid.ofRows
private theorem box12076_12_gram14_run0_eq : (box12076_12_gram13_left.bind (run row12076Orientation.signs 22 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28597ba76ba64a982a6a986a386)) = box12076_12_gram14_run0 := by decide +kernel

private theorem box12076_12_gram14_run : box12076_12_gram13_left.bind (run row12076Orientation.signs 22 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28597ba76ba64a982a6a986a386) = box12076_12_gram14_run0 :=
  box12076_12_gram14_run0_eq

def box12076_12_gram14 : Tree 12 := .close 22 0x2041423140312130321043bab3a74297219797a672a632a642969286a376a28597ba76ba64a982a6a986a386
private theorem box12076_12_gram14_checked : box12076_12_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram14_run (by decide +kernel)

private def box12076_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram13_right.bind (run row12076Orientation.signs 22 0x6471764161a961a791a6a164617272a67295a28561a4a194617391a297ba76ba64a975a8b9a692a682a6a986))).map Grid.toRows)
private def box12076_12_gram15_run0 : Option (Grid 12) := box12076_12_gram15_run0Rows.map Grid.ofRows
private theorem box12076_12_gram15_run0_eq : (box12076_12_gram13_right.bind (run row12076Orientation.signs 22 0x6471764161a961a791a6a164617272a67295a28561a4a194617391a297ba76ba64a975a8b9a692a682a6a986)) = box12076_12_gram15_run0 := by decide +kernel

private theorem box12076_12_gram15_run : box12076_12_gram13_right.bind (run row12076Orientation.signs 22 0x6471764161a961a791a6a164617272a67295a28561a4a194617391a297ba76ba64a975a8b9a692a682a6a986) = box12076_12_gram15_run0 :=
  box12076_12_gram15_run0_eq

def box12076_12_gram15 : Tree 12 := .close 22 0x6471764161a961a791a6a164617272a67295a28561a4a194617391a297ba76ba64a975a8b9a692a682a6a986
private theorem box12076_12_gram15_checked : box12076_12_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram15_run (by decide +kernel)

def box12076_12_gram13 : Tree 12 := .split 1 0x87ba 6 10 (-37963310762220) box12076_12_gram14 box12076_12_gram15
private theorem box12076_12_gram13_checked : box12076_12_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram13_run box12076_12_gram13_left_eq box12076_12_gram13_right_eq box12076_12_gram14_checked box12076_12_gram15_checked

def box12076_12_gram9 : Tree 12 := .split 2 0xa28582a6 8 10 (-117683527578714) box12076_12_gram10 box12076_12_gram13
private theorem box12076_12_gram9_checked : box12076_12_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram9_run box12076_12_gram9_left_eq box12076_12_gram9_right_eq box12076_12_gram10_checked box12076_12_gram13_checked

def box12076_12_gram7 : Tree 12 := .split 0 0x0 6 10 (-49338460039981) box12076_12_gram8 box12076_12_gram9
private theorem box12076_12_gram7_checked : box12076_12_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram7_run box12076_12_gram7_left_eq box12076_12_gram7_right_eq box12076_12_gram8_checked box12076_12_gram9_checked

def box12076_12_gram5 : Tree 12 := .split 1 0x82a6 8 10 (-133003127764581) box12076_12_gram6 box12076_12_gram7
private theorem box12076_12_gram5_checked : box12076_12_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram5_run box12076_12_gram5_left_eq box12076_12_gram5_right_eq box12076_12_gram6_checked box12076_12_gram7_checked

def box12076_12_gram3 : Tree 12 := .split 1 0xb4a8 6 10 (-72088758595504) box12076_12_gram4 box12076_12_gram5
private theorem box12076_12_gram3_checked : box12076_12_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram3_run box12076_12_gram3_left_eq box12076_12_gram3_right_eq box12076_12_gram4_checked box12076_12_gram5_checked

private theorem box12076_12_gram16_run : box12076_12_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram2_right

private def box12076_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram2_right 0 0 6 10 (-72088758595504) false).map Grid.toRows)
private def box12076_12_gram16_left : Option (Grid 12) := box12076_12_gram16_leftRows.map Grid.ofRows
private theorem box12076_12_gram16_left_eq : splitChild? row12076Orientation.signs box12076_12_gram2_right 0 0 6 10 (-72088758595504) false = box12076_12_gram16_left := by decide +kernel

private def box12076_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram2_right 0 0 6 10 (-72088758595504) true).map Grid.toRows)
private def box12076_12_gram16_right : Option (Grid 12) := box12076_12_gram16_rightRows.map Grid.ofRows
private theorem box12076_12_gram16_right_eq : splitChild? row12076Orientation.signs box12076_12_gram2_right 0 0 6 10 (-72088758595504) true = box12076_12_gram16_right := by decide +kernel

private def box12076_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram16_left.bind (run row12076Orientation.signs 1 0x76ba))).map Grid.toRows)
private def box12076_12_gram17_run0 : Option (Grid 12) := box12076_12_gram17_run0Rows.map Grid.ofRows
private theorem box12076_12_gram17_run0_eq : (box12076_12_gram16_left.bind (run row12076Orientation.signs 1 0x76ba)) = box12076_12_gram17_run0 := by decide +kernel

private theorem box12076_12_gram17_run : box12076_12_gram16_left.bind (run row12076Orientation.signs 1 0x76ba) = box12076_12_gram17_run0 :=
  box12076_12_gram17_run0_eq

private def box12076_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram17_run0 0 0 8 10 (-64476044438652) false).map Grid.toRows)
private def box12076_12_gram17_left : Option (Grid 12) := box12076_12_gram17_leftRows.map Grid.ofRows
private theorem box12076_12_gram17_left_eq : splitChild? row12076Orientation.signs box12076_12_gram17_run0 0 0 8 10 (-64476044438652) false = box12076_12_gram17_left := by decide +kernel

private def box12076_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram17_run0 0 0 8 10 (-64476044438652) true).map Grid.toRows)
private def box12076_12_gram17_right : Option (Grid 12) := box12076_12_gram17_rightRows.map Grid.ofRows
private theorem box12076_12_gram17_right_eq : splitChild? row12076Orientation.signs box12076_12_gram17_run0 0 0 8 10 (-64476044438652) true = box12076_12_gram17_right := by decide +kernel

private theorem box12076_12_gram18_run : box12076_12_gram17_left.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram17_left :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram17_left

private def box12076_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram17_left 0 0 6 10 (-94839057151027) false).map Grid.toRows)
private def box12076_12_gram18_left : Option (Grid 12) := box12076_12_gram18_leftRows.map Grid.ofRows
private theorem box12076_12_gram18_left_eq : splitChild? row12076Orientation.signs box12076_12_gram17_left 0 0 6 10 (-94839057151027) false = box12076_12_gram18_left := by decide +kernel

private def box12076_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram17_left 0 0 6 10 (-94839057151027) true).map Grid.toRows)
private def box12076_12_gram18_right : Option (Grid 12) := box12076_12_gram18_rightRows.map Grid.ofRows
private theorem box12076_12_gram18_right_eq : splitChild? row12076Orientation.signs box12076_12_gram17_left 0 0 6 10 (-94839057151027) true = box12076_12_gram18_right := by decide +kernel

private def box12076_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram18_left.bind (run row12076Orientation.signs 5 0x63bab3a7b3a6a386a376))).map Grid.toRows)
private def box12076_12_gram19_run0 : Option (Grid 12) := box12076_12_gram19_run0Rows.map Grid.ofRows
private theorem box12076_12_gram19_run0_eq : (box12076_12_gram18_left.bind (run row12076Orientation.signs 5 0x63bab3a7b3a6a386a376)) = box12076_12_gram19_run0 := by decide +kernel

private theorem box12076_12_gram19_run : box12076_12_gram18_left.bind (run row12076Orientation.signs 5 0x63bab3a7b3a6a386a376) = box12076_12_gram19_run0 :=
  box12076_12_gram19_run0_eq

def box12076_12_gram19 : Tree 12 := .close 5 0x63bab3a7b3a6a386a376
private theorem box12076_12_gram19_checked : box12076_12_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram19_run (by decide +kernel)

private def box12076_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram18_right.bind (run row12076Orientation.signs 20 0x9721213032102197917497838763938687a363a8a37663a897a693a672a6a37676ba97b6b9a6a986))).map Grid.toRows)
private def box12076_12_gram20_run0 : Option (Grid 12) := box12076_12_gram20_run0Rows.map Grid.ofRows
private theorem box12076_12_gram20_run0_eq : (box12076_12_gram18_right.bind (run row12076Orientation.signs 20 0x9721213032102197917497838763938687a363a8a37663a897a693a672a6a37676ba97b6b9a6a986)) = box12076_12_gram20_run0 := by decide +kernel

private theorem box12076_12_gram20_run : box12076_12_gram18_right.bind (run row12076Orientation.signs 20 0x9721213032102197917497838763938687a363a8a37663a897a693a672a6a37676ba97b6b9a6a986) = box12076_12_gram20_run0 :=
  box12076_12_gram20_run0_eq

def box12076_12_gram20 : Tree 12 := .close 20 0x9721213032102197917497838763938687a363a8a37663a897a693a672a6a37676ba97b6b9a6a986
private theorem box12076_12_gram20_checked : box12076_12_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram20_run (by decide +kernel)

def box12076_12_gram18 : Tree 12 := .split 0 0x0 6 10 (-94839057151027) box12076_12_gram19 box12076_12_gram20
private theorem box12076_12_gram18_checked : box12076_12_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram18_run box12076_12_gram18_left_eq box12076_12_gram18_right_eq box12076_12_gram19_checked box12076_12_gram20_checked

private def box12076_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram17_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_12_gram21_run0 : Option (Grid 12) := box12076_12_gram21_run0Rows.map Grid.ofRows
private theorem box12076_12_gram21_run0_eq : (box12076_12_gram17_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_12_gram21_run0 := by decide +kernel

private theorem box12076_12_gram21_run : box12076_12_gram17_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_12_gram21_run0 :=
  box12076_12_gram21_run0_eq

private def box12076_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram21_run0 0 0 6 10 (-94839057151027) false).map Grid.toRows)
private def box12076_12_gram21_left : Option (Grid 12) := box12076_12_gram21_leftRows.map Grid.ofRows
private theorem box12076_12_gram21_left_eq : splitChild? row12076Orientation.signs box12076_12_gram21_run0 0 0 6 10 (-94839057151027) false = box12076_12_gram21_left := by decide +kernel

private def box12076_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram21_run0 0 0 6 10 (-94839057151027) true).map Grid.toRows)
private def box12076_12_gram21_right : Option (Grid 12) := box12076_12_gram21_rightRows.map Grid.ofRows
private theorem box12076_12_gram21_right_eq : splitChild? row12076Orientation.signs box12076_12_gram21_run0 0 0 6 10 (-94839057151027) true = box12076_12_gram21_right := by decide +kernel

private def box12076_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram21_left.bind (run row12076Orientation.signs 30 0x602161a7219772a69286a19482a3978391726172a1329741a6b793a672a6a37697839172213076ba32a897b6b9a697a693a672a6a986a37682a5a263))).map Grid.toRows)
private def box12076_12_gram22_run0 : Option (Grid 12) := box12076_12_gram22_run0Rows.map Grid.ofRows
private theorem box12076_12_gram22_run0_eq : (box12076_12_gram21_left.bind (run row12076Orientation.signs 30 0x602161a7219772a69286a19482a3978391726172a1329741a6b793a672a6a37697839172213076ba32a897b6b9a697a693a672a6a986a37682a5a263)) = box12076_12_gram22_run0 := by decide +kernel

private theorem box12076_12_gram22_run : box12076_12_gram21_left.bind (run row12076Orientation.signs 30 0x602161a7219772a69286a19482a3978391726172a1329741a6b793a672a6a37697839172213076ba32a897b6b9a697a693a672a6a986a37682a5a263) = box12076_12_gram22_run0 :=
  box12076_12_gram22_run0_eq

def box12076_12_gram22 : Tree 12 := .close 30 0x602161a7219772a69286a19482a3978391726172a1329741a6b793a672a6a37697839172213076ba32a897b6b9a697a693a672a6a986a37682a5a263
private theorem box12076_12_gram22_checked : box12076_12_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram22_run (by decide +kernel)

private def box12076_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986))).map Grid.toRows)
private def box12076_12_gram23_run0 : Option (Grid 12) := box12076_12_gram23_run0Rows.map Grid.ofRows
private theorem box12076_12_gram23_run0_eq : (box12076_12_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986)) = box12076_12_gram23_run0 := by decide +kernel

private theorem box12076_12_gram23_run : box12076_12_gram21_right.bind (run row12076Orientation.signs 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986) = box12076_12_gram23_run0 :=
  box12076_12_gram23_run0_eq

def box12076_12_gram23 : Tree 12 := .close 12 0x61a761a4a1949172617297a672a676ba64a997b6b9a6a986
private theorem box12076_12_gram23_checked : box12076_12_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram23_run (by decide +kernel)

def box12076_12_gram21 : Tree 12 := .split 1 0x87ba 6 10 (-94839057151027) box12076_12_gram22 box12076_12_gram23
private theorem box12076_12_gram21_checked : box12076_12_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram21_run box12076_12_gram21_left_eq box12076_12_gram21_right_eq box12076_12_gram22_checked box12076_12_gram23_checked

def box12076_12_gram17 : Tree 12 := .split 1 0x76ba 8 10 (-64476044438652) box12076_12_gram18 box12076_12_gram21
private theorem box12076_12_gram17_checked : box12076_12_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram17_run box12076_12_gram17_left_eq box12076_12_gram17_right_eq box12076_12_gram18_checked box12076_12_gram21_checked

private theorem box12076_12_gram24_run : box12076_12_gram16_right.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram16_right :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram16_right

private def box12076_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram16_right 0 0 8 10 (-64476044438652) false).map Grid.toRows)
private def box12076_12_gram24_left : Option (Grid 12) := box12076_12_gram24_leftRows.map Grid.ofRows
private theorem box12076_12_gram24_left_eq : splitChild? row12076Orientation.signs box12076_12_gram16_right 0 0 8 10 (-64476044438652) false = box12076_12_gram24_left := by decide +kernel

private def box12076_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram16_right 0 0 8 10 (-64476044438652) true).map Grid.toRows)
private def box12076_12_gram24_right : Option (Grid 12) := box12076_12_gram24_rightRows.map Grid.ofRows
private theorem box12076_12_gram24_right_eq : splitChild? row12076Orientation.signs box12076_12_gram16_right 0 0 8 10 (-64476044438652) true = box12076_12_gram24_right := by decide +kernel

private theorem box12076_12_gram25_run : box12076_12_gram24_left.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram24_left :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram24_left

private def box12076_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram24_left 0 0 6 10 (-49338460039981) false).map Grid.toRows)
private def box12076_12_gram25_left : Option (Grid 12) := box12076_12_gram25_leftRows.map Grid.ofRows
private theorem box12076_12_gram25_left_eq : splitChild? row12076Orientation.signs box12076_12_gram24_left 0 0 6 10 (-49338460039981) false = box12076_12_gram25_left := by decide +kernel

private def box12076_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram24_left 0 0 6 10 (-49338460039981) true).map Grid.toRows)
private def box12076_12_gram25_right : Option (Grid 12) := box12076_12_gram25_rightRows.map Grid.ofRows
private theorem box12076_12_gram25_right_eq : splitChild? row12076Orientation.signs box12076_12_gram24_left 0 0 6 10 (-49338460039981) true = box12076_12_gram25_right := by decide +kernel

private def box12076_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram25_left.bind (run row12076Orientation.signs 12 0x40314310403193a672a6a376437697ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_12_gram26_run0 : Option (Grid 12) := box12076_12_gram26_run0Rows.map Grid.ofRows
private theorem box12076_12_gram26_run0_eq : (box12076_12_gram25_left.bind (run row12076Orientation.signs 12 0x40314310403193a672a6a376437697ba76ba64a9b9a6a986)) = box12076_12_gram26_run0 := by decide +kernel

private theorem box12076_12_gram26_run : box12076_12_gram25_left.bind (run row12076Orientation.signs 12 0x40314310403193a672a6a376437697ba76ba64a9b9a6a986) = box12076_12_gram26_run0 :=
  box12076_12_gram26_run0_eq

private def box12076_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram26_run0 0 0 8 10 (-83419985915749) false).map Grid.toRows)
private def box12076_12_gram26_left : Option (Grid 12) := box12076_12_gram26_leftRows.map Grid.ofRows
private theorem box12076_12_gram26_left_eq : splitChild? row12076Orientation.signs box12076_12_gram26_run0 0 0 8 10 (-83419985915749) false = box12076_12_gram26_left := by decide +kernel

private def box12076_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram26_run0 0 0 8 10 (-83419985915749) true).map Grid.toRows)
private def box12076_12_gram26_right : Option (Grid 12) := box12076_12_gram26_rightRows.map Grid.ofRows
private theorem box12076_12_gram26_right_eq : splitChild? row12076Orientation.signs box12076_12_gram26_run0 0 0 8 10 (-83419985915749) true = box12076_12_gram26_right := by decide +kernel

private def box12076_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram26_left.bind (run row12076Orientation.signs 16 0x972121303210219772a6a28591749783726387ba63a8b8a697a693a682a6a986))).map Grid.toRows)
private def box12076_12_gram27_run0 : Option (Grid 12) := box12076_12_gram27_run0Rows.map Grid.ofRows
private theorem box12076_12_gram27_run0_eq : (box12076_12_gram26_left.bind (run row12076Orientation.signs 16 0x972121303210219772a6a28591749783726387ba63a8b8a697a693a682a6a986)) = box12076_12_gram27_run0 := by decide +kernel

private theorem box12076_12_gram27_run : box12076_12_gram26_left.bind (run row12076Orientation.signs 16 0x972121303210219772a6a28591749783726387ba63a8b8a697a693a682a6a986) = box12076_12_gram27_run0 :=
  box12076_12_gram27_run0_eq

def box12076_12_gram27 : Tree 12 := .close 16 0x972121303210219772a6a28591749783726387ba63a8b8a697a693a682a6a986
private theorem box12076_12_gram27_checked : box12076_12_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram27_run (by decide +kernel)

private def box12076_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram26_right.bind (run row12076Orientation.signs 23 0x61a771a661a4a1949172617272306130a17661a460747064978360324031431087ba64a997a687a6a98640314310))).map Grid.toRows)
private def box12076_12_gram28_run0 : Option (Grid 12) := box12076_12_gram28_run0Rows.map Grid.ofRows
private theorem box12076_12_gram28_run0_eq : (box12076_12_gram26_right.bind (run row12076Orientation.signs 23 0x61a771a661a4a1949172617272306130a17661a460747064978360324031431087ba64a997a687a6a98640314310)) = box12076_12_gram28_run0 := by decide +kernel

private theorem box12076_12_gram28_run : box12076_12_gram26_right.bind (run row12076Orientation.signs 23 0x61a771a661a4a1949172617272306130a17661a460747064978360324031431087ba64a997a687a6a98640314310) = box12076_12_gram28_run0 :=
  box12076_12_gram28_run0_eq

def box12076_12_gram28 : Tree 12 := .close 23 0x61a771a661a4a1949172617272306130a17661a460747064978360324031431087ba64a997a687a6a98640314310
private theorem box12076_12_gram28_checked : box12076_12_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram28_run (by decide +kernel)

def box12076_12_gram26 : Tree 12 := .split 12 0x40314310403193a672a6a376437697ba76ba64a9b9a6a986 8 10 (-83419985915749) box12076_12_gram27 box12076_12_gram28
private theorem box12076_12_gram26_checked : box12076_12_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram26_run box12076_12_gram26_left_eq box12076_12_gram26_right_eq box12076_12_gram27_checked box12076_12_gram28_checked

private theorem box12076_12_gram29_run : box12076_12_gram25_right.bind (run row12076Orientation.signs 0 0x0) = box12076_12_gram25_right :=
  run_from_zero row12076Orientation.signs 0 box12076_12_gram25_right

private def box12076_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram25_right 0 0 8 10 (-83419985915749) false).map Grid.toRows)
private def box12076_12_gram29_left : Option (Grid 12) := box12076_12_gram29_leftRows.map Grid.ofRows
private theorem box12076_12_gram29_left_eq : splitChild? row12076Orientation.signs box12076_12_gram25_right 0 0 8 10 (-83419985915749) false = box12076_12_gram29_left := by decide +kernel

private def box12076_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram25_right 0 0 8 10 (-83419985915749) true).map Grid.toRows)
private def box12076_12_gram29_right : Option (Grid 12) := box12076_12_gram29_rightRows.map Grid.ofRows
private theorem box12076_12_gram29_right_eq : splitChild? row12076Orientation.signs box12076_12_gram25_right 0 0 8 10 (-83419985915749) true = box12076_12_gram29_right := by decide +kernel

private def box12076_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba))).map Grid.toRows)
private def box12076_12_gram30_run0 : Option (Grid 12) := box12076_12_gram30_run0Rows.map Grid.ofRows
private theorem box12076_12_gram30_run0_eq : (box12076_12_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba)) = box12076_12_gram30_run0 := by decide +kernel

private theorem box12076_12_gram30_run : box12076_12_gram29_left.bind (run row12076Orientation.signs 2 0x75a887ba) = box12076_12_gram30_run0 :=
  box12076_12_gram30_run0_eq

private def box12076_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram30_run0 0 0 6 10 (-37963310762220) false).map Grid.toRows)
private def box12076_12_gram30_left : Option (Grid 12) := box12076_12_gram30_leftRows.map Grid.ofRows
private theorem box12076_12_gram30_left_eq : splitChild? row12076Orientation.signs box12076_12_gram30_run0 0 0 6 10 (-37963310762220) false = box12076_12_gram30_left := by decide +kernel

private def box12076_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram30_run0 0 0 6 10 (-37963310762220) true).map Grid.toRows)
private def box12076_12_gram30_right : Option (Grid 12) := box12076_12_gram30_rightRows.map Grid.ofRows
private theorem box12076_12_gram30_right_eq : splitChild? row12076Orientation.signs box12076_12_gram30_run0 0 0 6 10 (-37963310762220) true = box12076_12_gram30_right := by decide +kernel

private def box12076_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram30_left.bind (run row12076Orientation.signs 13 0x61746172647172a67295a28561a497ba76ba64a9b9a682a6a986))).map Grid.toRows)
private def box12076_12_gram31_run0 : Option (Grid 12) := box12076_12_gram31_run0Rows.map Grid.ofRows
private theorem box12076_12_gram31_run0_eq : (box12076_12_gram30_left.bind (run row12076Orientation.signs 13 0x61746172647172a67295a28561a497ba76ba64a9b9a682a6a986)) = box12076_12_gram31_run0 := by decide +kernel

private theorem box12076_12_gram31_run : box12076_12_gram30_left.bind (run row12076Orientation.signs 13 0x61746172647172a67295a28561a497ba76ba64a9b9a682a6a986) = box12076_12_gram31_run0 :=
  box12076_12_gram31_run0_eq

def box12076_12_gram31 : Tree 12 := .close 13 0x61746172647172a67295a28561a497ba76ba64a9b9a682a6a986
private theorem box12076_12_gram31_checked : box12076_12_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram31_run (by decide +kernel)

private def box12076_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986))).map Grid.toRows)
private def box12076_12_gram32_run0 : Option (Grid 12) := box12076_12_gram32_run0Rows.map Grid.ofRows
private theorem box12076_12_gram32_run0_eq : (box12076_12_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986)) = box12076_12_gram32_run0 := by decide +kernel

private theorem box12076_12_gram32_run : box12076_12_gram30_right.bind (run row12076Orientation.signs 10 0x647161a961a791a6a16461a4617376ba64a9a986) = box12076_12_gram32_run0 :=
  box12076_12_gram32_run0_eq

def box12076_12_gram32 : Tree 12 := .close 10 0x647161a961a791a6a16461a4617376ba64a9a986
private theorem box12076_12_gram32_checked : box12076_12_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram32_run (by decide +kernel)

def box12076_12_gram30 : Tree 12 := .split 2 0x75a887ba 6 10 (-37963310762220) box12076_12_gram31 box12076_12_gram32
private theorem box12076_12_gram30_checked : box12076_12_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram30_run box12076_12_gram30_left_eq box12076_12_gram30_right_eq box12076_12_gram31_checked box12076_12_gram32_checked

private def box12076_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram29_right.bind (run row12076Orientation.signs 10 0xa1949172729575a861a497ba87ba64a9b9a6a986))).map Grid.toRows)
private def box12076_12_gram33_run0 : Option (Grid 12) := box12076_12_gram33_run0Rows.map Grid.ofRows
private theorem box12076_12_gram33_run0_eq : (box12076_12_gram29_right.bind (run row12076Orientation.signs 10 0xa1949172729575a861a497ba87ba64a9b9a6a986)) = box12076_12_gram33_run0 := by decide +kernel

private theorem box12076_12_gram33_run : box12076_12_gram29_right.bind (run row12076Orientation.signs 10 0xa1949172729575a861a497ba87ba64a9b9a6a986) = box12076_12_gram33_run0 :=
  box12076_12_gram33_run0_eq

private def box12076_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram33_run0 0 0 6 10 (-37963310762220) false).map Grid.toRows)
private def box12076_12_gram33_left : Option (Grid 12) := box12076_12_gram33_leftRows.map Grid.ofRows
private theorem box12076_12_gram33_left_eq : splitChild? row12076Orientation.signs box12076_12_gram33_run0 0 0 6 10 (-37963310762220) false = box12076_12_gram33_left := by decide +kernel

private def box12076_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram33_run0 0 0 6 10 (-37963310762220) true).map Grid.toRows)
private def box12076_12_gram33_right : Option (Grid 12) := box12076_12_gram33_rightRows.map Grid.ofRows
private theorem box12076_12_gram33_right_eq : splitChild? row12076Orientation.signs box12076_12_gram33_run0 0 0 6 10 (-37963310762220) true = box12076_12_gram33_right := by decide +kernel

private def box12076_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram33_left.bind (run row12076Orientation.signs 10 0x61a7619797a691a691a461a4a16476ba64a9a986))).map Grid.toRows)
private def box12076_12_gram34_run0 : Option (Grid 12) := box12076_12_gram34_run0Rows.map Grid.ofRows
private theorem box12076_12_gram34_run0_eq : (box12076_12_gram33_left.bind (run row12076Orientation.signs 10 0x61a7619797a691a691a461a4a16476ba64a9a986)) = box12076_12_gram34_run0 := by decide +kernel

private theorem box12076_12_gram34_run : box12076_12_gram33_left.bind (run row12076Orientation.signs 10 0x61a7619797a691a691a461a4a16476ba64a9a986) = box12076_12_gram34_run0 :=
  box12076_12_gram34_run0_eq

def box12076_12_gram34 : Tree 12 := .close 10 0x61a7619797a691a691a461a4a16476ba64a9a986
private theorem box12076_12_gram34_checked : box12076_12_gram34.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram34_run (by decide +kernel)

private def box12076_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram33_right.bind (run row12076Orientation.signs 10 0x61a7619761949174a16497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_12_gram35_run0 : Option (Grid 12) := box12076_12_gram35_run0Rows.map Grid.ofRows
private theorem box12076_12_gram35_run0_eq : (box12076_12_gram33_right.bind (run row12076Orientation.signs 10 0x61a7619761949174a16497ba76ba64a9b9a6a986)) = box12076_12_gram35_run0 := by decide +kernel

private theorem box12076_12_gram35_run : box12076_12_gram33_right.bind (run row12076Orientation.signs 10 0x61a7619761949174a16497ba76ba64a9b9a6a986) = box12076_12_gram35_run0 :=
  box12076_12_gram35_run0_eq

def box12076_12_gram35 : Tree 12 := .close 10 0x61a7619761949174a16497ba76ba64a9b9a6a986
private theorem box12076_12_gram35_checked : box12076_12_gram35.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram35_run (by decide +kernel)

def box12076_12_gram33 : Tree 12 := .split 10 0xa1949172729575a861a497ba87ba64a9b9a6a986 6 10 (-37963310762220) box12076_12_gram34 box12076_12_gram35
private theorem box12076_12_gram33_checked : box12076_12_gram33.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram33_run box12076_12_gram33_left_eq box12076_12_gram33_right_eq box12076_12_gram34_checked box12076_12_gram35_checked

def box12076_12_gram29 : Tree 12 := .split 0 0x0 8 10 (-83419985915749) box12076_12_gram30 box12076_12_gram33
private theorem box12076_12_gram29_checked : box12076_12_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram29_run box12076_12_gram29_left_eq box12076_12_gram29_right_eq box12076_12_gram30_checked box12076_12_gram33_checked

def box12076_12_gram25 : Tree 12 := .split 0 0x0 6 10 (-49338460039981) box12076_12_gram26 box12076_12_gram29
private theorem box12076_12_gram25_checked : box12076_12_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box12076_12_gram25_run box12076_12_gram25_left_eq box12076_12_gram25_right_eq box12076_12_gram26_checked box12076_12_gram29_checked

private def box12076_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram24_right.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_12_gram36_run0 : Option (Grid 12) := box12076_12_gram36_run0Rows.map Grid.ofRows
private theorem box12076_12_gram36_run0_eq : (box12076_12_gram24_right.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_12_gram36_run0 := by decide +kernel

private theorem box12076_12_gram36_run : box12076_12_gram24_right.bind (run row12076Orientation.signs 1 0x87ba) = box12076_12_gram36_run0 :=
  box12076_12_gram36_run0_eq

private def box12076_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram36_run0 0 0 6 10 (-49338460039981) false).map Grid.toRows)
private def box12076_12_gram36_left : Option (Grid 12) := box12076_12_gram36_leftRows.map Grid.ofRows
private theorem box12076_12_gram36_left_eq : splitChild? row12076Orientation.signs box12076_12_gram36_run0 0 0 6 10 (-49338460039981) false = box12076_12_gram36_left := by decide +kernel

private def box12076_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_12_gram36_run0 0 0 6 10 (-49338460039981) true).map Grid.toRows)
private def box12076_12_gram36_right : Option (Grid 12) := box12076_12_gram36_rightRows.map Grid.ofRows
private theorem box12076_12_gram36_right_eq : splitChild? row12076Orientation.signs box12076_12_gram36_run0 0 0 6 10 (-49338460039981) true = box12076_12_gram36_right := by decide +kernel

private def box12076_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986))).map Grid.toRows)
private def box12076_12_gram37_run0 : Option (Grid 12) := box12076_12_gram37_run0Rows.map Grid.ofRows
private theorem box12076_12_gram37_run0_eq : (box12076_12_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986)) = box12076_12_gram37_run0 := by decide +kernel

private theorem box12076_12_gram37_run : box12076_12_gram36_left.bind (run row12076Orientation.signs 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986) = box12076_12_gram37_run0 :=
  box12076_12_gram37_run0_eq

def box12076_12_gram37 : Tree 12 := .close 20 0x612061a7219791a461a4a19460749172403197a643a672a6a376a17661a497ba76ba64a9b9a6a986
private theorem box12076_12_gram37_checked : box12076_12_gram37.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box12076_12_gram37_run (by decide +kernel)

private def box12076_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_12_gram36_right.bind (run row12076Orientation.signs 17 0x9731972193212130321021979174917297ba729591a4a96497ba64a975a8b9a6a986))).map Grid.toRows)
private def box12076_12_gram38_run0 : Option (Grid 12) := box12076_12_gram38_run0Rows.map Grid.ofRows
private theorem box12076_12_gram38_run0_eq : (box12076_12_gram36_right.bind (run row12076Orientation.signs 17 0x9731972193212130321021979174917297ba729591a4a96497ba64a975a8b9a6a986)) = box12076_12_gram38_run0 := by decide +kernel

private theorem box12076_12_gram38_run : box12076_12_gram36_right.bind (run row12076Orientation.signs 17 0x9731972193212130321021979174917297ba729591a4a96497ba64a975a8b9a6a986) = box12076_12_gram38_run0 :=
  box12076_12_gram38_run0_eq

def box12076_12_gram38 : Tree 12 := .close 17 0x9731972193212130321021979174917297ba729591a4a96497ba64a975a8b9a6a986
private theorem box12076_12_gram38_checked : box12076_12_gram38.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box12076_12_gram38_run (by decide +kernel)

def box12076_12_gram36 : Tree 12 := .split 1 0x87ba 6 10 (-49338460039981) box12076_12_gram37 box12076_12_gram38
private theorem box12076_12_gram36_checked : box12076_12_gram36.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram36_run box12076_12_gram36_left_eq box12076_12_gram36_right_eq box12076_12_gram37_checked box12076_12_gram38_checked

def box12076_12_gram24 : Tree 12 := .split 0 0x0 8 10 (-64476044438652) box12076_12_gram25 box12076_12_gram36
private theorem box12076_12_gram24_checked : box12076_12_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram24_run box12076_12_gram24_left_eq box12076_12_gram24_right_eq box12076_12_gram25_checked box12076_12_gram36_checked

def box12076_12_gram16 : Tree 12 := .split 0 0x0 6 10 (-72088758595504) box12076_12_gram17 box12076_12_gram24
private theorem box12076_12_gram16_checked : box12076_12_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram16_run box12076_12_gram16_left_eq box12076_12_gram16_right_eq box12076_12_gram17_checked box12076_12_gram24_checked

def box12076_12_gram2 : Tree 12 := .split 0 0x0 8 10 (-102363927392846) box12076_12_gram3 box12076_12_gram16
private theorem box12076_12_gram2_checked : box12076_12_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_12_gram2_run box12076_12_gram2_left_eq box12076_12_gram2_right_eq box12076_12_gram3_checked box12076_12_gram16_checked

def box12076_12_gram0 : Tree 12 := .split 7 0x61302130a3b73260a17472636032 6 10 (-117589355706549) box12076_12_gram1 box12076_12_gram2
private theorem box12076_12_gram0_checked : box12076_12_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_12_start = true :=
  Tree.checkToFrom_split_eq box12076_12_gram0_run box12076_12_gram0_left_eq box12076_12_gram0_right_eq box12076_12_gram1_checked box12076_12_gram2_checked

def box12076_12 : CoherenceTree 12 := .box box12076_12_gram0

theorem box12076_12_checked : box12076_12.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box12076_12_gram0)
    box12076_12_start_eq box12076_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
