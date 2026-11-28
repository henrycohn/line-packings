module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box27020_8_start : Option (Grid 12) := box27020_8_startRows.map Grid.ofRows
private theorem box27020_8_start_eq : (some (angleStart row27020Pattern row27020Cuts (206743370393976, 207112806300908))) = box27020_8_start := by decide +kernel

private def box27020_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_start.bind (run row27020Orientation.signs 21 0x9341713054103210b4959154705250412150541054915041502121507395b195719592759154a1525491))).map Grid.toRows)
private def box27020_8_gram0_run0 : Option (Grid 12) := box27020_8_gram0_run0Rows.map Grid.ofRows
private theorem box27020_8_gram0_run0_eq : (box27020_8_start.bind (run row27020Orientation.signs 21 0x9341713054103210b4959154705250412150541054915041502121507395b195719592759154a1525491)) = box27020_8_gram0_run0 := by decide +kernel

private theorem box27020_8_gram0_run : box27020_8_start.bind (run row27020Orientation.signs 21 0x9341713054103210b4959154705250412150541054915041502121507395b195719592759154a1525491) = box27020_8_gram0_run0 :=
  box27020_8_gram0_run0_eq

private def box27020_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram0_run0 0 0 1 7 (-115047885290411) false).map Grid.toRows)
private def box27020_8_gram0_left : Option (Grid 12) := box27020_8_gram0_leftRows.map Grid.ofRows
private theorem box27020_8_gram0_left_eq : splitChild? row27020Orientation.signs box27020_8_gram0_run0 0 0 1 7 (-115047885290411) false = box27020_8_gram0_left := by decide +kernel

private def box27020_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram0_run0 0 0 1 7 (-115047885290411) true).map Grid.toRows)
private def box27020_8_gram0_right : Option (Grid 12) := box27020_8_gram0_rightRows.map Grid.ofRows
private theorem box27020_8_gram0_right_eq : splitChild? row27020Orientation.signs box27020_8_gram0_run0 0 0 1 7 (-115047885290411) true = box27020_8_gram0_right := by decide +kernel

private def box27020_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram0_left.bind (run row27020Orientation.signs 32 0x913292a1a291329193412130321021a992b63295b2539143b372935292a19341734121303210b597b3949253914397a29352745193412130321092b6a175914393522130321096a7a28792a6b286a28671a521a5a175a78182713271))).map Grid.toRows)
private def box27020_8_gram1_run0 : Option (Grid 12) := box27020_8_gram1_run0Rows.map Grid.ofRows
private theorem box27020_8_gram1_run0_eq : (box27020_8_gram0_left.bind (run row27020Orientation.signs 32 0x913292a1a291329193412130321021a992b63295b2539143b372935292a19341734121303210b597b3949253914397a29352745193412130321092b6a175914393522130321096a7a28792a6b286a28671a521a5a175a78182713271)) = box27020_8_gram1_run0 := by decide +kernel

private def box27020_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram1_run0.bind (run row27020Orientation.signs 14 0x913292a1a291329193412130321021a992b63295b2539143b3729352))).map Grid.toRows)
private def box27020_8_gram1_run32 : Option (Grid 12) := box27020_8_gram1_run32Rows.map Grid.ofRows
private theorem box27020_8_gram1_run32_eq : (box27020_8_gram1_run0.bind (run row27020Orientation.signs 14 0x913292a1a291329193412130321021a992b63295b2539143b3729352)) = box27020_8_gram1_run32 := by decide +kernel

private theorem box27020_8_gram1_run : box27020_8_gram0_left.bind (run row27020Orientation.signs 46 0x913292a1a291329193412130321021a992b63295b2539143b372935292a19341734121303210b597b3949253914397a29352745193412130321092b6a175914393522130321096a7a28792a6b286a28671a521a5a175a78182713271) = box27020_8_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 14 0x913292a1a291329193412130321021a992b63295b2539143b372935292a19341734121303210b597b3949253914397a29352745193412130321092b6a175914393522130321096a7a28792a6b286a28671a521a5a175a78182713271 box27020_8_gram1_run0_eq (box27020_8_gram1_run32_eq)

def box27020_8_gram1 : Tree 12 := .close 46 0x913292a1a291329193412130321021a992b63295b2539143b372935292a19341734121303210b597b3949253914397a29352745193412130321092b6a175914393522130321096a7a28792a6b286a28671a521a5a175a78182713271
private theorem box27020_8_gram1_checked : box27020_8_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram1_run (by decide +kernel)

private theorem box27020_8_gram2_run : box27020_8_gram0_right.bind (run row27020Orientation.signs 0 0x0) = box27020_8_gram0_right :=
  run_from_zero row27020Orientation.signs 0 box27020_8_gram0_right

private def box27020_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram0_right 0 0 3 7 (99543973380752) false).map Grid.toRows)
private def box27020_8_gram2_left : Option (Grid 12) := box27020_8_gram2_leftRows.map Grid.ofRows
private theorem box27020_8_gram2_left_eq : splitChild? row27020Orientation.signs box27020_8_gram0_right 0 0 3 7 (99543973380752) false = box27020_8_gram2_left := by decide +kernel

private def box27020_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram0_right 0 0 3 7 (99543973380752) true).map Grid.toRows)
private def box27020_8_gram2_right : Option (Grid 12) := box27020_8_gram2_rightRows.map Grid.ofRows
private theorem box27020_8_gram2_right_eq : splitChild? row27020Orientation.signs box27020_8_gram0_right 0 0 3 7 (99543973380752) true = box27020_8_gram2_right := by decide +kernel

private def box27020_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_8_gram3_run0 : Option (Grid 12) := box27020_8_gram3_run0Rows.map Grid.ofRows
private theorem box27020_8_gram3_run0_eq : (box27020_8_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_8_gram3_run0 := by decide +kernel

private theorem box27020_8_gram3_run : box27020_8_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_8_gram3_run0 :=
  box27020_8_gram3_run0_eq

private def box27020_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram3_run0 0 0 1 7 (-70463179252386) false).map Grid.toRows)
private def box27020_8_gram3_left : Option (Grid 12) := box27020_8_gram3_leftRows.map Grid.ofRows
private theorem box27020_8_gram3_left_eq : splitChild? row27020Orientation.signs box27020_8_gram3_run0 0 0 1 7 (-70463179252386) false = box27020_8_gram3_left := by decide +kernel

private def box27020_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram3_run0 0 0 1 7 (-70463179252386) true).map Grid.toRows)
private def box27020_8_gram3_right : Option (Grid 12) := box27020_8_gram3_rightRows.map Grid.ofRows
private theorem box27020_8_gram3_right_eq : splitChild? row27020Orientation.signs box27020_8_gram3_run0 0 0 1 7 (-70463179252386) true = box27020_8_gram3_right := by decide +kernel

private def box27020_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451))).map Grid.toRows)
private def box27020_8_gram4_run0 : Option (Grid 12) := box27020_8_gram4_run0Rows.map Grid.ofRows
private theorem box27020_8_gram4_run0_eq : (box27020_8_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451)) = box27020_8_gram4_run0 := by decide +kernel

private theorem box27020_8_gram4_run : box27020_8_gram3_left.bind (run row27020Orientation.signs 5 0x96a7b187a78182717451) = box27020_8_gram4_run0 :=
  box27020_8_gram4_run0_eq

private def box27020_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram4_run0 0 0 3 7 (60887503889422) false).map Grid.toRows)
private def box27020_8_gram4_left : Option (Grid 12) := box27020_8_gram4_leftRows.map Grid.ofRows
private theorem box27020_8_gram4_left_eq : splitChild? row27020Orientation.signs box27020_8_gram4_run0 0 0 3 7 (60887503889422) false = box27020_8_gram4_left := by decide +kernel

private def box27020_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram4_run0 0 0 3 7 (60887503889422) true).map Grid.toRows)
private def box27020_8_gram4_right : Option (Grid 12) := box27020_8_gram4_rightRows.map Grid.ofRows
private theorem box27020_8_gram4_right_eq : splitChild? row27020Orientation.signs box27020_8_gram4_run0 0 0 3 7 (60887503889422) true = box27020_8_gram4_right := by decide +kernel

private def box27020_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_8_gram5_run0 : Option (Grid 12) := box27020_8_gram5_run0Rows.map Grid.ofRows
private theorem box27020_8_gram5_run0_eq : (box27020_8_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_8_gram5_run0 := by decide +kernel

private theorem box27020_8_gram5_run : box27020_8_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_8_gram5_run0 :=
  box27020_8_gram5_run0_eq

private def box27020_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram5_run0 0 0 1 7 (-92755532271399) false).map Grid.toRows)
private def box27020_8_gram5_left : Option (Grid 12) := box27020_8_gram5_leftRows.map Grid.ofRows
private theorem box27020_8_gram5_left_eq : splitChild? row27020Orientation.signs box27020_8_gram5_run0 0 0 1 7 (-92755532271399) false = box27020_8_gram5_left := by decide +kernel

private def box27020_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram5_run0 0 0 1 7 (-92755532271399) true).map Grid.toRows)
private def box27020_8_gram5_right : Option (Grid 12) := box27020_8_gram5_rightRows.map Grid.ofRows
private theorem box27020_8_gram5_right_eq : splitChild? row27020Orientation.signs box27020_8_gram5_run0 0 0 1 7 (-92755532271399) true = box27020_8_gram5_right := by decide +kernel

private def box27020_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram5_left.bind (run row27020Orientation.signs 12 0xb174b471934196a7b18792a6a2869154a781547182717431))).map Grid.toRows)
private def box27020_8_gram6_run0 : Option (Grid 12) := box27020_8_gram6_run0Rows.map Grid.ofRows
private theorem box27020_8_gram6_run0_eq : (box27020_8_gram5_left.bind (run row27020Orientation.signs 12 0xb174b471934196a7b18792a6a2869154a781547182717431)) = box27020_8_gram6_run0 := by decide +kernel

private theorem box27020_8_gram6_run : box27020_8_gram5_left.bind (run row27020Orientation.signs 12 0xb174b471934196a7b18792a6a2869154a781547182717431) = box27020_8_gram6_run0 :=
  box27020_8_gram6_run0_eq

private def box27020_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram6_run0 0 0 3 7 (41559269143757) false).map Grid.toRows)
private def box27020_8_gram6_left : Option (Grid 12) := box27020_8_gram6_leftRows.map Grid.ofRows
private theorem box27020_8_gram6_left_eq : splitChild? row27020Orientation.signs box27020_8_gram6_run0 0 0 3 7 (41559269143757) false = box27020_8_gram6_left := by decide +kernel

private def box27020_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram6_run0 0 0 3 7 (41559269143757) true).map Grid.toRows)
private def box27020_8_gram6_right : Option (Grid 12) := box27020_8_gram6_rightRows.map Grid.ofRows
private theorem box27020_8_gram6_right_eq : splitChild? row27020Orientation.signs box27020_8_gram6_run0 0 0 3 7 (41559269143757) true = box27020_8_gram6_right := by decide +kernel

private def box27020_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram6_left.bind (run row27020Orientation.signs 22 0x312032b721b7b394b453b2539352934153413270b597b394b174917497539352b47154715371974174317031))).map Grid.toRows)
private def box27020_8_gram7_run0 : Option (Grid 12) := box27020_8_gram7_run0Rows.map Grid.ofRows
private theorem box27020_8_gram7_run0_eq : (box27020_8_gram6_left.bind (run row27020Orientation.signs 22 0x312032b721b7b394b453b2539352934153413270b597b394b174917497539352b47154715371974174317031)) = box27020_8_gram7_run0 := by decide +kernel

private theorem box27020_8_gram7_run : box27020_8_gram6_left.bind (run row27020Orientation.signs 22 0x312032b721b7b394b453b2539352934153413270b597b394b174917497539352b47154715371974174317031) = box27020_8_gram7_run0 :=
  box27020_8_gram7_run0_eq

def box27020_8_gram7 : Tree 12 := .close 22 0x312032b721b7b394b453b2539352934153413270b597b394b174917497539352b47154715371974174317031
private theorem box27020_8_gram7_checked : box27020_8_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram7_run (by decide +kernel)

private def box27020_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram6_right.bind (run row27020Orientation.signs 32 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174b0542173b453b253b053b072b3529352b05150415021321092b6b394b1742173b2539352549193413210b597b3949174b573217397539352b471537174317031))).map Grid.toRows)
private def box27020_8_gram8_run0 : Option (Grid 12) := box27020_8_gram8_run0Rows.map Grid.ofRows
private theorem box27020_8_gram8_run0_eq : (box27020_8_gram6_right.bind (run row27020Orientation.signs 32 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174b0542173b453b253b053b072b3529352b05150415021321092b6b394b1742173b2539352549193413210b597b3949174b573217397539352b471537174317031)) = box27020_8_gram8_run0 := by decide +kernel

private def box27020_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram8_run0.bind (run row27020Orientation.signs 16 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174))).map Grid.toRows)
private def box27020_8_gram8_run32 : Option (Grid 12) := box27020_8_gram8_run32Rows.map Grid.ofRows
private theorem box27020_8_gram8_run32_eq : (box27020_8_gram8_run0.bind (run row27020Orientation.signs 16 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174)) = box27020_8_gram8_run32 := by decide +kernel

private theorem box27020_8_gram8_run : box27020_8_gram6_right.bind (run row27020Orientation.signs 48 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174b0542173b453b253b053b072b3529352b05150415021321092b6b394b1742173b2539352549193413210b597b3949174b573217397539352b471537174317031) = box27020_8_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 16 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174b0542173b453b253b053b072b3529352b05150415021321092b6b394b1742173b2539352549193413210b597b3949174b573217397539352b471537174317031 box27020_8_gram8_run0_eq (box27020_8_gram8_run32_eq)

def box27020_8_gram8 : Tree 12 := .close 48 0xb143b472b372b172b452b15232714231b540b1302130321042b732b7b394b174b0542173b453b253b053b072b3529352b05150415021321092b6b394b1742173b2539352549193413210b597b3949174b573217397539352b471537174317031
private theorem box27020_8_gram8_checked : box27020_8_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_8_gram8_run (by decide +kernel)

def box27020_8_gram6 : Tree 12 := .split 12 0xb174b471934196a7b18792a6a2869154a781547182717431 3 7 (41559269143757) box27020_8_gram7 box27020_8_gram8
private theorem box27020_8_gram6_checked : box27020_8_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_8_gram6_run box27020_8_gram6_left_eq box27020_8_gram6_right_eq box27020_8_gram7_checked box27020_8_gram8_checked

private def box27020_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram5_right.bind (run row27020Orientation.signs 20 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_8_gram9_run0 : Option (Grid 12) := box27020_8_gram9_run0Rows.map Grid.ofRows
private theorem box27020_8_gram9_run0_eq : (box27020_8_gram5_right.bind (run row27020Orientation.signs 20 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174547197517451974174317031)) = box27020_8_gram9_run0 := by decide +kernel

private theorem box27020_8_gram9_run : box27020_8_gram5_right.bind (run row27020Orientation.signs 20 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174547197517451974174317031) = box27020_8_gram9_run0 :=
  box27020_8_gram9_run0_eq

def box27020_8_gram9 : Tree 12 := .close 20 0x54b0b450b540b597b054b072b2819751b05197415041b597b1749174547197517451974174317031
private theorem box27020_8_gram9_checked : box27020_8_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_8_gram9_run (by decide +kernel)

def box27020_8_gram5 : Tree 12 := .split 1 0xb387 1 7 (-92755532271399) box27020_8_gram6 box27020_8_gram9
private theorem box27020_8_gram5_checked : box27020_8_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_8_gram5_run box27020_8_gram5_left_eq box27020_8_gram5_right_eq box27020_8_gram6_checked box27020_8_gram9_checked

private def box27020_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_8_gram10_run0 : Option (Grid 12) := box27020_8_gram10_run0Rows.map Grid.ofRows
private theorem box27020_8_gram10_run0_eq : (box27020_8_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_8_gram10_run0 := by decide +kernel

private theorem box27020_8_gram10_run : box27020_8_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_8_gram10_run0 :=
  box27020_8_gram10_run0_eq

private def box27020_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram10_run0 0 0 1 7 (-92755532271399) false).map Grid.toRows)
private def box27020_8_gram10_left : Option (Grid 12) := box27020_8_gram10_leftRows.map Grid.ofRows
private theorem box27020_8_gram10_left_eq : splitChild? row27020Orientation.signs box27020_8_gram10_run0 0 0 1 7 (-92755532271399) false = box27020_8_gram10_left := by decide +kernel

private def box27020_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram10_run0 0 0 1 7 (-92755532271399) true).map Grid.toRows)
private def box27020_8_gram10_right : Option (Grid 12) := box27020_8_gram10_rightRows.map Grid.ofRows
private theorem box27020_8_gram10_right_eq : splitChild? row27020Orientation.signs box27020_8_gram10_run0 0 0 1 7 (-92755532271399) true = box27020_8_gram10_right := by decide +kernel

private def box27020_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram10_left.bind (run row27020Orientation.signs 32 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b35293529341423021303210b59792b6b495b3949753b2539143b372935221305410321092b6b2539341504150212130321096a791542173a7815471327174517431))).map Grid.toRows)
private def box27020_8_gram11_run0 : Option (Grid 12) := box27020_8_gram11_run0Rows.map Grid.ofRows
private theorem box27020_8_gram11_run0_eq : (box27020_8_gram10_left.bind (run row27020Orientation.signs 32 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b35293529341423021303210b59792b6b495b3949753b2539143b372935221305410321092b6b2539341504150212130321096a791542173a7815471327174517431)) = box27020_8_gram11_run0 := by decide +kernel

private def box27020_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram11_run0.bind (run row27020Orientation.signs 32 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b352))).map Grid.toRows)
private def box27020_8_gram11_run32 : Option (Grid 12) := box27020_8_gram11_run32Rows.map Grid.ofRows
private theorem box27020_8_gram11_run32_eq : (box27020_8_gram11_run0.bind (run row27020Orientation.signs 32 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b352)) = box27020_8_gram11_run32 := by decide +kernel

private def box27020_8_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram11_run32.bind (run row27020Orientation.signs 9 0xb54354b253b2b4925492b372b452b532b271))).map Grid.toRows)
private def box27020_8_gram11_run64 : Option (Grid 12) := box27020_8_gram11_run64Rows.map Grid.ofRows
private theorem box27020_8_gram11_run64_eq : (box27020_8_gram11_run32.bind (run row27020Orientation.signs 9 0xb54354b253b2b4925492b372b452b532b271)) = box27020_8_gram11_run64 := by decide +kernel

private theorem box27020_8_gram11_run : box27020_8_gram10_left.bind (run row27020Orientation.signs 73 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b35293529341423021303210b59792b6b495b3949753b2539143b372935221305410321092b6b2539341504150212130321096a791542173a7815471327174517431) = box27020_8_gram11_run64 :=
  run_from_eq row27020Orientation.signs 32 41 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b35293529341423021303210b59792b6b495b3949753b2539143b372935221305410321092b6b2539341504150212130321096a791542173a7815471327174517431 box27020_8_gram11_run0_eq (run_from_eq row27020Orientation.signs 32 9 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b352 box27020_8_gram11_run32_eq (box27020_8_gram11_run64_eq))

def box27020_8_gram11 : Tree 12 := .close 73 0xb54354b253b2b4925492b372b452b532b27192715271423197215421532142302130321032b792b6b175b394b173b453b25392539143b35293529341423121303210b59792b6b394b5739753b2539143b35293529341423021303210b59792b6b495b3949753b2539143b372935221305410321092b6b2539341504150212130321096a791542173a7815471327174517431
private theorem box27020_8_gram11_checked : box27020_8_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram11_run (by decide +kernel)

private def box27020_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram10_right.bind (run row27020Orientation.signs 1 0xb175))).map Grid.toRows)
private def box27020_8_gram12_run0 : Option (Grid 12) := box27020_8_gram12_run0Rows.map Grid.ofRows
private theorem box27020_8_gram12_run0_eq : (box27020_8_gram10_right.bind (run row27020Orientation.signs 1 0xb175)) = box27020_8_gram12_run0 := by decide +kernel

private theorem box27020_8_gram12_run : box27020_8_gram10_right.bind (run row27020Orientation.signs 1 0xb175) = box27020_8_gram12_run0 :=
  box27020_8_gram12_run0_eq

private def box27020_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram12_run0 0 0 3 7 (80215738635087) false).map Grid.toRows)
private def box27020_8_gram12_left : Option (Grid 12) := box27020_8_gram12_leftRows.map Grid.ofRows
private theorem box27020_8_gram12_left_eq : splitChild? row27020Orientation.signs box27020_8_gram12_run0 0 0 3 7 (80215738635087) false = box27020_8_gram12_left := by decide +kernel

private def box27020_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram12_run0 0 0 3 7 (80215738635087) true).map Grid.toRows)
private def box27020_8_gram12_right : Option (Grid 12) := box27020_8_gram12_rightRows.map Grid.ofRows
private theorem box27020_8_gram12_right_eq : splitChild? row27020Orientation.signs box27020_8_gram12_run0 0 0 3 7 (80215738635087) true = box27020_8_gram12_right := by decide +kernel

private def box27020_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram12_left.bind (run row27020Orientation.signs 26 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b253b4715471537174317031))).map Grid.toRows)
private def box27020_8_gram13_run0 : Option (Grid 12) := box27020_8_gram13_run0Rows.map Grid.ofRows
private theorem box27020_8_gram13_run0_eq : (box27020_8_gram12_left.bind (run row27020Orientation.signs 26 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b253b4715471537174317031)) = box27020_8_gram13_run0 := by decide +kernel

private theorem box27020_8_gram13_run : box27020_8_gram12_left.bind (run row27020Orientation.signs 26 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b253b4715471537174317031) = box27020_8_gram13_run0 :=
  box27020_8_gram13_run0_eq

def box27020_8_gram13 : Tree 12 := .close 26 0x312032b721b7b354b253b450b540b394b573b072b35293525491b05193415041b38792b6b1749174b253b4715471537174317031
private theorem box27020_8_gram13_checked : box27020_8_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram13_run (by decide +kernel)

private def box27020_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram12_right.bind (run row27020Orientation.signs 32 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b5739753b4539253b3529352934142312130321042b7b59792b69174b5739753b253b3729352b28121304210321092b6b375827381732173b253b371537132717431))).map Grid.toRows)
private def box27020_8_gram14_run0 : Option (Grid 12) := box27020_8_gram14_run0Rows.map Grid.ofRows
private theorem box27020_8_gram14_run0_eq : (box27020_8_gram12_right.bind (run row27020Orientation.signs 32 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b5739753b4539253b3529352934142312130321042b7b59792b69174b5739753b253b3729352b28121304210321092b6b375827381732173b253b371537132717431)) = box27020_8_gram14_run0 := by decide +kernel

private def box27020_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram14_run0.bind (run row27020Orientation.signs 21 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b573))).map Grid.toRows)
private def box27020_8_gram14_run32 : Option (Grid 12) := box27020_8_gram14_run32Rows.map Grid.ofRows
private theorem box27020_8_gram14_run32_eq : (box27020_8_gram14_run0.bind (run row27020Orientation.signs 21 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b573)) = box27020_8_gram14_run32 := by decide +kernel

private theorem box27020_8_gram14_run : box27020_8_gram12_right.bind (run row27020Orientation.signs 53 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b5739753b4539253b3529352934142312130321042b7b59792b69174b5739753b253b3729352b28121304210321092b6b375827381732173b253b371537132717431) = box27020_8_gram14_run32 :=
  run_from_eq row27020Orientation.signs 32 21 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b5739753b4539253b3529352934142312130321042b7b59792b69174b5739753b253b3729352b28121304210321092b6b375827381732173b253b371537132717431 box27020_8_gram14_run0_eq (box27020_8_gram14_run32_eq)

def box27020_8_gram14 : Tree 12 := .close 53 0xb174b4927492b172b4525491b2719271972142302130321032b7b59792b696b532b5b175b3949174b5739753b4539253b3529352934142312130321042b7b59792b69174b5739753b253b3729352b28121304210321092b6b375827381732173b253b371537132717431
private theorem box27020_8_gram14_checked : box27020_8_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27020_8_gram14_run (by decide +kernel)

def box27020_8_gram12 : Tree 12 := .split 1 0xb175 3 7 (80215738635087) box27020_8_gram13 box27020_8_gram14
private theorem box27020_8_gram12_checked : box27020_8_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram12_run box27020_8_gram12_left_eq box27020_8_gram12_right_eq box27020_8_gram13_checked box27020_8_gram14_checked

def box27020_8_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-92755532271399) box27020_8_gram11 box27020_8_gram12
private theorem box27020_8_gram10_checked : box27020_8_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram10_run box27020_8_gram10_left_eq box27020_8_gram10_right_eq box27020_8_gram11_checked box27020_8_gram12_checked

def box27020_8_gram4 : Tree 12 := .split 5 0x96a7b187a78182717451 3 7 (60887503889422) box27020_8_gram5 box27020_8_gram10
private theorem box27020_8_gram4_checked : box27020_8_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_8_gram4_run box27020_8_gram4_left_eq box27020_8_gram4_right_eq box27020_8_gram5_checked box27020_8_gram10_checked

private def box27020_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram3_right.bind (run row27020Orientation.signs 28 0xb253b394b450b072b2537031b3947341b45032107495b075b07250212150b175b2537052745150417031b597b39454919371975193419175))).map Grid.toRows)
private def box27020_8_gram15_run0 : Option (Grid 12) := box27020_8_gram15_run0Rows.map Grid.ofRows
private theorem box27020_8_gram15_run0_eq : (box27020_8_gram3_right.bind (run row27020Orientation.signs 28 0xb253b394b450b072b2537031b3947341b45032107495b075b07250212150b175b2537052745150417031b597b39454919371975193419175)) = box27020_8_gram15_run0 := by decide +kernel

private theorem box27020_8_gram15_run : box27020_8_gram3_right.bind (run row27020Orientation.signs 28 0xb253b394b450b072b2537031b3947341b45032107495b075b07250212150b175b2537052745150417031b597b39454919371975193419175) = box27020_8_gram15_run0 :=
  box27020_8_gram15_run0_eq

private def box27020_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram15_run0 0 0 3 7 (64063834294811) false).map Grid.toRows)
private def box27020_8_gram15_left : Option (Grid 12) := box27020_8_gram15_leftRows.map Grid.ofRows
private theorem box27020_8_gram15_left_eq : splitChild? row27020Orientation.signs box27020_8_gram15_run0 0 0 3 7 (64063834294811) false = box27020_8_gram15_left := by decide +kernel

private def box27020_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram15_run0 0 0 3 7 (64063834294811) true).map Grid.toRows)
private def box27020_8_gram15_right : Option (Grid 12) := box27020_8_gram15_rightRows.map Grid.ofRows
private theorem box27020_8_gram15_right_eq : splitChild? row27020Orientation.signs box27020_8_gram15_run0 0 0 3 7 (64063834294811) true = box27020_8_gram15_right := by decide +kernel

private def box27020_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram15_left.bind (run row27020Orientation.signs 4 0x4173714373417431))).map Grid.toRows)
private def box27020_8_gram16_run0 : Option (Grid 12) := box27020_8_gram16_run0Rows.map Grid.ofRows
private theorem box27020_8_gram16_run0_eq : (box27020_8_gram15_left.bind (run row27020Orientation.signs 4 0x4173714373417431)) = box27020_8_gram16_run0 := by decide +kernel

private theorem box27020_8_gram16_run : box27020_8_gram15_left.bind (run row27020Orientation.signs 4 0x4173714373417431) = box27020_8_gram16_run0 :=
  box27020_8_gram16_run0_eq

def box27020_8_gram16 : Tree 12 := .close 4 0x4173714373417431
private theorem box27020_8_gram16_checked : box27020_8_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram16_run (by decide +kernel)

private def box27020_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram15_right.bind (run row27020Orientation.signs 25 0x321032b7b39493522130321021b792b632b5b394b194b453b253b3525491937197519341534196a79174a753b37254717431))).map Grid.toRows)
private def box27020_8_gram17_run0 : Option (Grid 12) := box27020_8_gram17_run0Rows.map Grid.ofRows
private theorem box27020_8_gram17_run0_eq : (box27020_8_gram15_right.bind (run row27020Orientation.signs 25 0x321032b7b39493522130321021b792b632b5b394b194b453b253b3525491937197519341534196a79174a753b37254717431)) = box27020_8_gram17_run0 := by decide +kernel

private theorem box27020_8_gram17_run : box27020_8_gram15_right.bind (run row27020Orientation.signs 25 0x321032b7b39493522130321021b792b632b5b394b194b453b253b3525491937197519341534196a79174a753b37254717431) = box27020_8_gram17_run0 :=
  box27020_8_gram17_run0_eq

def box27020_8_gram17 : Tree 12 := .close 25 0x321032b7b39493522130321021b792b632b5b394b194b453b253b3525491937197519341534196a79174a753b37254717431
private theorem box27020_8_gram17_checked : box27020_8_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27020_8_gram17_run (by decide +kernel)

def box27020_8_gram15 : Tree 12 := .split 28 0xb253b394b450b072b2537031b3947341b45032107495b075b07250212150b175b2537052745150417031b597b39454919371975193419175 3 7 (64063834294811) box27020_8_gram16 box27020_8_gram17
private theorem box27020_8_gram15_checked : box27020_8_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram15_run box27020_8_gram15_left_eq box27020_8_gram15_right_eq box27020_8_gram16_checked box27020_8_gram17_checked

def box27020_8_gram3 : Tree 12 := .split 1 0xb387 1 7 (-70463179252386) box27020_8_gram4 box27020_8_gram15
private theorem box27020_8_gram3_checked : box27020_8_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_8_gram3_run box27020_8_gram3_left_eq box27020_8_gram3_right_eq box27020_8_gram4_checked box27020_8_gram15_checked

private def box27020_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_8_gram18_run0 : Option (Grid 12) := box27020_8_gram18_run0Rows.map Grid.ofRows
private theorem box27020_8_gram18_run0_eq : (box27020_8_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_8_gram18_run0 := by decide +kernel

private theorem box27020_8_gram18_run : box27020_8_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_8_gram18_run0 :=
  box27020_8_gram18_run0_eq

private def box27020_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram18_run0 0 0 1 7 (-70463179252386) false).map Grid.toRows)
private def box27020_8_gram18_left : Option (Grid 12) := box27020_8_gram18_leftRows.map Grid.ofRows
private theorem box27020_8_gram18_left_eq : splitChild? row27020Orientation.signs box27020_8_gram18_run0 0 0 1 7 (-70463179252386) false = box27020_8_gram18_left := by decide +kernel

private def box27020_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram18_run0 0 0 1 7 (-70463179252386) true).map Grid.toRows)
private def box27020_8_gram18_right : Option (Grid 12) := box27020_8_gram18_rightRows.map Grid.ofRows
private theorem box27020_8_gram18_right_eq : splitChild? row27020Orientation.signs box27020_8_gram18_run0 0 0 1 7 (-70463179252386) true = box27020_8_gram18_right := by decide +kernel

private def box27020_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram18_left.bind (run row27020Orientation.signs 32 0x739293729732927193419721732121303210328792b682b6b25392539143b3729352732153212130321092b6b253b372b281734121303210b187b17582732173827132717451))).map Grid.toRows)
private def box27020_8_gram19_run0 : Option (Grid 12) := box27020_8_gram19_run0Rows.map Grid.ofRows
private theorem box27020_8_gram19_run0_eq : (box27020_8_gram18_left.bind (run row27020Orientation.signs 32 0x739293729732927193419721732121303210328792b682b6b25392539143b3729352732153212130321092b6b253b372b281734121303210b187b17582732173827132717451)) = box27020_8_gram19_run0 := by decide +kernel

private def box27020_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram19_run0.bind (run row27020Orientation.signs 3 0x739293729732))).map Grid.toRows)
private def box27020_8_gram19_run32 : Option (Grid 12) := box27020_8_gram19_run32Rows.map Grid.ofRows
private theorem box27020_8_gram19_run32_eq : (box27020_8_gram19_run0.bind (run row27020Orientation.signs 3 0x739293729732)) = box27020_8_gram19_run32 := by decide +kernel

private theorem box27020_8_gram19_run : box27020_8_gram18_left.bind (run row27020Orientation.signs 35 0x739293729732927193419721732121303210328792b682b6b25392539143b3729352732153212130321092b6b253b372b281734121303210b187b17582732173827132717451) = box27020_8_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 3 0x739293729732927193419721732121303210328792b682b6b25392539143b3729352732153212130321092b6b253b372b281734121303210b187b17582732173827132717451 box27020_8_gram19_run0_eq (box27020_8_gram19_run32_eq)

def box27020_8_gram19 : Tree 12 := .close 35 0x739293729732927193419721732121303210328792b682b6b25392539143b3729352732153212130321092b6b253b372b281734121303210b187b17582732173827132717451
private theorem box27020_8_gram19_checked : box27020_8_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram19_run (by decide +kernel)

private def box27020_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram18_right.bind (run row27020Orientation.signs 11 0x321021505021b375b1755041b5975491975193419175))).map Grid.toRows)
private def box27020_8_gram20_run0 : Option (Grid 12) := box27020_8_gram20_run0Rows.map Grid.ofRows
private theorem box27020_8_gram20_run0_eq : (box27020_8_gram18_right.bind (run row27020Orientation.signs 11 0x321021505021b375b1755041b5975491975193419175)) = box27020_8_gram20_run0 := by decide +kernel

private theorem box27020_8_gram20_run : box27020_8_gram18_right.bind (run row27020Orientation.signs 11 0x321021505021b375b1755041b5975491975193419175) = box27020_8_gram20_run0 :=
  box27020_8_gram20_run0_eq

private def box27020_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram20_run0 0 0 3 7 (138200442872082) false).map Grid.toRows)
private def box27020_8_gram20_left : Option (Grid 12) := box27020_8_gram20_leftRows.map Grid.ofRows
private theorem box27020_8_gram20_left_eq : splitChild? row27020Orientation.signs box27020_8_gram20_run0 0 0 3 7 (138200442872082) false = box27020_8_gram20_left := by decide +kernel

private def box27020_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_8_gram20_run0 0 0 3 7 (138200442872082) true).map Grid.toRows)
private def box27020_8_gram20_right : Option (Grid 12) := box27020_8_gram20_rightRows.map Grid.ofRows
private theorem box27020_8_gram20_right_eq : splitChild? row27020Orientation.signs box27020_8_gram20_run0 0 0 3 7 (138200442872082) true = box27020_8_gram20_right := by decide +kernel

private def box27020_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram20_left.bind (run row27020Orientation.signs 32 0x917297329132923193212130321021b7328782b6b175b253b182b37221303210b59782b63295b37582739753b253b37293522130b59792b632959753b253b372935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_8_gram21_run0 : Option (Grid 12) := box27020_8_gram21_run0Rows.map Grid.ofRows
private theorem box27020_8_gram21_run0_eq : (box27020_8_gram20_left.bind (run row27020Orientation.signs 32 0x917297329132923193212130321021b7328782b6b175b253b182b37221303210b59782b63295b37582739753b253b37293522130b59792b632959753b253b372935292b6b253b372b2818273)) = box27020_8_gram21_run0 := by decide +kernel

private def box27020_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram21_run0.bind (run row27020Orientation.signs 6 0x917297329132923193212130))).map Grid.toRows)
private def box27020_8_gram21_run32 : Option (Grid 12) := box27020_8_gram21_run32Rows.map Grid.ofRows
private theorem box27020_8_gram21_run32_eq : (box27020_8_gram21_run0.bind (run row27020Orientation.signs 6 0x917297329132923193212130)) = box27020_8_gram21_run32 := by decide +kernel

private theorem box27020_8_gram21_run : box27020_8_gram20_left.bind (run row27020Orientation.signs 38 0x917297329132923193212130321021b7328782b6b175b253b182b37221303210b59782b63295b37582739753b253b37293522130b59792b632959753b253b372935292b6b253b372b2818273) = box27020_8_gram21_run32 :=
  run_from_eq row27020Orientation.signs 32 6 0x917297329132923193212130321021b7328782b6b175b253b182b37221303210b59782b63295b37582739753b253b37293522130b59792b632959753b253b372935292b6b253b372b2818273 box27020_8_gram21_run0_eq (box27020_8_gram21_run32_eq)

def box27020_8_gram21 : Tree 12 := .close 38 0x917297329132923193212130321021b7328782b6b175b253b182b37221303210b59782b63295b37582739753b253b37293522130b59792b632959753b253b372935292b6b253b372b2818273
private theorem box27020_8_gram21_checked : box27020_8_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_8_gram21_run (by decide +kernel)

private def box27020_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_8_gram20_right.bind (run row27020Orientation.signs 12 0x914393729172927192312130321092b79375327521739753))).map Grid.toRows)
private def box27020_8_gram22_run0 : Option (Grid 12) := box27020_8_gram22_run0Rows.map Grid.ofRows
private theorem box27020_8_gram22_run0_eq : (box27020_8_gram20_right.bind (run row27020Orientation.signs 12 0x914393729172927192312130321092b79375327521739753)) = box27020_8_gram22_run0 := by decide +kernel

private theorem box27020_8_gram22_run : box27020_8_gram20_right.bind (run row27020Orientation.signs 12 0x914393729172927192312130321092b79375327521739753) = box27020_8_gram22_run0 :=
  box27020_8_gram22_run0_eq

def box27020_8_gram22 : Tree 12 := .close 12 0x914393729172927192312130321092b79375327521739753
private theorem box27020_8_gram22_checked : box27020_8_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_8_gram22_run (by decide +kernel)

def box27020_8_gram20 : Tree 12 := .split 11 0x321021505021b375b1755041b5975491975193419175 3 7 (138200442872082) box27020_8_gram21 box27020_8_gram22
private theorem box27020_8_gram20_checked : box27020_8_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram20_run box27020_8_gram20_left_eq box27020_8_gram20_right_eq box27020_8_gram21_checked box27020_8_gram22_checked

def box27020_8_gram18 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-70463179252386) box27020_8_gram19 box27020_8_gram20
private theorem box27020_8_gram18_checked : box27020_8_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram18_run box27020_8_gram18_left_eq box27020_8_gram18_right_eq box27020_8_gram19_checked box27020_8_gram20_checked

def box27020_8_gram2 : Tree 12 := .split 0 0x0 3 7 (99543973380752) box27020_8_gram3 box27020_8_gram18
private theorem box27020_8_gram2_checked : box27020_8_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_8_gram2_run box27020_8_gram2_left_eq box27020_8_gram2_right_eq box27020_8_gram3_checked box27020_8_gram18_checked

def box27020_8_gram0 : Tree 12 := .split 21 0x9341713054103210b4959154705250412150541054915041502121507395b195719592759154a1525491 1 7 (-115047885290411) box27020_8_gram1 box27020_8_gram2
private theorem box27020_8_gram0_checked : box27020_8_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_8_start = true :=
  Tree.checkToFrom_split_eq box27020_8_gram0_run box27020_8_gram0_left_eq box27020_8_gram0_right_eq box27020_8_gram1_checked box27020_8_gram2_checked

def box27020_8 : CoherenceTree 12 := .box box27020_8_gram0

theorem box27020_8_checked : box27020_8.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box27020_8_gram0)
    box27020_8_start_eq box27020_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
