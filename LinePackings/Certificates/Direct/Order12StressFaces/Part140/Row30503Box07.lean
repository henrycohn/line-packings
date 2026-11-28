module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30503Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30503_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30503Pattern row30503Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30503_7_start : Option (Grid 12) := box30503_7_startRows.map Grid.ofRows
private theorem box30503_7_start_eq : (some (angleStart row30503Pattern row30503Cuts (208959985835573, 209329421742506))) = box30503_7_start := by decide +kernel

private def box30503_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_start.bind (run row30503Orientation.signs 15 0x316032985386508631909280852050868093906385974297539690868763))).map Grid.toRows)
private def box30503_7_gram0_run0 : Option (Grid 12) := box30503_7_gram0_run0Rows.map Grid.ofRows
private theorem box30503_7_gram0_run0_eq : (box30503_7_start.bind (run row30503Orientation.signs 15 0x316032985386508631909280852050868093906385974297539690868763)) = box30503_7_gram0_run0 := by decide +kernel

private theorem box30503_7_gram0_run : box30503_7_start.bind (run row30503Orientation.signs 15 0x316032985386508631909280852050868093906385974297539690868763) = box30503_7_gram0_run0 :=
  box30503_7_gram0_run0_eq

private def box30503_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram0_run0 0 0 2 3 (109369511662162) false).map Grid.toRows)
private def box30503_7_gram0_left : Option (Grid 12) := box30503_7_gram0_leftRows.map Grid.ofRows
private theorem box30503_7_gram0_left_eq : splitChild? row30503Orientation.signs box30503_7_gram0_run0 0 0 2 3 (109369511662162) false = box30503_7_gram0_left := by decide +kernel

private def box30503_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram0_run0 0 0 2 3 (109369511662162) true).map Grid.toRows)
private def box30503_7_gram0_right : Option (Grid 12) := box30503_7_gram0_rightRows.map Grid.ofRows
private theorem box30503_7_gram0_right_eq : splitChild? row30503Orientation.signs box30503_7_gram0_run0 0 0 2 3 (109369511662162) true = box30503_7_gram0_right := by decide +kernel

private def box30503_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram0_left.bind (run row30503Orientation.signs 7 0x2153536253203298826321632130))).map Grid.toRows)
private def box30503_7_gram1_run0 : Option (Grid 12) := box30503_7_gram1_run0Rows.map Grid.ofRows
private theorem box30503_7_gram1_run0_eq : (box30503_7_gram0_left.bind (run row30503Orientation.signs 7 0x2153536253203298826321632130)) = box30503_7_gram1_run0 := by decide +kernel

private theorem box30503_7_gram1_run : box30503_7_gram0_left.bind (run row30503Orientation.signs 7 0x2153536253203298826321632130) = box30503_7_gram1_run0 :=
  box30503_7_gram1_run0_eq

def box30503_7_gram1 : Tree 12 := .close 7 0x2153536253203298826321632130
private theorem box30503_7_gram1_checked : box30503_7_gram1.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box30503_7_gram1_run (by decide +kernel)

private def box30503_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram0_right.bind (run row30503Orientation.signs 15 0xb051b160b163b680b320b082b652b093b392b982b098b295b982b2959230))).map Grid.toRows)
private def box30503_7_gram2_run0 : Option (Grid 12) := box30503_7_gram2_run0Rows.map Grid.ofRows
private theorem box30503_7_gram2_run0_eq : (box30503_7_gram0_right.bind (run row30503Orientation.signs 15 0xb051b160b163b680b320b082b652b093b392b982b098b295b982b2959230)) = box30503_7_gram2_run0 := by decide +kernel

private theorem box30503_7_gram2_run : box30503_7_gram0_right.bind (run row30503Orientation.signs 15 0xb051b160b163b680b320b082b652b093b392b982b098b295b982b2959230) = box30503_7_gram2_run0 :=
  box30503_7_gram2_run0_eq

private def box30503_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram2_run0 0 0 2 3 (134361134511810) false).map Grid.toRows)
private def box30503_7_gram2_left : Option (Grid 12) := box30503_7_gram2_leftRows.map Grid.ofRows
private theorem box30503_7_gram2_left_eq : splitChild? row30503Orientation.signs box30503_7_gram2_run0 0 0 2 3 (134361134511810) false = box30503_7_gram2_left := by decide +kernel

private def box30503_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram2_run0 0 0 2 3 (134361134511810) true).map Grid.toRows)
private def box30503_7_gram2_right : Option (Grid 12) := box30503_7_gram2_rightRows.map Grid.ofRows
private theorem box30503_7_gram2_right_eq : splitChild? row30503Orientation.signs box30503_7_gram2_run0 0 0 2 3 (134361134511810) true = box30503_7_gram2_right := by decide +kernel

private def box30503_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram2_left.bind (run row30503Orientation.signs 21 0x54314391409191b5b295b982b2959163b9823120b29521805497958681b585639753b160923021305320))).map Grid.toRows)
private def box30503_7_gram3_run0 : Option (Grid 12) := box30503_7_gram3_run0Rows.map Grid.ofRows
private theorem box30503_7_gram3_run0_eq : (box30503_7_gram2_left.bind (run row30503Orientation.signs 21 0x54314391409191b5b295b982b2959163b9823120b29521805497958681b585639753b160923021305320)) = box30503_7_gram3_run0 := by decide +kernel

private theorem box30503_7_gram3_run : box30503_7_gram2_left.bind (run row30503Orientation.signs 21 0x54314391409191b5b295b982b2959163b9823120b29521805497958681b585639753b160923021305320) = box30503_7_gram3_run0 :=
  box30503_7_gram3_run0_eq

private def box30503_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram3_run0 0 0 2 3 (121865323086986) false).map Grid.toRows)
private def box30503_7_gram3_left : Option (Grid 12) := box30503_7_gram3_leftRows.map Grid.ofRows
private theorem box30503_7_gram3_left_eq : splitChild? row30503Orientation.signs box30503_7_gram3_run0 0 0 2 3 (121865323086986) false = box30503_7_gram3_left := by decide +kernel

private def box30503_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30503Orientation.signs box30503_7_gram3_run0 0 0 2 3 (121865323086986) true).map Grid.toRows)
private def box30503_7_gram3_right : Option (Grid 12) := box30503_7_gram3_rightRows.map Grid.ofRows
private theorem box30503_7_gram3_right_eq : splitChild? row30503Orientation.signs box30503_7_gram3_run0 0 0 2 3 (121865323086986) true = box30503_7_gram3_right := by decide +kernel

private def box30503_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram3_left.bind (run row30503Orientation.signs 32 0x97417160712074ba21b891b591638163975376536153b7927592b492b98242802180b1603160923081b5b295b6859265826580939563856390639753425361535362605270326032503253203120))).map Grid.toRows)
private def box30503_7_gram4_run0 : Option (Grid 12) := box30503_7_gram4_run0Rows.map Grid.ofRows
private theorem box30503_7_gram4_run0_eq : (box30503_7_gram3_left.bind (run row30503Orientation.signs 32 0x97417160712074ba21b891b591638163975376536153b7927592b492b98242802180b1603160923081b5b295b6859265826580939563856390639753425361535362605270326032503253203120)) = box30503_7_gram4_run0 := by decide +kernel

private def box30503_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram4_run0.bind (run row30503Orientation.signs 7 0x97417160712074ba21b891b59163))).map Grid.toRows)
private def box30503_7_gram4_run32 : Option (Grid 12) := box30503_7_gram4_run32Rows.map Grid.ofRows
private theorem box30503_7_gram4_run32_eq : (box30503_7_gram4_run0.bind (run row30503Orientation.signs 7 0x97417160712074ba21b891b59163)) = box30503_7_gram4_run32 := by decide +kernel

private theorem box30503_7_gram4_run : box30503_7_gram3_left.bind (run row30503Orientation.signs 39 0x97417160712074ba21b891b591638163975376536153b7927592b492b98242802180b1603160923081b5b295b6859265826580939563856390639753425361535362605270326032503253203120) = box30503_7_gram4_run32 :=
  run_from_eq row30503Orientation.signs 32 7 0x97417160712074ba21b891b591638163975376536153b7927592b492b98242802180b1603160923081b5b295b6859265826580939563856390639753425361535362605270326032503253203120 box30503_7_gram4_run0_eq (box30503_7_gram4_run32_eq)

def box30503_7_gram4 : Tree 12 := .close 39 0x97417160712074ba21b891b591638163975376536153b7927592b492b98242802180b1603160923081b5b295b6859265826580939563856390639753425361535362605270326032503253203120
private theorem box30503_7_gram4_checked : box30503_7_gram4.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box30503_7_gram4_run (by decide +kernel)

private def box30503_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram3_right.bind (run row30503Orientation.signs 32 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295809397838763b7928792b492b98290726052503240915431428071603160958691b5b295429580938563826397537592b9829072607253627632703292305320))).map Grid.toRows)
private def box30503_7_gram5_run0 : Option (Grid 12) := box30503_7_gram5_run0Rows.map Grid.ofRows
private theorem box30503_7_gram5_run0_eq : (box30503_7_gram3_right.bind (run row30503Orientation.signs 32 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295809397838763b7928792b492b98290726052503240915431428071603160958691b5b295429580938563826397537592b9829072607253627632703292305320)) = box30503_7_gram5_run0 := by decide +kernel

private def box30503_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram5_run0.bind (run row30503Orientation.signs 32 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295))).map Grid.toRows)
private def box30503_7_gram5_run32 : Option (Grid 12) := box30503_7_gram5_run32Rows.map Grid.ofRows
private theorem box30503_7_gram5_run32_eq : (box30503_7_gram5_run0.bind (run row30503Orientation.signs 32 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295)) = box30503_7_gram5_run32 := by decide +kernel

private def box30503_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram5_run32.bind (run row30503Orientation.signs 7 0x971071baa1b9b7a9a197b1959174))).map Grid.toRows)
private def box30503_7_gram5_run64 : Option (Grid 12) := box30503_7_gram5_run64Rows.map Grid.ofRows
private theorem box30503_7_gram5_run64_eq : (box30503_7_gram5_run32.bind (run row30503Orientation.signs 7 0x971071baa1b9b7a9a197b1959174)) = box30503_7_gram5_run64 := by decide +kernel

private theorem box30503_7_gram5_run : box30503_7_gram3_right.bind (run row30503Orientation.signs 71 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295809397838763b7928792b492b98290726052503240915431428071603160958691b5b295429580938563826397537592b9829072607253627632703292305320) = box30503_7_gram5_run64 :=
  run_from_eq row30503Orientation.signs 32 39 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295809397838763b7928792b492b98290726052503240915431428071603160958691b5b295429580938563826397537592b9829072607253627632703292305320 box30503_7_gram5_run0_eq (run_from_eq row30503Orientation.signs 32 7 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295 box30503_7_gram5_run32_eq (box30503_7_gram5_run64_eq))

def box30503_7_gram5 : Tree 12 := .close 71 0x971071baa1b9b7a9a197b1959174a9549783876376537592b98274915471b160716074baa5b9a59791b5b29561757194a9749174978387637653b7927592b492b982b680428074ba91b5b2954295809397838763b7928792b492b98290726052503240915431428071603160958691b5b295429580938563826397537592b9829072607253627632703292305320
private theorem box30503_7_gram5_checked : box30503_7_gram5.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30503_7_gram5_run (by decide +kernel)

def box30503_7_gram3 : Tree 12 := .split 21 0x54314391409191b5b295b982b2959163b9823120b29521805497958681b585639753b160923021305320 2 3 (121865323086986) box30503_7_gram4 box30503_7_gram5
private theorem box30503_7_gram3_checked : box30503_7_gram3.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box30503_7_gram3_run box30503_7_gram3_left_eq box30503_7_gram3_right_eq box30503_7_gram4_checked box30503_7_gram5_checked

private def box30503_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30503_7_gram2_right.bind (run row30503Orientation.signs 1 0x6032))).map Grid.toRows)
private def box30503_7_gram6_run0 : Option (Grid 12) := box30503_7_gram6_run0Rows.map Grid.ofRows
private theorem box30503_7_gram6_run0_eq : (box30503_7_gram2_right.bind (run row30503Orientation.signs 1 0x6032)) = box30503_7_gram6_run0 := by decide +kernel

private theorem box30503_7_gram6_run : box30503_7_gram2_right.bind (run row30503Orientation.signs 1 0x6032) = box30503_7_gram6_run0 :=
  box30503_7_gram6_run0_eq

def box30503_7_gram6 : Tree 12 := .close 1 0x6032
private theorem box30503_7_gram6_checked : box30503_7_gram6.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30503_7_gram6_run (by decide +kernel)

def box30503_7_gram2 : Tree 12 := .split 15 0xb051b160b163b680b320b082b652b093b392b982b098b295b982b2959230 2 3 (134361134511810) box30503_7_gram3 box30503_7_gram6
private theorem box30503_7_gram2_checked : box30503_7_gram2.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30503_7_gram2_run box30503_7_gram2_left_eq box30503_7_gram2_right_eq box30503_7_gram3_checked box30503_7_gram6_checked

def box30503_7_gram0 : Tree 12 := .split 15 0x316032985386508631909280852050868093906385974297539690868763 2 3 (109369511662162) box30503_7_gram1 box30503_7_gram2
private theorem box30503_7_gram0_checked : box30503_7_gram0.checkToFrom row30503Orientation.signs (fun _ => false) box30503_7_start = true :=
  Tree.checkToFrom_split_eq box30503_7_gram0_run box30503_7_gram0_left_eq box30503_7_gram0_right_eq box30503_7_gram1_checked box30503_7_gram2_checked

def box30503_7 : CoherenceTree 12 := .box box30503_7_gram0

theorem box30503_7_checked : box30503_7.withAngles row30503Pattern row30503Orientation.signs row30503Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30503Pattern) (s := row30503Orientation.signs) (cuts := row30503Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30503_7_gram0)
    box30503_7_start_eq box30503_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
