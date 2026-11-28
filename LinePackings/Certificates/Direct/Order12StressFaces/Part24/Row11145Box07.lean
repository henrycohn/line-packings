module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11145_7_start : Option (Grid 12) := box11145_7_startRows.map Grid.ofRows
private theorem box11145_7_start_eq : (some (angleStart row11145Pattern row11145Cuts (206373934487043, 206743370393976))) = box11145_7_start := by decide +kernel

private def box11145_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_start.bind (run row11145Orientation.signs 18 0x95bab3a8ba97b897938797ba95b7ba97a89797baba97b38797ba75a9b8a7a897b176ba75))).map Grid.toRows)
private def box11145_7_gram0_run0 : Option (Grid 12) := box11145_7_gram0_run0Rows.map Grid.ofRows
private theorem box11145_7_gram0_run0_eq : (box11145_7_start.bind (run row11145Orientation.signs 18 0x95bab3a8ba97b897938797ba95b7ba97a89797baba97b38797ba75a9b8a7a897b176ba75)) = box11145_7_gram0_run0 := by decide +kernel

private theorem box11145_7_gram0_run : box11145_7_start.bind (run row11145Orientation.signs 18 0x95bab3a8ba97b897938797ba95b7ba97a89797baba97b38797ba75a9b8a7a897b176ba75) = box11145_7_gram0_run0 :=
  box11145_7_gram0_run0_eq

private def box11145_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram0_run0 0 0 4 7 (-120678882713050) false).map Grid.toRows)
private def box11145_7_gram0_left : Option (Grid 12) := box11145_7_gram0_leftRows.map Grid.ofRows
private theorem box11145_7_gram0_left_eq : splitChild? row11145Orientation.signs box11145_7_gram0_run0 0 0 4 7 (-120678882713050) false = box11145_7_gram0_left := by decide +kernel

private def box11145_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram0_run0 0 0 4 7 (-120678882713050) true).map Grid.toRows)
private def box11145_7_gram0_right : Option (Grid 12) := box11145_7_gram0_rightRows.map Grid.ofRows
private theorem box11145_7_gram0_right_eq : splitChild? row11145Orientation.signs box11145_7_gram0_run0 0 0 4 7 (-120678882713050) true = box11145_7_gram0_right := by decide +kernel

private def box11145_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram0_left.bind (run row11145Orientation.signs 3 0xb194b4979174))).map Grid.toRows)
private def box11145_7_gram1_run0 : Option (Grid 12) := box11145_7_gram1_run0Rows.map Grid.ofRows
private theorem box11145_7_gram1_run0_eq : (box11145_7_gram0_left.bind (run row11145Orientation.signs 3 0xb194b4979174)) = box11145_7_gram1_run0 := by decide +kernel

private theorem box11145_7_gram1_run : box11145_7_gram0_left.bind (run row11145Orientation.signs 3 0xb194b4979174) = box11145_7_gram1_run0 :=
  box11145_7_gram1_run0_eq

private def box11145_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram1_run0 0 0 3 4 (74881004763541) false).map Grid.toRows)
private def box11145_7_gram1_left : Option (Grid 12) := box11145_7_gram1_leftRows.map Grid.ofRows
private theorem box11145_7_gram1_left_eq : splitChild? row11145Orientation.signs box11145_7_gram1_run0 0 0 3 4 (74881004763541) false = box11145_7_gram1_left := by decide +kernel

private def box11145_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram1_run0 0 0 3 4 (74881004763541) true).map Grid.toRows)
private def box11145_7_gram1_right : Option (Grid 12) := box11145_7_gram1_rightRows.map Grid.ofRows
private theorem box11145_7_gram1_right_eq : splitChild? row11145Orientation.signs box11145_7_gram1_run0 0 0 3 4 (74881004763541) true = box11145_7_gram1_right := by decide +kernel

private def box11145_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram1_left.bind (run row11145Orientation.signs 3 0x321021408473))).map Grid.toRows)
private def box11145_7_gram2_run0 : Option (Grid 12) := box11145_7_gram2_run0Rows.map Grid.ofRows
private theorem box11145_7_gram2_run0_eq : (box11145_7_gram1_left.bind (run row11145Orientation.signs 3 0x321021408473)) = box11145_7_gram2_run0 := by decide +kernel

private theorem box11145_7_gram2_run : box11145_7_gram1_left.bind (run row11145Orientation.signs 3 0x321021408473) = box11145_7_gram2_run0 :=
  box11145_7_gram2_run0_eq

private def box11145_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram2_run0 0 0 3 4 (48013803118160) false).map Grid.toRows)
private def box11145_7_gram2_left : Option (Grid 12) := box11145_7_gram2_leftRows.map Grid.ofRows
private theorem box11145_7_gram2_left_eq : splitChild? row11145Orientation.signs box11145_7_gram2_run0 0 0 3 4 (48013803118160) false = box11145_7_gram2_left := by decide +kernel

private def box11145_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram2_run0 0 0 3 4 (48013803118160) true).map Grid.toRows)
private def box11145_7_gram2_right : Option (Grid 12) := box11145_7_gram2_rightRows.map Grid.ofRows
private theorem box11145_7_gram2_right_eq : splitChild? row11145Orientation.signs box11145_7_gram2_run0 0 0 3 4 (48013803118160) true = box11145_7_gram2_right := by decide +kernel

private def box11145_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram2_left.bind (run row11145Orientation.signs 32 0x321032bab3a9b3979387a28721b69783b172934292b6b19496429142b271726192412130428692b5b194b2843284b4a38243b2718230b8a9a8433240214096a7a67491748264748384734031))).map Grid.toRows)
private def box11145_7_gram3_run0 : Option (Grid 12) := box11145_7_gram3_run0Rows.map Grid.ofRows
private theorem box11145_7_gram3_run0_eq : (box11145_7_gram2_left.bind (run row11145Orientation.signs 32 0x321032bab3a9b3979387a28721b69783b172934292b6b19496429142b271726192412130428692b5b194b2843284b4a38243b2718230b8a9a8433240214096a7a67491748264748384734031)) = box11145_7_gram3_run0 := by decide +kernel

private def box11145_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram3_run0.bind (run row11145Orientation.signs 6 0x321032bab3a9b3979387a287))).map Grid.toRows)
private def box11145_7_gram3_run32 : Option (Grid 12) := box11145_7_gram3_run32Rows.map Grid.ofRows
private theorem box11145_7_gram3_run32_eq : (box11145_7_gram3_run0.bind (run row11145Orientation.signs 6 0x321032bab3a9b3979387a287)) = box11145_7_gram3_run32 := by decide +kernel

private theorem box11145_7_gram3_run : box11145_7_gram2_left.bind (run row11145Orientation.signs 38 0x321032bab3a9b3979387a28721b69783b172934292b6b19496429142b271726192412130428692b5b194b2843284b4a38243b2718230b8a9a8433240214096a7a67491748264748384734031) = box11145_7_gram3_run32 :=
  run_from_eq row11145Orientation.signs 32 6 0x321032bab3a9b3979387a28721b69783b172934292b6b19496429142b271726192412130428692b5b194b2843284b4a38243b2718230b8a9a8433240214096a7a67491748264748384734031 box11145_7_gram3_run0_eq (box11145_7_gram3_run32_eq)

def box11145_7_gram3 : Tree 12 := .close 38 0x321032bab3a9b3979387a28721b69783b172934292b6b19496429142b271726192412130428692b5b194b2843284b4a38243b2718230b8a9a8433240214096a7a67491748264748384734031
private theorem box11145_7_gram3_checked : box11145_7_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_7_gram3_run (by decide +kernel)

private def box11145_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram2_right.bind (run row11145Orientation.signs 7 0x8432324082308264847380434031))).map Grid.toRows)
private def box11145_7_gram4_run0 : Option (Grid 12) := box11145_7_gram4_run0Rows.map Grid.ofRows
private theorem box11145_7_gram4_run0_eq : (box11145_7_gram2_right.bind (run row11145Orientation.signs 7 0x8432324082308264847380434031)) = box11145_7_gram4_run0 := by decide +kernel

private theorem box11145_7_gram4_run : box11145_7_gram2_right.bind (run row11145Orientation.signs 7 0x8432324082308264847380434031) = box11145_7_gram4_run0 :=
  box11145_7_gram4_run0_eq

def box11145_7_gram4 : Tree 12 := .close 7 0x8432324082308264847380434031
private theorem box11145_7_gram4_checked : box11145_7_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box11145_7_gram4_run (by decide +kernel)

def box11145_7_gram2 : Tree 12 := .split 3 0x321021408473 3 4 (48013803118160) box11145_7_gram3 box11145_7_gram4
private theorem box11145_7_gram2_checked : box11145_7_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_7_gram2_run box11145_7_gram2_left_eq box11145_7_gram2_right_eq box11145_7_gram3_checked box11145_7_gram4_checked

private def box11145_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram1_right.bind (run row11145Orientation.signs 4 0x9387937497839341))).map Grid.toRows)
private def box11145_7_gram5_run0 : Option (Grid 12) := box11145_7_gram5_run0Rows.map Grid.ofRows
private theorem box11145_7_gram5_run0_eq : (box11145_7_gram1_right.bind (run row11145Orientation.signs 4 0x9387937497839341)) = box11145_7_gram5_run0 := by decide +kernel

private theorem box11145_7_gram5_run : box11145_7_gram1_right.bind (run row11145Orientation.signs 4 0x9387937497839341) = box11145_7_gram5_run0 :=
  box11145_7_gram5_run0_eq

def box11145_7_gram5 : Tree 12 := .close 4 0x9387937497839341
private theorem box11145_7_gram5_checked : box11145_7_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_7_gram5_run (by decide +kernel)

def box11145_7_gram1 : Tree 12 := .split 3 0xb194b4979174 3 4 (74881004763541) box11145_7_gram2 box11145_7_gram5
private theorem box11145_7_gram1_checked : box11145_7_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_7_gram1_run box11145_7_gram1_left_eq box11145_7_gram1_right_eq box11145_7_gram2_checked box11145_7_gram5_checked

private def box11145_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram0_right.bind (run row11145Orientation.signs 3 0x96baa674b4a7))).map Grid.toRows)
private def box11145_7_gram6_run0 : Option (Grid 12) := box11145_7_gram6_run0Rows.map Grid.ofRows
private theorem box11145_7_gram6_run0_eq : (box11145_7_gram0_right.bind (run row11145Orientation.signs 3 0x96baa674b4a7)) = box11145_7_gram6_run0 := by decide +kernel

private theorem box11145_7_gram6_run : box11145_7_gram0_right.bind (run row11145Orientation.signs 3 0x96baa674b4a7) = box11145_7_gram6_run0 :=
  box11145_7_gram6_run0_eq

private def box11145_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram6_run0 0 0 3 4 (102186561241324) false).map Grid.toRows)
private def box11145_7_gram6_left : Option (Grid 12) := box11145_7_gram6_leftRows.map Grid.ofRows
private theorem box11145_7_gram6_left_eq : splitChild? row11145Orientation.signs box11145_7_gram6_run0 0 0 3 4 (102186561241324) false = box11145_7_gram6_left := by decide +kernel

private def box11145_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram6_run0 0 0 3 4 (102186561241324) true).map Grid.toRows)
private def box11145_7_gram6_right : Option (Grid 12) := box11145_7_gram6_rightRows.map Grid.ofRows
private theorem box11145_7_gram6_right_eq : splitChild? row11145Orientation.signs box11145_7_gram6_run0 0 0 3 4 (102186561241324) true = box11145_7_gram6_right := by decide +kernel

private def box11145_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11145_7_gram7_run0 : Option (Grid 12) := box11145_7_gram7_run0Rows.map Grid.ofRows
private theorem box11145_7_gram7_run0_eq : (box11145_7_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031)) = box11145_7_gram7_run0 := by decide +kernel

private theorem box11145_7_gram7_run : box11145_7_gram6_left.bind (run row11145Orientation.signs 3 0x321021404031) = box11145_7_gram7_run0 :=
  box11145_7_gram7_run0_eq

private def box11145_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram7_run0 0 0 4 7 (-79580122990416) false).map Grid.toRows)
private def box11145_7_gram7_left : Option (Grid 12) := box11145_7_gram7_leftRows.map Grid.ofRows
private theorem box11145_7_gram7_left_eq : splitChild? row11145Orientation.signs box11145_7_gram7_run0 0 0 4 7 (-79580122990416) false = box11145_7_gram7_left := by decide +kernel

private def box11145_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_7_gram7_run0 0 0 4 7 (-79580122990416) true).map Grid.toRows)
private def box11145_7_gram7_right : Option (Grid 12) := box11145_7_gram7_rightRows.map Grid.ofRows
private theorem box11145_7_gram7_right_eq : splitChild? row11145Orientation.signs box11145_7_gram7_run0 0 0 4 7 (-79580122990416) true = box11145_7_gram7_right := by decide +kernel

private def box11145_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram7_left.bind (run row11145Orientation.signs 32 0x43b2b3a24392b362b2717261924163212130321032bab3a9b3a8ba97b897a89793874276b19421949783b47291729342726192412130321032bab3a932949342213032a992b6a26492a396ba92b6b2a6a276a67491747264))).map Grid.toRows)
private def box11145_7_gram8_run0 : Option (Grid 12) := box11145_7_gram8_run0Rows.map Grid.ofRows
private theorem box11145_7_gram8_run0_eq : (box11145_7_gram7_left.bind (run row11145Orientation.signs 32 0x43b2b3a24392b362b2717261924163212130321032bab3a9b3a8ba97b897a89793874276b19421949783b47291729342726192412130321032bab3a932949342213032a992b6a26492a396ba92b6b2a6a276a67491747264)) = box11145_7_gram8_run0 := by decide +kernel

private def box11145_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram8_run0.bind (run row11145Orientation.signs 12 0x43b2b3a24392b362b2717261924163212130321032bab3a9))).map Grid.toRows)
private def box11145_7_gram8_run32 : Option (Grid 12) := box11145_7_gram8_run32Rows.map Grid.ofRows
private theorem box11145_7_gram8_run32_eq : (box11145_7_gram8_run0.bind (run row11145Orientation.signs 12 0x43b2b3a24392b362b2717261924163212130321032bab3a9)) = box11145_7_gram8_run32 := by decide +kernel

private theorem box11145_7_gram8_run : box11145_7_gram7_left.bind (run row11145Orientation.signs 44 0x43b2b3a24392b362b2717261924163212130321032bab3a9b3a8ba97b897a89793874276b19421949783b47291729342726192412130321032bab3a932949342213032a992b6a26492a396ba92b6b2a6a276a67491747264) = box11145_7_gram8_run32 :=
  run_from_eq row11145Orientation.signs 32 12 0x43b2b3a24392b362b2717261924163212130321032bab3a9b3a8ba97b897a89793874276b19421949783b47291729342726192412130321032bab3a932949342213032a992b6a26492a396ba92b6b2a6a276a67491747264 box11145_7_gram8_run0_eq (box11145_7_gram8_run32_eq)

def box11145_7_gram8 : Tree 12 := .close 44 0x43b2b3a24392b362b2717261924163212130321032bab3a9b3a8ba97b897a89793874276b19421949783b47291729342726192412130321032bab3a932949342213032a992b6a26492a396ba92b6b2a6a276a67491747264
private theorem box11145_7_gram8_checked : box11145_7_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box11145_7_gram8_run (by decide +kernel)

private def box11145_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674))).map Grid.toRows)
private def box11145_7_gram9_run0 : Option (Grid 12) := box11145_7_gram9_run0Rows.map Grid.ofRows
private theorem box11145_7_gram9_run0_eq : (box11145_7_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674)) = box11145_7_gram9_run0 := by decide +kernel

private theorem box11145_7_gram9_run : box11145_7_gram7_right.bind (run row11145Orientation.signs 2 0xa065a674) = box11145_7_gram9_run0 :=
  box11145_7_gram9_run0_eq

def box11145_7_gram9 : Tree 12 := .close 2 0xa065a674
private theorem box11145_7_gram9_checked : box11145_7_gram9.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box11145_7_gram9_run (by decide +kernel)

def box11145_7_gram7 : Tree 12 := .split 3 0x321021404031 4 7 (-79580122990416) box11145_7_gram8 box11145_7_gram9
private theorem box11145_7_gram7_checked : box11145_7_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box11145_7_gram7_run box11145_7_gram7_left_eq box11145_7_gram7_right_eq box11145_7_gram8_checked box11145_7_gram9_checked

private def box11145_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_7_gram6_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_7_gram10_run0 : Option (Grid 12) := box11145_7_gram10_run0Rows.map Grid.ofRows
private theorem box11145_7_gram10_run0_eq : (box11145_7_gram6_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_7_gram10_run0 := by decide +kernel

private theorem box11145_7_gram10_run : box11145_7_gram6_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_7_gram10_run0 :=
  box11145_7_gram10_run0_eq

def box11145_7_gram10 : Tree 12 := .close 1 0x3041
private theorem box11145_7_gram10_checked : box11145_7_gram10.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box11145_7_gram10_run (by decide +kernel)

def box11145_7_gram6 : Tree 12 := .split 3 0x96baa674b4a7 3 4 (102186561241324) box11145_7_gram7 box11145_7_gram10
private theorem box11145_7_gram6_checked : box11145_7_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_7_gram6_run box11145_7_gram6_left_eq box11145_7_gram6_right_eq box11145_7_gram7_checked box11145_7_gram10_checked

def box11145_7_gram0 : Tree 12 := .split 18 0x95bab3a8ba97b897938797ba95b7ba97a89797baba97b38797ba75a9b8a7a897b176ba75 4 7 (-120678882713050) box11145_7_gram1 box11145_7_gram6
private theorem box11145_7_gram0_checked : box11145_7_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_7_start = true :=
  Tree.checkToFrom_split_eq box11145_7_gram0_run box11145_7_gram0_left_eq box11145_7_gram0_right_eq box11145_7_gram1_checked box11145_7_gram6_checked

def box11145_7 : CoherenceTree 12 := .box box11145_7_gram0

theorem box11145_7_checked : box11145_7.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11145_7_gram0)
    box11145_7_start_eq box11145_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
