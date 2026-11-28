module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram658_left.bind (run row12112Orientation.signs 1 0xb082))).map Grid.toRows)
private def box12112_28_gram659_run0 : Option (Grid 12) := box12112_28_gram659_run0Rows.map Grid.ofRows
private theorem box12112_28_gram659_run0_eq : (box12112_28_gram658_left.bind (run row12112Orientation.signs 1 0xb082)) = box12112_28_gram659_run0 := by decide +kernel

private theorem box12112_28_gram659_run : box12112_28_gram658_left.bind (run row12112Orientation.signs 1 0xb082) = box12112_28_gram659_run0 :=
  box12112_28_gram659_run0_eq

private def box12112_28_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram659_run0 0 0 3 6 (44479290965040) false).map Grid.toRows)
private def box12112_28_gram659_left : Option (Grid 12) := box12112_28_gram659_leftRows.map Grid.ofRows
private theorem box12112_28_gram659_left_eq : splitChild? row12112Orientation.signs box12112_28_gram659_run0 0 0 3 6 (44479290965040) false = box12112_28_gram659_left := by decide +kernel

private def box12112_28_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram659_run0 0 0 3 6 (44479290965040) true).map Grid.toRows)
private def box12112_28_gram659_right : Option (Grid 12) := box12112_28_gram659_rightRows.map Grid.ofRows
private theorem box12112_28_gram659_right_eq : splitChild? row12112Orientation.signs box12112_28_gram659_run0 0 0 3 6 (44479290965040) true = box12112_28_gram659_right := by decide +kernel

private def box12112_28_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram659_left.bind (run row12112Orientation.signs 6 0x75637632653272833280b173))).map Grid.toRows)
private def box12112_28_gram660_run0 : Option (Grid 12) := box12112_28_gram660_run0Rows.map Grid.ofRows
private theorem box12112_28_gram660_run0_eq : (box12112_28_gram659_left.bind (run row12112Orientation.signs 6 0x75637632653272833280b173)) = box12112_28_gram660_run0 := by decide +kernel

private theorem box12112_28_gram660_run : box12112_28_gram659_left.bind (run row12112Orientation.signs 6 0x75637632653272833280b173) = box12112_28_gram660_run0 :=
  box12112_28_gram660_run0_eq

private def box12112_28_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram660_run0 0 0 2 8 (-179117886807345) false).map Grid.toRows)
private def box12112_28_gram660_left : Option (Grid 12) := box12112_28_gram660_leftRows.map Grid.ofRows
private theorem box12112_28_gram660_left_eq : splitChild? row12112Orientation.signs box12112_28_gram660_run0 0 0 2 8 (-179117886807345) false = box12112_28_gram660_left := by decide +kernel

private def box12112_28_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram660_run0 0 0 2 8 (-179117886807345) true).map Grid.toRows)
private def box12112_28_gram660_right : Option (Grid 12) := box12112_28_gram660_rightRows.map Grid.ofRows
private theorem box12112_28_gram660_right_eq : splitChild? row12112Orientation.signs box12112_28_gram660_run0 0 0 2 8 (-179117886807345) true = box12112_28_gram660_right := by decide +kernel

private def box12112_28_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram660_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram661_run0 : Option (Grid 12) := box12112_28_gram661_run0Rows.map Grid.ofRows
private theorem box12112_28_gram661_run0_eq : (box12112_28_gram660_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram661_run0 := by decide +kernel

private theorem box12112_28_gram661_run : box12112_28_gram660_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram661_run0 :=
  box12112_28_gram661_run0_eq

def box12112_28_gram661 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram661_checked : box12112_28_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram660_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram661_run (by decide +kernel)

private def box12112_28_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram660_right.bind (run row12112Orientation.signs 15 0xa052806250626052653260323280806260528632b387b87386535082b372))).map Grid.toRows)
private def box12112_28_gram662_run0 : Option (Grid 12) := box12112_28_gram662_run0Rows.map Grid.ofRows
private theorem box12112_28_gram662_run0_eq : (box12112_28_gram660_right.bind (run row12112Orientation.signs 15 0xa052806250626052653260323280806260528632b387b87386535082b372)) = box12112_28_gram662_run0 := by decide +kernel

private theorem box12112_28_gram662_run : box12112_28_gram660_right.bind (run row12112Orientation.signs 15 0xa052806250626052653260323280806260528632b387b87386535082b372) = box12112_28_gram662_run0 :=
  box12112_28_gram662_run0_eq

private def box12112_28_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram662_run0 0 0 3 6 (32717475763326) false).map Grid.toRows)
private def box12112_28_gram662_left : Option (Grid 12) := box12112_28_gram662_leftRows.map Grid.ofRows
private theorem box12112_28_gram662_left_eq : splitChild? row12112Orientation.signs box12112_28_gram662_run0 0 0 3 6 (32717475763326) false = box12112_28_gram662_left := by decide +kernel

private def box12112_28_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram662_run0 0 0 3 6 (32717475763326) true).map Grid.toRows)
private def box12112_28_gram662_right : Option (Grid 12) := box12112_28_gram662_rightRows.map Grid.ofRows
private theorem box12112_28_gram662_right_eq : splitChild? row12112Orientation.signs box12112_28_gram662_run0 0 0 3 6 (32717475763326) true = box12112_28_gram662_right := by decide +kernel

private def box12112_28_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram662_left.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062605276326532703275803280728572838673b263806250626052763265327032758032807082806250626052653270326032328072857283865353828062605265323280))).map Grid.toRows)
private def box12112_28_gram663_run0 : Option (Grid 12) := box12112_28_gram663_run0Rows.map Grid.ofRows
private theorem box12112_28_gram663_run0_eq : (box12112_28_gram662_left.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062605276326532703275803280728572838673b263806250626052763265327032758032807082806250626052653270326032328072857283865353828062605265323280)) = box12112_28_gram663_run0 := by decide +kernel

private def box12112_28_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_run0.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806260527632))).map Grid.toRows)
private def box12112_28_gram663_run32 : Option (Grid 12) := box12112_28_gram663_run32Rows.map Grid.ofRows
private theorem box12112_28_gram663_run32_eq : (box12112_28_gram663_run0.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806260527632)) = box12112_28_gram663_run32 := by decide +kernel

private def box12112_28_gram663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_run32.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b3728062506260527632653270327580328072857283))).map Grid.toRows)
private def box12112_28_gram663_run64 : Option (Grid 12) := box12112_28_gram663_run64Rows.map Grid.ofRows
private theorem box12112_28_gram663_run64_eq : (box12112_28_gram663_run32.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b3728062506260527632653270327580328072857283)) = box12112_28_gram663_run64 := by decide +kernel

private def box12112_28_gram663_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_run64.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532))).map Grid.toRows)
private def box12112_28_gram663_run96 : Option (Grid 12) := box12112_28_gram663_run96Rows.map Grid.ofRows
private theorem box12112_28_gram663_run96_eq : (box12112_28_gram663_run64.bind (run row12112Orientation.signs 32 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532)) = box12112_28_gram663_run96 := by decide +kernel

private def box12112_28_gram663_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_run96.bind (run row12112Orientation.signs 23 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b37280625062))).map Grid.toRows)
private def box12112_28_gram663_run128 : Option (Grid 12) := box12112_28_gram663_run128Rows.map Grid.ofRows
private theorem box12112_28_gram663_run128_eq : (box12112_28_gram663_run96.bind (run row12112Orientation.signs 23 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b37280625062)) = box12112_28_gram663_run128 := by decide +kernel

private theorem box12112_28_gram663_run : box12112_28_gram662_left.bind (run row12112Orientation.signs 151 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062605276326532703275803280728572838673b263806250626052763265327032758032807082806250626052653270326032328072857283865353828062605265323280) = box12112_28_gram663_run128 :=
  run_from_eq row12112Orientation.signs 32 119 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062605276326532703275803280728572838673b263806250626052763265327032758032807082806250626052653270326032328072857283865353828062605265323280 box12112_28_gram663_run0_eq (run_from_eq row12112Orientation.signs 32 87 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806260527632 box12112_28_gram663_run32_eq (run_from_eq row12112Orientation.signs 32 55 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b3728062506260527632653270327580328072857283 box12112_28_gram663_run64_eq (run_from_eq row12112Orientation.signs 32 23 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532 box12112_28_gram663_run96_eq (box12112_28_gram663_run128_eq))))

private def box12112_28_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram663_run128 0 0 2 8 (-171585502606901) false).map Grid.toRows)
private def box12112_28_gram663_left : Option (Grid 12) := box12112_28_gram663_leftRows.map Grid.ofRows
private theorem box12112_28_gram663_left_eq : splitChild? row12112Orientation.signs box12112_28_gram663_run128 0 0 2 8 (-171585502606901) false = box12112_28_gram663_left := by decide +kernel

private def box12112_28_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram663_run128 0 0 2 8 (-171585502606901) true).map Grid.toRows)
private def box12112_28_gram663_right : Option (Grid 12) := box12112_28_gram663_rightRows.map Grid.ofRows
private theorem box12112_28_gram663_right_eq : splitChild? row12112Orientation.signs box12112_28_gram663_run128 0 0 2 8 (-171585502606901) true = box12112_28_gram663_right := by decide +kernel

private def box12112_28_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram664_run0 : Option (Grid 12) := box12112_28_gram664_run0Rows.map Grid.ofRows
private theorem box12112_28_gram664_run0_eq : (box12112_28_gram663_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram664_run0 := by decide +kernel

private theorem box12112_28_gram664_run : box12112_28_gram663_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram664_run0 :=
  box12112_28_gram664_run0_eq

def box12112_28_gram664 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram664_checked : box12112_28_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram663_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram664_run (by decide +kernel)

private def box12112_28_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram663_right.bind (run row12112Orientation.signs 27 0x51bab1a5a1949172b132a13271325132a150a3b8a0b89286a3b5a2857285b5635163b06386535382b372863265326132513232802130))).map Grid.toRows)
private def box12112_28_gram665_run0 : Option (Grid 12) := box12112_28_gram665_run0Rows.map Grid.ofRows
private theorem box12112_28_gram665_run0_eq : (box12112_28_gram663_right.bind (run row12112Orientation.signs 27 0x51bab1a5a1949172b132a13271325132a150a3b8a0b89286a3b5a2857285b5635163b06386535382b372863265326132513232802130)) = box12112_28_gram665_run0 := by decide +kernel

private theorem box12112_28_gram665_run : box12112_28_gram663_right.bind (run row12112Orientation.signs 27 0x51bab1a5a1949172b132a13271325132a150a3b8a0b89286a3b5a2857285b5635163b06386535382b372863265326132513232802130) = box12112_28_gram665_run0 :=
  box12112_28_gram665_run0_eq

def box12112_28_gram665 : Tree 12 := .close 27 0x51bab1a5a1949172b132a13271325132a150a3b8a0b89286a3b5a2857285b5635163b06386535382b372863265326132513232802130
private theorem box12112_28_gram665_checked : box12112_28_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram663_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram665_run (by decide +kernel)

def box12112_28_gram663 : Tree 12 := .split 151 0xa3b772857283b263a7b25382b37280626052653275803280a2b8a8b5728572838673b563b2635382b372806250626052b832763265327032603275803280728572838673b2635382b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b372806250626052763265327032603275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b37280625062605276326532703275803280728572838673b263b3728062605276326532703275803280728572838673b263806250626052763265327032758032807082806250626052653270326032328072857283865353828062605265323280 2 8 (-171585502606901) box12112_28_gram664 box12112_28_gram665
private theorem box12112_28_gram663_checked : box12112_28_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram663_run box12112_28_gram663_left_eq box12112_28_gram663_right_eq box12112_28_gram664_checked box12112_28_gram665_checked

private def box12112_28_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram662_right.bind (run row12112Orientation.signs 32 0xb263b372a3b7b263a7b2b372b263b3727032728572836032758032807082806250628632653261327032328072857283b263865353828062605286326532328021305120))).map Grid.toRows)
private def box12112_28_gram666_run0 : Option (Grid 12) := box12112_28_gram666_run0Rows.map Grid.ofRows
private theorem box12112_28_gram666_run0_eq : (box12112_28_gram662_right.bind (run row12112Orientation.signs 32 0xb263b372a3b7b263a7b2b372b263b3727032728572836032758032807082806250628632653261327032328072857283b263865353828062605286326532328021305120)) = box12112_28_gram666_run0 := by decide +kernel

private def box12112_28_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram666_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_28_gram666_run32 : Option (Grid 12) := box12112_28_gram666_run32Rows.map Grid.ofRows
private theorem box12112_28_gram666_run32_eq : (box12112_28_gram666_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_28_gram666_run32 := by decide +kernel

private theorem box12112_28_gram666_run : box12112_28_gram662_right.bind (run row12112Orientation.signs 34 0xb263b372a3b7b263a7b2b372b263b3727032728572836032758032807082806250628632653261327032328072857283b263865353828062605286326532328021305120) = box12112_28_gram666_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372a3b7b263a7b2b372b263b3727032728572836032758032807082806250628632653261327032328072857283b263865353828062605286326532328021305120 box12112_28_gram666_run0_eq (box12112_28_gram666_run32_eq)

private def box12112_28_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram666_run32 0 0 2 8 (-171585502606901) false).map Grid.toRows)
private def box12112_28_gram666_left : Option (Grid 12) := box12112_28_gram666_leftRows.map Grid.ofRows
private theorem box12112_28_gram666_left_eq : splitChild? row12112Orientation.signs box12112_28_gram666_run32 0 0 2 8 (-171585502606901) false = box12112_28_gram666_left := by decide +kernel

private def box12112_28_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram666_run32 0 0 2 8 (-171585502606901) true).map Grid.toRows)
private def box12112_28_gram666_right : Option (Grid 12) := box12112_28_gram666_rightRows.map Grid.ofRows
private theorem box12112_28_gram666_right_eq : splitChild? row12112Orientation.signs box12112_28_gram666_run32 0 0 2 8 (-171585502606901) true = box12112_28_gram666_right := by decide +kernel

private def box12112_28_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram666_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram667_run0 : Option (Grid 12) := box12112_28_gram667_run0Rows.map Grid.ofRows
private theorem box12112_28_gram667_run0_eq : (box12112_28_gram666_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram667_run0 := by decide +kernel

private theorem box12112_28_gram667_run : box12112_28_gram666_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram667_run0 :=
  box12112_28_gram667_run0_eq

def box12112_28_gram667 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram667_checked : box12112_28_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram666_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram667_run (by decide +kernel)

private def box12112_28_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram666_right.bind (run row12112Orientation.signs 32 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286a8b5a3b5a285728572838673b563b2635382b872b37286327632653275803280a150a0b8a8b572857583b563b2635163b06353825082b872b3728062b8328632))).map Grid.toRows)
private def box12112_28_gram668_run0 : Option (Grid 12) := box12112_28_gram668_run0Rows.map Grid.ofRows
private theorem box12112_28_gram668_run0_eq : (box12112_28_gram666_right.bind (run row12112Orientation.signs 32 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286a8b5a3b5a285728572838673b563b2635382b872b37286327632653275803280a150a0b8a8b572857583b563b2635163b06353825082b872b3728062b8328632)) = box12112_28_gram668_run0 := by decide +kernel

private def box12112_28_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram668_run0.bind (run row12112Orientation.signs 16 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286))).map Grid.toRows)
private def box12112_28_gram668_run32 : Option (Grid 12) := box12112_28_gram668_run32Rows.map Grid.ofRows
private theorem box12112_28_gram668_run32_eq : (box12112_28_gram668_run0.bind (run row12112Orientation.signs 16 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286)) = box12112_28_gram668_run32 := by decide +kernel

private theorem box12112_28_gram668_run : box12112_28_gram666_right.bind (run row12112Orientation.signs 48 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286a8b5a3b5a285728572838673b563b2635382b872b37286327632653275803280a150a0b8a8b572857583b563b2635163b06353825082b872b3728062b8328632) = box12112_28_gram668_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286a8b5a3b5a285728572838673b563b2635382b872b37286327632653275803280a150a0b8a8b572857583b563b2635163b06353825082b872b3728062b8328632 box12112_28_gram668_run0_eq (box12112_28_gram668_run32_eq)

def box12112_28_gram668 : Tree 12 := .close 48 0x8032325151baa194b563b372b1729172b132a132713251322130a3b8a2b89286a8b5a3b5a285728572838673b563b2635382b872b37286327632653275803280a150a0b8a8b572857583b563b2635163b06353825082b872b3728062b8328632
private theorem box12112_28_gram668_checked : box12112_28_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram666_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram668_run (by decide +kernel)

def box12112_28_gram666 : Tree 12 := .split 34 0xb263b372a3b7b263a7b2b372b263b3727032728572836032758032807082806250628632653261327032328072857283b263865353828062605286326532328021305120 2 8 (-171585502606901) box12112_28_gram667 box12112_28_gram668
private theorem box12112_28_gram666_checked : box12112_28_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram662_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram666_run box12112_28_gram666_left_eq box12112_28_gram666_right_eq box12112_28_gram667_checked box12112_28_gram668_checked

def box12112_28_gram662 : Tree 12 := .split 15 0xa052806250626052653260323280806260528632b387b87386535082b372 3 6 (32717475763326) box12112_28_gram663 box12112_28_gram666
private theorem box12112_28_gram662_checked : box12112_28_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram660_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram662_run box12112_28_gram662_left_eq box12112_28_gram662_right_eq box12112_28_gram663_checked box12112_28_gram666_checked

def box12112_28_gram660 : Tree 12 := .split 6 0x75637632653272833280b173 2 8 (-179117886807345) box12112_28_gram661 box12112_28_gram662
private theorem box12112_28_gram660_checked : box12112_28_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram659_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram660_run box12112_28_gram660_left_eq box12112_28_gram660_right_eq box12112_28_gram661_checked box12112_28_gram662_checked

private def box12112_28_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram659_right.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_28_gram669_run0 : Option (Grid 12) := box12112_28_gram669_run0Rows.map Grid.ofRows
private theorem box12112_28_gram669_run0_eq : (box12112_28_gram659_right.bind (run row12112Orientation.signs 1 0xb173)) = box12112_28_gram669_run0 := by decide +kernel

private theorem box12112_28_gram669_run : box12112_28_gram659_right.bind (run row12112Orientation.signs 1 0xb173) = box12112_28_gram669_run0 :=
  box12112_28_gram669_run0_eq

private def box12112_28_gram669_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram669_run0 0 0 2 8 (-186309711659752) false).map Grid.toRows)
private def box12112_28_gram669_left : Option (Grid 12) := box12112_28_gram669_leftRows.map Grid.ofRows
private theorem box12112_28_gram669_left_eq : splitChild? row12112Orientation.signs box12112_28_gram669_run0 0 0 2 8 (-186309711659752) false = box12112_28_gram669_left := by decide +kernel

private def box12112_28_gram669_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram669_run0 0 0 2 8 (-186309711659752) true).map Grid.toRows)
private def box12112_28_gram669_right : Option (Grid 12) := box12112_28_gram669_rightRows.map Grid.ofRows
private theorem box12112_28_gram669_right_eq : splitChild? row12112Orientation.signs box12112_28_gram669_run0 0 0 2 8 (-186309711659752) true = box12112_28_gram669_right := by decide +kernel

private def box12112_28_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram669_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram670_run0 : Option (Grid 12) := box12112_28_gram670_run0Rows.map Grid.ofRows
private theorem box12112_28_gram670_run0_eq : (box12112_28_gram669_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram670_run0 := by decide +kernel

private theorem box12112_28_gram670_run : box12112_28_gram669_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram670_run0 :=
  box12112_28_gram670_run0_eq

def box12112_28_gram670 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram670_checked : box12112_28_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram669_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram670_run (by decide +kernel)

private def box12112_28_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram669_right.bind (run row12112Orientation.signs 9 0x512021305063328080628632653260323280))).map Grid.toRows)
private def box12112_28_gram671_run0 : Option (Grid 12) := box12112_28_gram671_run0Rows.map Grid.ofRows
private theorem box12112_28_gram671_run0_eq : (box12112_28_gram669_right.bind (run row12112Orientation.signs 9 0x512021305063328080628632653260323280)) = box12112_28_gram671_run0 := by decide +kernel

private theorem box12112_28_gram671_run : box12112_28_gram669_right.bind (run row12112Orientation.signs 9 0x512021305063328080628632653260323280) = box12112_28_gram671_run0 :=
  box12112_28_gram671_run0_eq

private def box12112_28_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram671_run0 0 0 3 6 (56241106166754) false).map Grid.toRows)
private def box12112_28_gram671_left : Option (Grid 12) := box12112_28_gram671_leftRows.map Grid.ofRows
private theorem box12112_28_gram671_left_eq : splitChild? row12112Orientation.signs box12112_28_gram671_run0 0 0 3 6 (56241106166754) false = box12112_28_gram671_left := by decide +kernel

private def box12112_28_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram671_run0 0 0 3 6 (56241106166754) true).map Grid.toRows)
private def box12112_28_gram671_right : Option (Grid 12) := box12112_28_gram671_rightRows.map Grid.ofRows
private theorem box12112_28_gram671_right_eq : splitChild? row12112Orientation.signs box12112_28_gram671_run0 0 0 3 6 (56241106166754) true = box12112_28_gram671_right := by decide +kernel

private def box12112_28_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram671_left.bind (run row12112Orientation.signs 2 0x76327283))).map Grid.toRows)
private def box12112_28_gram672_run0 : Option (Grid 12) := box12112_28_gram672_run0Rows.map Grid.ofRows
private theorem box12112_28_gram672_run0_eq : (box12112_28_gram671_left.bind (run row12112Orientation.signs 2 0x76327283)) = box12112_28_gram672_run0 := by decide +kernel

private theorem box12112_28_gram672_run : box12112_28_gram671_left.bind (run row12112Orientation.signs 2 0x76327283) = box12112_28_gram672_run0 :=
  box12112_28_gram672_run0_eq

private def box12112_28_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram672_run0 0 0 2 8 (-175181415033105) false).map Grid.toRows)
private def box12112_28_gram672_left : Option (Grid 12) := box12112_28_gram672_leftRows.map Grid.ofRows
private theorem box12112_28_gram672_left_eq : splitChild? row12112Orientation.signs box12112_28_gram672_run0 0 0 2 8 (-175181415033105) false = box12112_28_gram672_left := by decide +kernel

private def box12112_28_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram672_run0 0 0 2 8 (-175181415033105) true).map Grid.toRows)
private def box12112_28_gram672_right : Option (Grid 12) := box12112_28_gram672_rightRows.map Grid.ofRows
private theorem box12112_28_gram672_right_eq : splitChild? row12112Orientation.signs box12112_28_gram672_run0 0 0 2 8 (-175181415033105) true = box12112_28_gram672_right := by decide +kernel

private def box12112_28_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram672_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram673_run0 : Option (Grid 12) := box12112_28_gram673_run0Rows.map Grid.ofRows
private theorem box12112_28_gram673_run0_eq : (box12112_28_gram672_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram673_run0 := by decide +kernel

private theorem box12112_28_gram673_run : box12112_28_gram672_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram673_run0 :=
  box12112_28_gram673_run0_eq

def box12112_28_gram673 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram673_checked : box12112_28_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram672_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram673_run (by decide +kernel)

private def box12112_28_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram672_right.bind (run row12112Orientation.signs 32 0x5120a3b7a8b57285b563b263a7b25382b372758032802130b2635063b37272857283b263b3728062b8327032603275803280b263b3728062a052653270326032328072857563b2635082b37280628632))).map Grid.toRows)
private def box12112_28_gram674_run0 : Option (Grid 12) := box12112_28_gram674_run0Rows.map Grid.ofRows
private theorem box12112_28_gram674_run0_eq : (box12112_28_gram672_right.bind (run row12112Orientation.signs 32 0x5120a3b7a8b57285b563b263a7b25382b372758032802130b2635063b37272857283b263b3728062b8327032603275803280b263b3728062a052653270326032328072857563b2635082b37280628632)) = box12112_28_gram674_run0 := by decide +kernel

private def box12112_28_gram674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram674_run0.bind (run row12112Orientation.signs 8 0x5120a3b7a8b57285b563b263a7b25382))).map Grid.toRows)
private def box12112_28_gram674_run32 : Option (Grid 12) := box12112_28_gram674_run32Rows.map Grid.ofRows
private theorem box12112_28_gram674_run32_eq : (box12112_28_gram674_run0.bind (run row12112Orientation.signs 8 0x5120a3b7a8b57285b563b263a7b25382)) = box12112_28_gram674_run32 := by decide +kernel

private theorem box12112_28_gram674_run : box12112_28_gram672_right.bind (run row12112Orientation.signs 40 0x5120a3b7a8b57285b563b263a7b25382b372758032802130b2635063b37272857283b263b3728062b8327032603275803280b263b3728062a052653270326032328072857563b2635082b37280628632) = box12112_28_gram674_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x5120a3b7a8b57285b563b263a7b25382b372758032802130b2635063b37272857283b263b3728062b8327032603275803280b263b3728062a052653270326032328072857563b2635082b37280628632 box12112_28_gram674_run0_eq (box12112_28_gram674_run32_eq)

private def box12112_28_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram674_run32 0 0 2 3 (36290405416618) false).map Grid.toRows)
private def box12112_28_gram674_left : Option (Grid 12) := box12112_28_gram674_leftRows.map Grid.ofRows
private theorem box12112_28_gram674_left_eq : splitChild? row12112Orientation.signs box12112_28_gram674_run32 0 0 2 3 (36290405416618) false = box12112_28_gram674_left := by decide +kernel

private def box12112_28_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram674_run32 0 0 2 3 (36290405416618) true).map Grid.toRows)
private def box12112_28_gram674_right : Option (Grid 12) := box12112_28_gram674_rightRows.map Grid.ofRows
private theorem box12112_28_gram674_right_eq : splitChild? row12112Orientation.signs box12112_28_gram674_run32 0 0 2 3 (36290405416618) true = box12112_28_gram674_right := by decide +kernel

private def box12112_28_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram674_left.bind (run row12112Orientation.signs 30 0x503151bab1a5b563b372b5326532b132a132a150a3b8a2b8a0b8a8b5a3b5a285728575837283b563b2635163b0635382b372b8326532613251322130))).map Grid.toRows)
private def box12112_28_gram675_run0 : Option (Grid 12) := box12112_28_gram675_run0Rows.map Grid.ofRows
private theorem box12112_28_gram675_run0_eq : (box12112_28_gram674_left.bind (run row12112Orientation.signs 30 0x503151bab1a5b563b372b5326532b132a132a150a3b8a2b8a0b8a8b5a3b5a285728575837283b563b2635163b0635382b372b8326532613251322130)) = box12112_28_gram675_run0 := by decide +kernel

private theorem box12112_28_gram675_run : box12112_28_gram674_left.bind (run row12112Orientation.signs 30 0x503151bab1a5b563b372b5326532b132a132a150a3b8a2b8a0b8a8b5a3b5a285728575837283b563b2635163b0635382b372b8326532613251322130) = box12112_28_gram675_run0 :=
  box12112_28_gram675_run0_eq

def box12112_28_gram675 : Tree 12 := .close 30 0x503151bab1a5b563b372b5326532b132a132a150a3b8a2b8a0b8a8b5a3b5a285728575837283b563b2635163b0635382b372b8326532613251322130
private theorem box12112_28_gram675_checked : box12112_28_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram674_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram675_run (by decide +kernel)

private def box12112_28_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram674_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram676_run0 : Option (Grid 12) := box12112_28_gram676_run0Rows.map Grid.ofRows
private theorem box12112_28_gram676_run0_eq : (box12112_28_gram674_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram676_run0 := by decide +kernel

private theorem box12112_28_gram676_run : box12112_28_gram674_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram676_run0 :=
  box12112_28_gram676_run0_eq

def box12112_28_gram676 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram676_checked : box12112_28_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram674_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram676_run (by decide +kernel)

def box12112_28_gram674 : Tree 12 := .split 40 0x5120a3b7a8b57285b563b263a7b25382b372758032802130b2635063b37272857283b263b3728062b8327032603275803280b263b3728062a052653270326032328072857563b2635082b37280628632 2 3 (36290405416618) box12112_28_gram675 box12112_28_gram676
private theorem box12112_28_gram674_checked : box12112_28_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram672_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram674_run box12112_28_gram674_left_eq box12112_28_gram674_right_eq box12112_28_gram675_checked box12112_28_gram676_checked

def box12112_28_gram672 : Tree 12 := .split 2 0x76327283 2 8 (-175181415033105) box12112_28_gram673 box12112_28_gram674
private theorem box12112_28_gram672_checked : box12112_28_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram671_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram672_run box12112_28_gram672_left_eq box12112_28_gram672_right_eq box12112_28_gram673_checked box12112_28_gram674_checked

private def box12112_28_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram671_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_28_gram677_run0 : Option (Grid 12) := box12112_28_gram677_run0Rows.map Grid.ofRows
private theorem box12112_28_gram677_run0_eq : (box12112_28_gram671_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_28_gram677_run0 := by decide +kernel

private theorem box12112_28_gram677_run : box12112_28_gram671_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_28_gram677_run0 :=
  box12112_28_gram677_run0_eq

private def box12112_28_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram677_run0 0 0 2 8 (-175181415033105) false).map Grid.toRows)
private def box12112_28_gram677_left : Option (Grid 12) := box12112_28_gram677_leftRows.map Grid.ofRows
private theorem box12112_28_gram677_left_eq : splitChild? row12112Orientation.signs box12112_28_gram677_run0 0 0 2 8 (-175181415033105) false = box12112_28_gram677_left := by decide +kernel

private def box12112_28_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram677_run0 0 0 2 8 (-175181415033105) true).map Grid.toRows)
private def box12112_28_gram677_right : Option (Grid 12) := box12112_28_gram677_rightRows.map Grid.ofRows
private theorem box12112_28_gram677_right_eq : splitChild? row12112Orientation.signs box12112_28_gram677_run0 0 0 2 8 (-175181415033105) true = box12112_28_gram677_right := by decide +kernel

private def box12112_28_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram677_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_28_gram678_run0 : Option (Grid 12) := box12112_28_gram678_run0Rows.map Grid.ofRows
private theorem box12112_28_gram678_run0_eq : (box12112_28_gram677_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_28_gram678_run0 := by decide +kernel

private theorem box12112_28_gram678_run : box12112_28_gram677_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_28_gram678_run0 :=
  box12112_28_gram678_run0_eq

def box12112_28_gram678 : Tree 12 := .close 1 0x8120
private theorem box12112_28_gram678_checked : box12112_28_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram678_run (by decide +kernel)

private def box12112_28_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram677_right.bind (run row12112Orientation.signs 23 0x72857563b26376b2b3726532b263b372b263b372a052728572837563b26353823280768351635382508280628632))).map Grid.toRows)
private def box12112_28_gram679_run0 : Option (Grid 12) := box12112_28_gram679_run0Rows.map Grid.ofRows
private theorem box12112_28_gram679_run0_eq : (box12112_28_gram677_right.bind (run row12112Orientation.signs 23 0x72857563b26376b2b3726532b263b372b263b372a052728572837563b26353823280768351635382508280628632)) = box12112_28_gram679_run0 := by decide +kernel

private theorem box12112_28_gram679_run : box12112_28_gram677_right.bind (run row12112Orientation.signs 23 0x72857563b26376b2b3726532b263b372b263b372a052728572837563b26353823280768351635382508280628632) = box12112_28_gram679_run0 :=
  box12112_28_gram679_run0_eq

private def box12112_28_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram679_run0 0 0 2 3 (38468899513411) false).map Grid.toRows)
private def box12112_28_gram679_left : Option (Grid 12) := box12112_28_gram679_leftRows.map Grid.ofRows
private theorem box12112_28_gram679_left_eq : splitChild? row12112Orientation.signs box12112_28_gram679_run0 0 0 2 3 (38468899513411) false = box12112_28_gram679_left := by decide +kernel

private def box12112_28_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram679_run0 0 0 2 3 (38468899513411) true).map Grid.toRows)
private def box12112_28_gram679_right : Option (Grid 12) := box12112_28_gram679_rightRows.map Grid.ofRows
private theorem box12112_28_gram679_right_eq : splitChild? row12112Orientation.signs box12112_28_gram679_run0 0 0 2 3 (38468899513411) true = box12112_28_gram679_right := by decide +kernel

private def box12112_28_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram679_left.bind (run row12112Orientation.signs 32 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8a8b5a3b5a2857285b873b5637563b263b06376b2b372653240515120421054baa3b7a8b5728575837283b563b263a7b25382b372b83265325132803260322130))).map Grid.toRows)
private def box12112_28_gram680_run0 : Option (Grid 12) := box12112_28_gram680_run0Rows.map Grid.ofRows
private theorem box12112_28_gram680_run0_eq : (box12112_28_gram679_left.bind (run row12112Orientation.signs 32 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8a8b5a3b5a2857285b873b5637563b263b06376b2b372653240515120421054baa3b7a8b5728575837283b563b263a7b25382b372b83265325132803260322130)) = box12112_28_gram680_run0 := by decide +kernel

private def box12112_28_gram680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram680_run0.bind (run row12112Orientation.signs 26 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8))).map Grid.toRows)
private def box12112_28_gram680_run32 : Option (Grid 12) := box12112_28_gram680_run32Rows.map Grid.ofRows
private theorem box12112_28_gram680_run32_eq : (box12112_28_gram680_run0.bind (run row12112Orientation.signs 26 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8)) = box12112_28_gram680_run32 := by decide +kernel

private theorem box12112_28_gram680_run : box12112_28_gram679_left.bind (run row12112Orientation.signs 58 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8a8b5a3b5a2857285b873b5637563b263b06376b2b372653240515120421054baa3b7a8b5728575837283b563b263a7b25382b372b83265325132803260322130) = box12112_28_gram680_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8a8b5a3b5a2857285b873b5637563b263b06376b2b372653240515120421054baa3b7a8b5728575837283b563b263a7b25382b372b83265325132803260322130 box12112_28_gram680_run0_eq (box12112_28_gram680_run32_eq)

def box12112_28_gram680 : Tree 12 := .close 58 0xb04343b2b372b342b43243514251405154ba51ba7285b5637563b26376b2b372b172b432b132a1324280a1504310a3b8a2b8a0b8a8b5a3b5a2857285b873b5637563b263b06376b2b372653240515120421054baa3b7a8b5728575837283b563b263a7b25382b372b83265325132803260322130
private theorem box12112_28_gram680_checked : box12112_28_gram680.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram679_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram680_run (by decide +kernel)

private def box12112_28_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram679_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram681_run0 : Option (Grid 12) := box12112_28_gram681_run0Rows.map Grid.ofRows
private theorem box12112_28_gram681_run0_eq : (box12112_28_gram679_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram681_run0 := by decide +kernel

private theorem box12112_28_gram681_run : box12112_28_gram679_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram681_run0 :=
  box12112_28_gram681_run0_eq

def box12112_28_gram681 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram681_checked : box12112_28_gram681.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram679_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram681_run (by decide +kernel)

def box12112_28_gram679 : Tree 12 := .split 23 0x72857563b26376b2b3726532b263b372b263b372a052728572837563b26353823280768351635382508280628632 2 3 (38468899513411) box12112_28_gram680 box12112_28_gram681
private theorem box12112_28_gram679_checked : box12112_28_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram677_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram679_run box12112_28_gram679_left_eq box12112_28_gram679_right_eq box12112_28_gram680_checked box12112_28_gram681_checked

def box12112_28_gram677 : Tree 12 := .split 1 0x6132 2 8 (-175181415033105) box12112_28_gram678 box12112_28_gram679
private theorem box12112_28_gram677_checked : box12112_28_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram671_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram677_run box12112_28_gram677_left_eq box12112_28_gram677_right_eq box12112_28_gram678_checked box12112_28_gram679_checked

def box12112_28_gram671 : Tree 12 := .split 9 0x512021305063328080628632653260323280 3 6 (56241106166754) box12112_28_gram672 box12112_28_gram677
private theorem box12112_28_gram671_checked : box12112_28_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram669_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram671_run box12112_28_gram671_left_eq box12112_28_gram671_right_eq box12112_28_gram672_checked box12112_28_gram677_checked

def box12112_28_gram669 : Tree 12 := .split 1 0xb173 2 8 (-186309711659752) box12112_28_gram670 box12112_28_gram671
private theorem box12112_28_gram669_checked : box12112_28_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram659_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram669_run box12112_28_gram669_left_eq box12112_28_gram669_right_eq box12112_28_gram670_checked box12112_28_gram671_checked

def box12112_28_gram659 : Tree 12 := .split 1 0xb082 3 6 (44479290965040) box12112_28_gram660 box12112_28_gram669
theorem box12112_28_gram659_checked : box12112_28_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram659_run box12112_28_gram659_left_eq box12112_28_gram659_right_eq box12112_28_gram660_checked box12112_28_gram669_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
