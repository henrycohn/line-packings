module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram625_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132))).map Grid.toRows)
private def box12112_23_gram653_run0 : Option (Grid 12) := box12112_23_gram653_run0Rows.map Grid.ofRows
private theorem box12112_23_gram653_run0_eq : (box12112_23_gram625_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132)) = box12112_23_gram653_run0 := by decide +kernel

private theorem box12112_23_gram653_run : box12112_23_gram625_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132) = box12112_23_gram653_run0 :=
  box12112_23_gram653_run0_eq

private def box12112_23_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram653_run0 0 0 2 8 (-139903880076991) false).map Grid.toRows)
private def box12112_23_gram653_left : Option (Grid 12) := box12112_23_gram653_leftRows.map Grid.ofRows
private theorem box12112_23_gram653_left_eq : splitChild? row12112Orientation.signs box12112_23_gram653_run0 0 0 2 8 (-139903880076991) false = box12112_23_gram653_left := by decide +kernel

private def box12112_23_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram653_run0 0 0 2 8 (-139903880076991) true).map Grid.toRows)
private def box12112_23_gram653_right : Option (Grid 12) := box12112_23_gram653_rightRows.map Grid.ofRows
private theorem box12112_23_gram653_right_eq : splitChild? row12112Orientation.signs box12112_23_gram653_run0 0 0 2 8 (-139903880076991) true = box12112_23_gram653_right := by decide +kernel

private def box12112_23_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram653_left.bind (run row12112Orientation.signs 2 0xb173a285))).map Grid.toRows)
private def box12112_23_gram654_run0 : Option (Grid 12) := box12112_23_gram654_run0Rows.map Grid.ofRows
private theorem box12112_23_gram654_run0_eq : (box12112_23_gram653_left.bind (run row12112Orientation.signs 2 0xb173a285)) = box12112_23_gram654_run0 := by decide +kernel

private theorem box12112_23_gram654_run : box12112_23_gram653_left.bind (run row12112Orientation.signs 2 0xb173a285) = box12112_23_gram654_run0 :=
  box12112_23_gram654_run0_eq

private def box12112_23_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram654_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram654_left : Option (Grid 12) := box12112_23_gram654_leftRows.map Grid.ofRows
private theorem box12112_23_gram654_left_eq : splitChild? row12112Orientation.signs box12112_23_gram654_run0 0 0 2 3 (38978760866757) false = box12112_23_gram654_left := by decide +kernel

private def box12112_23_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram654_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram654_right : Option (Grid 12) := box12112_23_gram654_rightRows.map Grid.ofRows
private theorem box12112_23_gram654_right_eq : splitChild? row12112Orientation.signs box12112_23_gram654_run0 0 0 2 3 (38978760866757) true = box12112_23_gram654_right := by decide +kernel

private def box12112_23_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram654_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b37275327285b263728351322130))).map Grid.toRows)
private def box12112_23_gram655_run0 : Option (Grid 12) := box12112_23_gram655_run0Rows.map Grid.ofRows
private theorem box12112_23_gram655_run0_eq : (box12112_23_gram654_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b37275327285b263728351322130)) = box12112_23_gram655_run0 := by decide +kernel

private theorem box12112_23_gram655_run : box12112_23_gram654_left.bind (run row12112Orientation.signs 13 0x7285b263b37275327285b263b37275327285b263728351322130) = box12112_23_gram655_run0 :=
  box12112_23_gram655_run0_eq

private def box12112_23_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram655_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram655_left : Option (Grid 12) := box12112_23_gram655_leftRows.map Grid.ofRows
private theorem box12112_23_gram655_left_eq : splitChild? row12112Orientation.signs box12112_23_gram655_run0 0 0 3 6 (54350821577073) false = box12112_23_gram655_left := by decide +kernel

private def box12112_23_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram655_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram655_right : Option (Grid 12) := box12112_23_gram655_rightRows.map Grid.ofRows
private theorem box12112_23_gram655_right_eq : splitChild? row12112Orientation.signs box12112_23_gram655_run0 0 0 3 6 (54350821577073) true = box12112_23_gram655_right := by decide +kernel

private def box12112_23_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram655_left.bind (run row12112Orientation.signs 5 0xb2635163b37265326132))).map Grid.toRows)
private def box12112_23_gram656_run0 : Option (Grid 12) := box12112_23_gram656_run0Rows.map Grid.ofRows
private theorem box12112_23_gram656_run0_eq : (box12112_23_gram655_left.bind (run row12112Orientation.signs 5 0xb2635163b37265326132)) = box12112_23_gram656_run0 := by decide +kernel

private theorem box12112_23_gram656_run : box12112_23_gram655_left.bind (run row12112Orientation.signs 5 0xb2635163b37265326132) = box12112_23_gram656_run0 :=
  box12112_23_gram656_run0_eq

private def box12112_23_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram656_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram656_left : Option (Grid 12) := box12112_23_gram656_leftRows.map Grid.ofRows
private theorem box12112_23_gram656_left_eq : splitChild? row12112Orientation.signs box12112_23_gram656_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram656_left := by decide +kernel

private def box12112_23_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram656_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram656_right : Option (Grid 12) := box12112_23_gram656_rightRows.map Grid.ofRows
private theorem box12112_23_gram656_right_eq : splitChild? row12112Orientation.signs box12112_23_gram656_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram656_right := by decide +kernel

private def box12112_23_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram656_left.bind (run row12112Orientation.signs 15 0xa3b6b263b372a8b57285b563b263b372753272857532a28572835082b832))).map Grid.toRows)
private def box12112_23_gram657_run0 : Option (Grid 12) := box12112_23_gram657_run0Rows.map Grid.ofRows
private theorem box12112_23_gram657_run0_eq : (box12112_23_gram656_left.bind (run row12112Orientation.signs 15 0xa3b6b263b372a8b57285b563b263b372753272857532a28572835082b832)) = box12112_23_gram657_run0 := by decide +kernel

private theorem box12112_23_gram657_run : box12112_23_gram656_left.bind (run row12112Orientation.signs 15 0xa3b6b263b372a8b57285b563b263b372753272857532a28572835082b832) = box12112_23_gram657_run0 :=
  box12112_23_gram657_run0_eq

private def box12112_23_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram657_run0 0 0 2 3 (32510292184609) false).map Grid.toRows)
private def box12112_23_gram657_left : Option (Grid 12) := box12112_23_gram657_leftRows.map Grid.ofRows
private theorem box12112_23_gram657_left_eq : splitChild? row12112Orientation.signs box12112_23_gram657_run0 0 0 2 3 (32510292184609) false = box12112_23_gram657_left := by decide +kernel

private def box12112_23_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram657_run0 0 0 2 3 (32510292184609) true).map Grid.toRows)
private def box12112_23_gram657_right : Option (Grid 12) := box12112_23_gram657_rightRows.map Grid.ofRows
private theorem box12112_23_gram657_right_eq : splitChild? row12112Orientation.signs box12112_23_gram657_run0 0 0 2 3 (32510292184609) true = box12112_23_gram657_right := by decide +kernel

private def box12112_23_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram657_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5b873b563b26343b2b372b362a15242514051421054baa2b8a8b57283b873b563b2635163b372b3626532613251322130))).map Grid.toRows)
private def box12112_23_gram658_run0 : Option (Grid 12) := box12112_23_gram658_run0Rows.map Grid.ofRows
private theorem box12112_23_gram658_run0_eq : (box12112_23_gram657_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5b873b563b26343b2b372b362a15242514051421054baa2b8a8b57283b873b563b2635163b372b3626532613251322130)) = box12112_23_gram658_run0 := by decide +kernel

private def box12112_23_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram658_run0.bind (run row12112Orientation.signs 2 0xb1a4b432))).map Grid.toRows)
private def box12112_23_gram658_run32 : Option (Grid 12) := box12112_23_gram658_run32Rows.map Grid.ofRows
private theorem box12112_23_gram658_run32_eq : (box12112_23_gram658_run0.bind (run row12112Orientation.signs 2 0xb1a4b432)) = box12112_23_gram658_run32 := by decide +kernel

private theorem box12112_23_gram658_run : box12112_23_gram657_left.bind (run row12112Orientation.signs 34 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5b873b563b26343b2b372b362a15242514051421054baa2b8a8b57283b873b563b2635163b372b3626532613251322130) = box12112_23_gram658_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5b873b563b26343b2b372b362a15242514051421054baa2b8a8b57283b873b563b2635163b372b3626532613251322130 box12112_23_gram658_run0_eq (box12112_23_gram658_run32_eq)

def box12112_23_gram658 : Tree 12 := .close 34 0xb1a4b432b132a132a34142314310a2b8a8b5a3b5b873b563b26343b2b372b362a15242514051421054baa2b8a8b57283b873b563b2635163b372b3626532613251322130
private theorem box12112_23_gram658_checked : box12112_23_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram657_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram658_run (by decide +kernel)

private def box12112_23_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram657_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b1423143104296b1a543b2b3729271645142514051a150421054baa0b8a8b5a085b563b263b06380625062b83286326532b132713261325132b03260322130))).map Grid.toRows)
private def box12112_23_gram659_run0 : Option (Grid 12) := box12112_23_gram659_run0Rows.map Grid.ofRows
private theorem box12112_23_gram659_run0_eq : (box12112_23_gram657_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b132a2b1423143104296b1a543b2b3729271645142514051a150421054baa0b8a8b5a085b563b263b06380625062b83286326532b132713261325132b03260322130)) = box12112_23_gram659_run0 := by decide +kernel

private def box12112_23_gram659_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram659_run0.bind (run row12112Orientation.signs 4 0xb1a4a152b432b132))).map Grid.toRows)
private def box12112_23_gram659_run32 : Option (Grid 12) := box12112_23_gram659_run32Rows.map Grid.ofRows
private theorem box12112_23_gram659_run32_eq : (box12112_23_gram659_run0.bind (run row12112Orientation.signs 4 0xb1a4a152b432b132)) = box12112_23_gram659_run32 := by decide +kernel

private theorem box12112_23_gram659_run : box12112_23_gram657_right.bind (run row12112Orientation.signs 36 0xb1a4a152b432b132a2b1423143104296b1a543b2b3729271645142514051a150421054baa0b8a8b5a085b563b263b06380625062b83286326532b132713261325132b03260322130) = box12112_23_gram659_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb1a4a152b432b132a2b1423143104296b1a543b2b3729271645142514051a150421054baa0b8a8b5a085b563b263b06380625062b83286326532b132713261325132b03260322130 box12112_23_gram659_run0_eq (box12112_23_gram659_run32_eq)

def box12112_23_gram659 : Tree 12 := .close 36 0xb1a4a152b432b132a2b1423143104296b1a543b2b3729271645142514051a150421054baa0b8a8b5a085b563b263b06380625062b83286326532b132713261325132b03260322130
private theorem box12112_23_gram659_checked : box12112_23_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram657_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram659_run (by decide +kernel)

def box12112_23_gram657 : Tree 12 := .split 15 0xa3b6b263b372a8b57285b563b263b372753272857532a28572835082b832 2 3 (32510292184609) box12112_23_gram658 box12112_23_gram659
private theorem box12112_23_gram657_checked : box12112_23_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram656_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram657_run box12112_23_gram657_left_eq box12112_23_gram657_right_eq box12112_23_gram658_checked box12112_23_gram659_checked

private def box12112_23_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram656_right.bind (run row12112Orientation.signs 27 0x51bab1a5b532b132a186a8b5b863b563b263a6b2b372b832653281325132a2b85386a8b5b873b863b563b2638163b372863272838652))).map Grid.toRows)
private def box12112_23_gram660_run0 : Option (Grid 12) := box12112_23_gram660_run0Rows.map Grid.ofRows
private theorem box12112_23_gram660_run0_eq : (box12112_23_gram656_right.bind (run row12112Orientation.signs 27 0x51bab1a5b532b132a186a8b5b863b563b263a6b2b372b832653281325132a2b85386a8b5b873b863b563b2638163b372863272838652)) = box12112_23_gram660_run0 := by decide +kernel

private theorem box12112_23_gram660_run : box12112_23_gram656_right.bind (run row12112Orientation.signs 27 0x51bab1a5b532b132a186a8b5b863b563b263a6b2b372b832653281325132a2b85386a8b5b873b863b563b2638163b372863272838652) = box12112_23_gram660_run0 :=
  box12112_23_gram660_run0_eq

def box12112_23_gram660 : Tree 12 := .close 27 0x51bab1a5b532b132a186a8b5b863b563b263a6b2b372b832653281325132a2b85386a8b5b873b863b563b2638163b372863272838652
private theorem box12112_23_gram660_checked : box12112_23_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram656_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram660_run (by decide +kernel)

def box12112_23_gram656 : Tree 12 := .split 5 0xb2635163b37265326132 2 8 (-151290085734444) box12112_23_gram657 box12112_23_gram660
private theorem box12112_23_gram656_checked : box12112_23_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram655_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram656_run box12112_23_gram656_left_eq box12112_23_gram656_right_eq box12112_23_gram657_checked box12112_23_gram660_checked

private def box12112_23_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram655_right.bind (run row12112Orientation.signs 32 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362b532728576b37563b26376b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_23_gram661_run0 : Option (Grid 12) := box12112_23_gram661_run0Rows.map Grid.ofRows
private theorem box12112_23_gram661_run0_eq : (box12112_23_gram655_right.bind (run row12112Orientation.signs 32 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362b532728576b37563b26376b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132)) = box12112_23_gram661_run0 := by decide +kernel

private def box12112_23_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram661_run0.bind (run row12112Orientation.signs 32 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362))).map Grid.toRows)
private def box12112_23_gram661_run32 : Option (Grid 12) := box12112_23_gram661_run32Rows.map Grid.ofRows
private theorem box12112_23_gram661_run32_eq : (box12112_23_gram661_run0.bind (run row12112Orientation.signs 32 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362)) = box12112_23_gram661_run32 := by decide +kernel

private theorem box12112_23_gram661_run : box12112_23_gram655_right.bind (run row12112Orientation.signs 64 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362b532728576b37563b26376b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132) = box12112_23_gram661_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362b532728576b37563b26376b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132 box12112_23_gram661_run0_eq (box12112_23_gram661_run32_eq)

private def box12112_23_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram661_run32 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram661_left : Option (Grid 12) := box12112_23_gram661_leftRows.map Grid.ofRows
private theorem box12112_23_gram661_left_eq : splitChild? row12112Orientation.signs box12112_23_gram661_run32 0 0 2 8 (-151290085734444) false = box12112_23_gram661_left := by decide +kernel

private def box12112_23_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram661_run32 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram661_right : Option (Grid 12) := box12112_23_gram661_rightRows.map Grid.ofRows
private theorem box12112_23_gram661_right_eq : splitChild? row12112Orientation.signs box12112_23_gram661_run32 0 0 2 8 (-151290085734444) true = box12112_23_gram661_right := by decide +kernel

private def box12112_23_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram661_left.bind (run row12112Orientation.signs 23 0x31b6b1a5b5636153b3726532532151ba7285b5637563b26376b2b372b132a132a3b8a2b8a285728572b3b362a352))).map Grid.toRows)
private def box12112_23_gram662_run0 : Option (Grid 12) := box12112_23_gram662_run0Rows.map Grid.ofRows
private theorem box12112_23_gram662_run0_eq : (box12112_23_gram661_left.bind (run row12112Orientation.signs 23 0x31b6b1a5b5636153b3726532532151ba7285b5637563b26376b2b372b132a132a3b8a2b8a285728572b3b362a352)) = box12112_23_gram662_run0 := by decide +kernel

private theorem box12112_23_gram662_run : box12112_23_gram661_left.bind (run row12112Orientation.signs 23 0x31b6b1a5b5636153b3726532532151ba7285b5637563b26376b2b372b132a132a3b8a2b8a285728572b3b362a352) = box12112_23_gram662_run0 :=
  box12112_23_gram662_run0_eq

def box12112_23_gram662 : Tree 12 := .close 23 0x31b6b1a5b5636153b3726532532151ba7285b5637563b26376b2b372b132a132a3b8a2b8a285728572b3b362a352
private theorem box12112_23_gram662_checked : box12112_23_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram661_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram662_run (by decide +kernel)

private def box12112_23_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram661_right.bind (run row12112Orientation.signs 2 0x83b7b832))).map Grid.toRows)
private def box12112_23_gram663_run0 : Option (Grid 12) := box12112_23_gram663_run0Rows.map Grid.ofRows
private theorem box12112_23_gram663_run0_eq : (box12112_23_gram661_right.bind (run row12112Orientation.signs 2 0x83b7b832)) = box12112_23_gram663_run0 := by decide +kernel

private theorem box12112_23_gram663_run : box12112_23_gram661_right.bind (run row12112Orientation.signs 2 0x83b7b832) = box12112_23_gram663_run0 :=
  box12112_23_gram663_run0_eq

def box12112_23_gram663 : Tree 12 := .close 2 0x83b7b832
private theorem box12112_23_gram663_checked : box12112_23_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram661_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram663_run (by decide +kernel)

def box12112_23_gram661 : Tree 12 := .split 64 0xa2b8a865a6b8a865a6b8b8738673b263b372b3627632a8b57285b873b5637563b26376b2b372a632b532a2b8a8b5a3b5728572b3b873b5637563b263b372b362b532728576b37563b26376b2b372b362a352a152a2b8a3b6a8b5728572b3b873b5637563b2637263a6b2b372b362728576837563b2635163b372b36265326132 2 8 (-151290085734444) box12112_23_gram662 box12112_23_gram663
private theorem box12112_23_gram661_checked : box12112_23_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram655_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram661_run box12112_23_gram661_left_eq box12112_23_gram661_right_eq box12112_23_gram662_checked box12112_23_gram663_checked

def box12112_23_gram655 : Tree 12 := .split 13 0x7285b263b37275327285b263b37275327285b263728351322130 3 6 (54350821577073) box12112_23_gram656 box12112_23_gram661
private theorem box12112_23_gram655_checked : box12112_23_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram654_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram655_run box12112_23_gram655_left_eq box12112_23_gram655_right_eq box12112_23_gram656_checked box12112_23_gram661_checked

private def box12112_23_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram654_right.bind (run row12112Orientation.signs 12 0x7285b263b372917275327285753272857283b26351322130))).map Grid.toRows)
private def box12112_23_gram664_run0 : Option (Grid 12) := box12112_23_gram664_run0Rows.map Grid.ofRows
private theorem box12112_23_gram664_run0_eq : (box12112_23_gram654_right.bind (run row12112Orientation.signs 12 0x7285b263b372917275327285753272857283b26351322130)) = box12112_23_gram664_run0 := by decide +kernel

private theorem box12112_23_gram664_run : box12112_23_gram654_right.bind (run row12112Orientation.signs 12 0x7285b263b372917275327285753272857283b26351322130) = box12112_23_gram664_run0 :=
  box12112_23_gram664_run0_eq

private def box12112_23_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram664_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram664_left : Option (Grid 12) := box12112_23_gram664_leftRows.map Grid.ofRows
private theorem box12112_23_gram664_left_eq : splitChild? row12112Orientation.signs box12112_23_gram664_run0 0 0 3 6 (54350821577073) false = box12112_23_gram664_left := by decide +kernel

private def box12112_23_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram664_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram664_right : Option (Grid 12) := box12112_23_gram664_rightRows.map Grid.ofRows
private theorem box12112_23_gram664_right_eq : splitChild? row12112Orientation.signs box12112_23_gram664_run0 0 0 3 6 (54350821577073) true = box12112_23_gram664_right := by decide +kernel

private def box12112_23_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram664_left.bind (run row12112Orientation.signs 19 0xb263b372b132b032b263b372b263b372b263b372a05250328673b263b0635063b37276326032))).map Grid.toRows)
private def box12112_23_gram665_run0 : Option (Grid 12) := box12112_23_gram665_run0Rows.map Grid.ofRows
private theorem box12112_23_gram665_run0_eq : (box12112_23_gram664_left.bind (run row12112Orientation.signs 19 0xb263b372b132b032b263b372b263b372b263b372a05250328673b263b0635063b37276326032)) = box12112_23_gram665_run0 := by decide +kernel

private theorem box12112_23_gram665_run : box12112_23_gram664_left.bind (run row12112Orientation.signs 19 0xb263b372b132b032b263b372b263b372b263b372a05250328673b263b0635063b37276326032) = box12112_23_gram665_run0 :=
  box12112_23_gram665_run0_eq

private def box12112_23_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram665_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram665_left : Option (Grid 12) := box12112_23_gram665_leftRows.map Grid.ofRows
private theorem box12112_23_gram665_left_eq : splitChild? row12112Orientation.signs box12112_23_gram665_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram665_left := by decide +kernel

private def box12112_23_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram665_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram665_right : Option (Grid 12) := box12112_23_gram665_rightRows.map Grid.ofRows
private theorem box12112_23_gram665_right_eq : splitChild? row12112Orientation.signs box12112_23_gram665_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram665_right := by decide +kernel

private def box12112_23_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram665_left.bind (run row12112Orientation.signs 32 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382508280628152b8328132))).map Grid.toRows)
private def box12112_23_gram666_run0 : Option (Grid 12) := box12112_23_gram666_run0Rows.map Grid.ofRows
private theorem box12112_23_gram666_run0_eq : (box12112_23_gram665_left.bind (run row12112Orientation.signs 32 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382508280628152b8328132)) = box12112_23_gram666_run0 := by decide +kernel

private def box12112_23_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram666_run0.bind (run row12112Orientation.signs 18 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132))).map Grid.toRows)
private def box12112_23_gram666_run32 : Option (Grid 12) := box12112_23_gram666_run32Rows.map Grid.ofRows
private theorem box12112_23_gram666_run32_eq : (box12112_23_gram666_run0.bind (run row12112Orientation.signs 18 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132)) = box12112_23_gram666_run32 := by decide +kernel

private theorem box12112_23_gram666_run : box12112_23_gram665_left.bind (run row12112Orientation.signs 50 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382508280628152b8328132) = box12112_23_gram666_run32 :=
  run_from_eq row12112Orientation.signs 32 18 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382508280628152b8328132 box12112_23_gram666_run0_eq (box12112_23_gram666_run32_eq)

def box12112_23_gram666 : Tree 12 := .close 50 0xa1949183a1b28152b132a2b1a251a94151bab1a5a1949183b563b263b3729362a152b132a2b19271b321a150a0b8a8b5b1a57285a1949183b563b263b37293627532653271329271a1505120a0b8a8b5728572837183b5635382508280628152b8328132
private theorem box12112_23_gram666_checked : box12112_23_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram665_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram666_run (by decide +kernel)

private def box12112_23_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram665_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263b37275327285))).map Grid.toRows)
private def box12112_23_gram667_run0 : Option (Grid 12) := box12112_23_gram667_run0Rows.map Grid.ofRows
private theorem box12112_23_gram667_run0_eq : (box12112_23_gram665_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263b37275327285)) = box12112_23_gram667_run0 := by decide +kernel

private theorem box12112_23_gram667_run : box12112_23_gram665_right.bind (run row12112Orientation.signs 8 0xb372b263b3727285b263b37275327285) = box12112_23_gram667_run0 :=
  box12112_23_gram667_run0_eq

private def box12112_23_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram667_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram667_left : Option (Grid 12) := box12112_23_gram667_leftRows.map Grid.ofRows
private theorem box12112_23_gram667_left_eq : splitChild? row12112Orientation.signs box12112_23_gram667_run0 0 0 2 3 (45447229548904) false = box12112_23_gram667_left := by decide +kernel

private def box12112_23_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram667_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram667_right : Option (Grid 12) := box12112_23_gram667_rightRows.map Grid.ofRows
private theorem box12112_23_gram667_right_eq : splitChild? row12112Orientation.signs box12112_23_gram667_run0 0 0 2 3 (45447229548904) true = box12112_23_gram667_right := by decide +kernel

private def box12112_23_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram667_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b032503292712130))).map Grid.toRows)
private def box12112_23_gram668_run0 : Option (Grid 12) := box12112_23_gram668_run0Rows.map Grid.ofRows
private theorem box12112_23_gram668_run0_eq : (box12112_23_gram667_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b032503292712130)) = box12112_23_gram668_run0 := by decide +kernel

private theorem box12112_23_gram668_run : box12112_23_gram667_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b032503292712130) = box12112_23_gram668_run0 :=
  box12112_23_gram668_run0_eq

def box12112_23_gram668 : Tree 12 := .close 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b563b263b37291628052b8326532b13261325132b032503292712130
private theorem box12112_23_gram668_checked : box12112_23_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram668_run (by decide +kernel)

private def box12112_23_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram667_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_23_gram669_run0 : Option (Grid 12) := box12112_23_gram669_run0Rows.map Grid.ofRows
private theorem box12112_23_gram669_run0_eq : (box12112_23_gram667_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_23_gram669_run0 := by decide +kernel

private theorem box12112_23_gram669_run : box12112_23_gram667_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_23_gram669_run0 :=
  box12112_23_gram669_run0_eq

def box12112_23_gram669 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_23_gram669_checked : box12112_23_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram669_run (by decide +kernel)

def box12112_23_gram667 : Tree 12 := .split 8 0xb372b263b3727285b263b37275327285 2 3 (45447229548904) box12112_23_gram668 box12112_23_gram669
private theorem box12112_23_gram667_checked : box12112_23_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram667_run box12112_23_gram667_left_eq box12112_23_gram667_right_eq box12112_23_gram668_checked box12112_23_gram669_checked

def box12112_23_gram665 : Tree 12 := .split 19 0xb263b372b132b032b263b372b263b372b263b372a05250328673b263b0635063b37276326032 2 8 (-151290085734444) box12112_23_gram666 box12112_23_gram667
private theorem box12112_23_gram665_checked : box12112_23_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram664_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram665_run box12112_23_gram665_left_eq box12112_23_gram665_right_eq box12112_23_gram666_checked box12112_23_gram667_checked

private def box12112_23_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram664_right.bind (run row12112Orientation.signs 16 0xb263b37272857563b263b372a05250327683b263b0635063b372b06265326032))).map Grid.toRows)
private def box12112_23_gram670_run0 : Option (Grid 12) := box12112_23_gram670_run0Rows.map Grid.ofRows
private theorem box12112_23_gram670_run0_eq : (box12112_23_gram664_right.bind (run row12112Orientation.signs 16 0xb263b37272857563b263b372a05250327683b263b0635063b372b06265326032)) = box12112_23_gram670_run0 := by decide +kernel

private theorem box12112_23_gram670_run : box12112_23_gram664_right.bind (run row12112Orientation.signs 16 0xb263b37272857563b263b372a05250327683b263b0635063b372b06265326032) = box12112_23_gram670_run0 :=
  box12112_23_gram670_run0_eq

private def box12112_23_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram670_run0 0 0 2 8 (-151290085734444) false).map Grid.toRows)
private def box12112_23_gram670_left : Option (Grid 12) := box12112_23_gram670_leftRows.map Grid.ofRows
private theorem box12112_23_gram670_left_eq : splitChild? row12112Orientation.signs box12112_23_gram670_run0 0 0 2 8 (-151290085734444) false = box12112_23_gram670_left := by decide +kernel

private def box12112_23_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram670_run0 0 0 2 8 (-151290085734444) true).map Grid.toRows)
private def box12112_23_gram670_right : Option (Grid 12) := box12112_23_gram670_rightRows.map Grid.ofRows
private theorem box12112_23_gram670_right_eq : splitChild? row12112Orientation.signs box12112_23_gram670_run0 0 0 2 8 (-151290085734444) true = box12112_23_gram670_right := by decide +kernel

private def box12112_23_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram670_left.bind (run row12112Orientation.signs 32 0xb1a5a19491839362815251baa152b132a2b19271a150a0b8a8b5b1a5a194b563b263b3729172b1327132b032a15072857563b26376b2b3725120a0b8a8b57283b563538250828052b832))).map Grid.toRows)
private def box12112_23_gram671_run0 : Option (Grid 12) := box12112_23_gram671_run0Rows.map Grid.ofRows
private theorem box12112_23_gram671_run0_eq : (box12112_23_gram670_left.bind (run row12112Orientation.signs 32 0xb1a5a19491839362815251baa152b132a2b19271a150a0b8a8b5b1a5a194b563b263b3729172b1327132b032a15072857563b26376b2b3725120a0b8a8b57283b563538250828052b832)) = box12112_23_gram671_run0 := by decide +kernel

private def box12112_23_gram671_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram671_run0.bind (run row12112Orientation.signs 5 0xb1a5a194918393628152))).map Grid.toRows)
private def box12112_23_gram671_run32 : Option (Grid 12) := box12112_23_gram671_run32Rows.map Grid.ofRows
private theorem box12112_23_gram671_run32_eq : (box12112_23_gram671_run0.bind (run row12112Orientation.signs 5 0xb1a5a194918393628152)) = box12112_23_gram671_run32 := by decide +kernel

private theorem box12112_23_gram671_run : box12112_23_gram670_left.bind (run row12112Orientation.signs 37 0xb1a5a19491839362815251baa152b132a2b19271a150a0b8a8b5b1a5a194b563b263b3729172b1327132b032a15072857563b26376b2b3725120a0b8a8b57283b563538250828052b832) = box12112_23_gram671_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb1a5a19491839362815251baa152b132a2b19271a150a0b8a8b5b1a5a194b563b263b3729172b1327132b032a15072857563b26376b2b3725120a0b8a8b57283b563538250828052b832 box12112_23_gram671_run0_eq (box12112_23_gram671_run32_eq)

def box12112_23_gram671 : Tree 12 := .close 37 0xb1a5a19491839362815251baa152b132a2b19271a150a0b8a8b5b1a5a194b563b263b3729172b1327132b032a15072857563b26376b2b3725120a0b8a8b57283b563538250828052b832
private theorem box12112_23_gram671_checked : box12112_23_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram670_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram671_run (by decide +kernel)

private def box12112_23_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram670_right.bind (run row12112Orientation.signs 30 0xa150a0b8b863b372b263b372a8b5b863b563b263b372a052b032a285b263b3728062a8b58673b863b563b263b37276327285b263b372753272855082))).map Grid.toRows)
private def box12112_23_gram672_run0 : Option (Grid 12) := box12112_23_gram672_run0Rows.map Grid.ofRows
private theorem box12112_23_gram672_run0_eq : (box12112_23_gram670_right.bind (run row12112Orientation.signs 30 0xa150a0b8b863b372b263b372a8b5b863b563b263b372a052b032a285b263b3728062a8b58673b863b563b263b37276327285b263b372753272855082)) = box12112_23_gram672_run0 := by decide +kernel

private theorem box12112_23_gram672_run : box12112_23_gram670_right.bind (run row12112Orientation.signs 30 0xa150a0b8b863b372b263b372a8b5b863b563b263b372a052b032a285b263b3728062a8b58673b863b563b263b37276327285b263b372753272855082) = box12112_23_gram672_run0 :=
  box12112_23_gram672_run0_eq

private def box12112_23_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram672_run0 0 0 2 3 (45447229548904) false).map Grid.toRows)
private def box12112_23_gram672_left : Option (Grid 12) := box12112_23_gram672_leftRows.map Grid.ofRows
private theorem box12112_23_gram672_left_eq : splitChild? row12112Orientation.signs box12112_23_gram672_run0 0 0 2 3 (45447229548904) false = box12112_23_gram672_left := by decide +kernel

private def box12112_23_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram672_run0 0 0 2 3 (45447229548904) true).map Grid.toRows)
private def box12112_23_gram672_right : Option (Grid 12) := box12112_23_gram672_rightRows.map Grid.ofRows
private theorem box12112_23_gram672_right_eq : splitChild? row12112Orientation.signs box12112_23_gram672_run0 0 0 2 3 (45447229548904) true = box12112_23_gram672_right := by decide +kernel

private def box12112_23_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram672_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b372b36291626532b1326132513292712130))).map Grid.toRows)
private def box12112_23_gram673_run0 : Option (Grid 12) := box12112_23_gram673_run0Rows.map Grid.ofRows
private theorem box12112_23_gram673_run0_eq : (box12112_23_gram672_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b372b36291626532b1326132513292712130)) = box12112_23_gram673_run0 := by decide +kernel

private theorem box12112_23_gram673_run : box12112_23_gram672_left.bind (run row12112Orientation.signs 13 0x51bab1a5a194b563b372b36291626532b1326132513292712130) = box12112_23_gram673_run0 :=
  box12112_23_gram673_run0_eq

def box12112_23_gram673 : Tree 12 := .close 13 0x51bab1a5a194b563b372b36291626532b1326132513292712130
private theorem box12112_23_gram673_checked : box12112_23_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram672_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram673_run (by decide +kernel)

private def box12112_23_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram672_right.bind (run row12112Orientation.signs 8 0xb1a5a1949162b1326132513292712130))).map Grid.toRows)
private def box12112_23_gram674_run0 : Option (Grid 12) := box12112_23_gram674_run0Rows.map Grid.ofRows
private theorem box12112_23_gram674_run0_eq : (box12112_23_gram672_right.bind (run row12112Orientation.signs 8 0xb1a5a1949162b1326132513292712130)) = box12112_23_gram674_run0 := by decide +kernel

private theorem box12112_23_gram674_run : box12112_23_gram672_right.bind (run row12112Orientation.signs 8 0xb1a5a1949162b1326132513292712130) = box12112_23_gram674_run0 :=
  box12112_23_gram674_run0_eq

def box12112_23_gram674 : Tree 12 := .close 8 0xb1a5a1949162b1326132513292712130
private theorem box12112_23_gram674_checked : box12112_23_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram672_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram674_run (by decide +kernel)

def box12112_23_gram672 : Tree 12 := .split 30 0xa150a0b8b863b372b263b372a8b5b863b563b263b372a052b032a285b263b3728062a8b58673b863b563b263b37276327285b263b372753272855082 2 3 (45447229548904) box12112_23_gram673 box12112_23_gram674
private theorem box12112_23_gram672_checked : box12112_23_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram670_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram672_run box12112_23_gram672_left_eq box12112_23_gram672_right_eq box12112_23_gram673_checked box12112_23_gram674_checked

def box12112_23_gram670 : Tree 12 := .split 16 0xb263b37272857563b263b372a05250327683b263b0635063b372b06265326032 2 8 (-151290085734444) box12112_23_gram671 box12112_23_gram672
private theorem box12112_23_gram670_checked : box12112_23_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram670_run box12112_23_gram670_left_eq box12112_23_gram670_right_eq box12112_23_gram671_checked box12112_23_gram672_checked

def box12112_23_gram664 : Tree 12 := .split 12 0x7285b263b372917275327285753272857283b26351322130 3 6 (54350821577073) box12112_23_gram665 box12112_23_gram670
private theorem box12112_23_gram664_checked : box12112_23_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram654_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram664_run box12112_23_gram664_left_eq box12112_23_gram664_right_eq box12112_23_gram665_checked box12112_23_gram670_checked

def box12112_23_gram654 : Tree 12 := .split 2 0xb173a285 2 3 (38978760866757) box12112_23_gram655 box12112_23_gram664
private theorem box12112_23_gram654_checked : box12112_23_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram653_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram654_run box12112_23_gram654_left_eq box12112_23_gram654_right_eq box12112_23_gram655_checked box12112_23_gram664_checked

private def box12112_23_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram653_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285))).map Grid.toRows)
private def box12112_23_gram675_run0 : Option (Grid 12) := box12112_23_gram675_run0Rows.map Grid.ofRows
private theorem box12112_23_gram675_run0_eq : (box12112_23_gram653_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285)) = box12112_23_gram675_run0 := by decide +kernel

private theorem box12112_23_gram675_run : box12112_23_gram653_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285) = box12112_23_gram675_run0 :=
  box12112_23_gram675_run0_eq

private def box12112_23_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram675_run0 0 0 2 3 (38978760866757) false).map Grid.toRows)
private def box12112_23_gram675_left : Option (Grid 12) := box12112_23_gram675_leftRows.map Grid.ofRows
private theorem box12112_23_gram675_left_eq : splitChild? row12112Orientation.signs box12112_23_gram675_run0 0 0 2 3 (38978760866757) false = box12112_23_gram675_left := by decide +kernel

private def box12112_23_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram675_run0 0 0 2 3 (38978760866757) true).map Grid.toRows)
private def box12112_23_gram675_right : Option (Grid 12) := box12112_23_gram675_rightRows.map Grid.ofRows
private theorem box12112_23_gram675_right_eq : splitChild? row12112Orientation.signs box12112_23_gram675_run0 0 0 2 3 (38978760866757) true = box12112_23_gram675_right := by decide +kernel

private def box12112_23_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram675_left.bind (run row12112Orientation.signs 30 0x532151ba5386a186a8b5b873b863b56381635163a6b2b37286326532b1326132a2b8a8b5a2657283b873b563b26372636382b3728652b83265322130))).map Grid.toRows)
private def box12112_23_gram676_run0 : Option (Grid 12) := box12112_23_gram676_run0Rows.map Grid.ofRows
private theorem box12112_23_gram676_run0_eq : (box12112_23_gram675_left.bind (run row12112Orientation.signs 30 0x532151ba5386a186a8b5b873b863b56381635163a6b2b37286326532b1326132a2b8a8b5a2657283b873b563b26372636382b3728652b83265322130)) = box12112_23_gram676_run0 := by decide +kernel

private theorem box12112_23_gram676_run : box12112_23_gram675_left.bind (run row12112Orientation.signs 30 0x532151ba5386a186a8b5b873b863b56381635163a6b2b37286326532b1326132a2b8a8b5a2657283b873b563b26372636382b3728652b83265322130) = box12112_23_gram676_run0 :=
  box12112_23_gram676_run0_eq

def box12112_23_gram676 : Tree 12 := .close 30 0x532151ba5386a186a8b5b873b863b56381635163a6b2b37286326532b1326132a2b8a8b5a2657283b873b563b26372636382b3728652b83265322130
private theorem box12112_23_gram676_checked : box12112_23_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram675_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram676_run (by decide +kernel)

private def box12112_23_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram675_right.bind (run row12112Orientation.signs 12 0xb832b873b263b3728673b263b37276327283b26351322130))).map Grid.toRows)
private def box12112_23_gram677_run0 : Option (Grid 12) := box12112_23_gram677_run0Rows.map Grid.ofRows
private theorem box12112_23_gram677_run0_eq : (box12112_23_gram675_right.bind (run row12112Orientation.signs 12 0xb832b873b263b3728673b263b37276327283b26351322130)) = box12112_23_gram677_run0 := by decide +kernel

private theorem box12112_23_gram677_run : box12112_23_gram675_right.bind (run row12112Orientation.signs 12 0xb832b873b263b3728673b263b37276327283b26351322130) = box12112_23_gram677_run0 :=
  box12112_23_gram677_run0_eq

private def box12112_23_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram677_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram677_left : Option (Grid 12) := box12112_23_gram677_leftRows.map Grid.ofRows
private theorem box12112_23_gram677_left_eq : splitChild? row12112Orientation.signs box12112_23_gram677_run0 0 0 3 6 (54350821577073) false = box12112_23_gram677_left := by decide +kernel

private def box12112_23_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram677_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram677_right : Option (Grid 12) := box12112_23_gram677_rightRows.map Grid.ofRows
private theorem box12112_23_gram677_right_eq : splitChild? row12112Orientation.signs box12112_23_gram677_run0 0 0 3 6 (54350821577073) true = box12112_23_gram677_right := by decide +kernel

private def box12112_23_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram677_left.bind (run row12112Orientation.signs 20 0x825151bab1a5b563b372a1526532b13281325132a2b85386a8b5a265b563b2638163863265326132))).map Grid.toRows)
private def box12112_23_gram678_run0 : Option (Grid 12) := box12112_23_gram678_run0Rows.map Grid.ofRows
private theorem box12112_23_gram678_run0_eq : (box12112_23_gram677_left.bind (run row12112Orientation.signs 20 0x825151bab1a5b563b372a1526532b13281325132a2b85386a8b5a265b563b2638163863265326132)) = box12112_23_gram678_run0 := by decide +kernel

private theorem box12112_23_gram678_run : box12112_23_gram677_left.bind (run row12112Orientation.signs 20 0x825151bab1a5b563b372a1526532b13281325132a2b85386a8b5a265b563b2638163863265326132) = box12112_23_gram678_run0 :=
  box12112_23_gram678_run0_eq

def box12112_23_gram678 : Tree 12 := .close 20 0x825151bab1a5b563b372a1526532b13281325132a2b85386a8b5a265b563b2638163863265326132
private theorem box12112_23_gram678_checked : box12112_23_gram678.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram677_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram678_run (by decide +kernel)

private def box12112_23_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram677_right.bind (run row12112Orientation.signs 14 0xb1a5513251ba5386a1528632b132a2b8a8b58673b863b563b2636532))).map Grid.toRows)
private def box12112_23_gram679_run0 : Option (Grid 12) := box12112_23_gram679_run0Rows.map Grid.ofRows
private theorem box12112_23_gram679_run0_eq : (box12112_23_gram677_right.bind (run row12112Orientation.signs 14 0xb1a5513251ba5386a1528632b132a2b8a8b58673b863b563b2636532)) = box12112_23_gram679_run0 := by decide +kernel

private theorem box12112_23_gram679_run : box12112_23_gram677_right.bind (run row12112Orientation.signs 14 0xb1a5513251ba5386a1528632b132a2b8a8b58673b863b563b2636532) = box12112_23_gram679_run0 :=
  box12112_23_gram679_run0_eq

def box12112_23_gram679 : Tree 12 := .close 14 0xb1a5513251ba5386a1528632b132a2b8a8b58673b863b563b2636532
private theorem box12112_23_gram679_checked : box12112_23_gram679.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram677_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram679_run (by decide +kernel)

def box12112_23_gram677 : Tree 12 := .split 12 0xb832b873b263b3728673b263b37276327283b26351322130 3 6 (54350821577073) box12112_23_gram678 box12112_23_gram679
private theorem box12112_23_gram677_checked : box12112_23_gram677.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram675_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram677_run box12112_23_gram677_left_eq box12112_23_gram677_right_eq box12112_23_gram678_checked box12112_23_gram679_checked

def box12112_23_gram675 : Tree 12 := .split 8 0xb263b372b263b3727283b173b2637285 2 3 (38978760866757) box12112_23_gram676 box12112_23_gram677
private theorem box12112_23_gram675_checked : box12112_23_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram653_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram675_run box12112_23_gram675_left_eq box12112_23_gram675_right_eq box12112_23_gram676_checked box12112_23_gram677_checked

def box12112_23_gram653 : Tree 12 := .split 7 0x7563726376835163516265326132 2 8 (-139903880076991) box12112_23_gram654 box12112_23_gram675
theorem box12112_23_gram653_checked : box12112_23_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram625_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram653_run box12112_23_gram653_left_eq box12112_23_gram653_right_eq box12112_23_gram654_checked box12112_23_gram675_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
