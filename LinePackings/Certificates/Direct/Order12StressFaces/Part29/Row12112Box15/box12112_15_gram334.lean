module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box15.Bounds

/-! # Gram checks for row 12112 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_15_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram333_left.bind (run row12112Orientation.signs 5 0x51207263506365326032))).map Grid.toRows)
private def box12112_15_gram334_run0 : Option (Grid 12) := box12112_15_gram334_run0Rows.map Grid.ofRows
private theorem box12112_15_gram334_run0_eq : (box12112_15_gram333_left.bind (run row12112Orientation.signs 5 0x51207263506365326032)) = box12112_15_gram334_run0 := by decide +kernel

private theorem box12112_15_gram334_run : box12112_15_gram333_left.bind (run row12112Orientation.signs 5 0x51207263506365326032) = box12112_15_gram334_run0 :=
  box12112_15_gram334_run0_eq

private def box12112_15_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram334_run0 0 0 2 8 (-91084123580941) false).map Grid.toRows)
private def box12112_15_gram334_left : Option (Grid 12) := box12112_15_gram334_leftRows.map Grid.ofRows
private theorem box12112_15_gram334_left_eq : splitChild? row12112Orientation.signs box12112_15_gram334_run0 0 0 2 8 (-91084123580941) false = box12112_15_gram334_left := by decide +kernel

private def box12112_15_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram334_run0 0 0 2 8 (-91084123580941) true).map Grid.toRows)
private def box12112_15_gram334_right : Option (Grid 12) := box12112_15_gram334_rightRows.map Grid.ofRows
private theorem box12112_15_gram334_right_eq : splitChild? row12112Orientation.signs box12112_15_gram334_run0 0 0 2 8 (-91084123580941) true = box12112_15_gram334_right := by decide +kernel

private theorem box12112_15_gram335_run : box12112_15_gram334_left.bind (run row12112Orientation.signs 0 0x0) = box12112_15_gram334_left :=
  run_from_zero row12112Orientation.signs 0 box12112_15_gram334_left

private def box12112_15_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram334_left 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram335_left : Option (Grid 12) := box12112_15_gram335_leftRows.map Grid.ofRows
private theorem box12112_15_gram335_left_eq : splitChild? row12112Orientation.signs box12112_15_gram334_left 0 0 2 3 (70449331964593) false = box12112_15_gram335_left := by decide +kernel

private def box12112_15_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram334_left 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram335_right : Option (Grid 12) := box12112_15_gram335_rightRows.map Grid.ofRows
private theorem box12112_15_gram335_right_eq : splitChild? row12112Orientation.signs box12112_15_gram334_left 0 0 2 3 (70449331964593) true = box12112_15_gram335_right := by decide +kernel

private def box12112_15_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram335_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130))).map Grid.toRows)
private def box12112_15_gram336_run0 : Option (Grid 12) := box12112_15_gram336_run0Rows.map Grid.ofRows
private theorem box12112_15_gram336_run0_eq : (box12112_15_gram335_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130)) = box12112_15_gram336_run0 := by decide +kernel

private theorem box12112_15_gram336_run : box12112_15_gram335_left.bind (run row12112Orientation.signs 11 0xb276b165768386327283865281526532613251322130) = box12112_15_gram336_run0 :=
  box12112_15_gram336_run0_eq

private def box12112_15_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram336_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram336_left : Option (Grid 12) := box12112_15_gram336_leftRows.map Grid.ofRows
private theorem box12112_15_gram336_left_eq : splitChild? row12112Orientation.signs box12112_15_gram336_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram336_left := by decide +kernel

private def box12112_15_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram336_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram336_right : Option (Grid 12) := box12112_15_gram336_rightRows.map Grid.ofRows
private theorem box12112_15_gram336_right_eq : splitChild? row12112Orientation.signs box12112_15_gram336_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram336_right := by decide +kernel

private def box12112_15_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram336_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b263b3726532))).map Grid.toRows)
private def box12112_15_gram337_run0 : Option (Grid 12) := box12112_15_gram337_run0Rows.map Grid.ofRows
private theorem box12112_15_gram337_run0_eq : (box12112_15_gram336_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b263b3726532)) = box12112_15_gram337_run0 := by decide +kernel

private theorem box12112_15_gram337_run : box12112_15_gram336_left.bind (run row12112Orientation.signs 11 0xb263b372b263b372b263b372b263b372b263b3726532) = box12112_15_gram337_run0 :=
  box12112_15_gram337_run0_eq

private def box12112_15_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram337_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram337_left : Option (Grid 12) := box12112_15_gram337_leftRows.map Grid.ofRows
private theorem box12112_15_gram337_left_eq : splitChild? row12112Orientation.signs box12112_15_gram337_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram337_left := by decide +kernel

private def box12112_15_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram337_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram337_right : Option (Grid 12) := box12112_15_gram337_rightRows.map Grid.ofRows
private theorem box12112_15_gram337_right_eq : splitChild? row12112Orientation.signs box12112_15_gram337_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram337_right := by decide +kernel

private def box12112_15_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram337_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b37292867283718365825382518286328132))).map Grid.toRows)
private def box12112_15_gram338_run0 : Option (Grid 12) := box12112_15_gram338_run0Rows.map Grid.ofRows
private theorem box12112_15_gram338_run0_eq : (box12112_15_gram337_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b37292867283718365825382518286328132)) = box12112_15_gram338_run0 := by decide +kernel

private theorem box12112_15_gram338_run : box12112_15_gram337_left.bind (run row12112Orientation.signs 14 0x21b7b1a5a194b5639182b37292867283718365825382518286328132) = box12112_15_gram338_run0 :=
  box12112_15_gram338_run0_eq

def box12112_15_gram338 : Tree 12 := .close 14 0x21b7b1a5a194b5639182b37292867283718365825382518286328132
private theorem box12112_15_gram338_checked : box12112_15_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram338_run (by decide +kernel)

private def box12112_15_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram337_right.bind (run row12112Orientation.signs 21 0xb273b263b321b387b1a5b873b563b263b387a1947283b873b8636582538291825182b3728632b1328132))).map Grid.toRows)
private def box12112_15_gram339_run0 : Option (Grid 12) := box12112_15_gram339_run0Rows.map Grid.ofRows
private theorem box12112_15_gram339_run0_eq : (box12112_15_gram337_right.bind (run row12112Orientation.signs 21 0xb273b263b321b387b1a5b873b563b263b387a1947283b873b8636582538291825182b3728632b1328132)) = box12112_15_gram339_run0 := by decide +kernel

private theorem box12112_15_gram339_run : box12112_15_gram337_right.bind (run row12112Orientation.signs 21 0xb273b263b321b387b1a5b873b563b263b387a1947283b873b8636582538291825182b3728632b1328132) = box12112_15_gram339_run0 :=
  box12112_15_gram339_run0_eq

def box12112_15_gram339 : Tree 12 := .close 21 0xb273b263b321b387b1a5b873b563b263b387a1947283b873b8636582538291825182b3728632b1328132
private theorem box12112_15_gram339_checked : box12112_15_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram337_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram339_run (by decide +kernel)

def box12112_15_gram337 : Tree 12 := .split 11 0xb263b372b263b372b263b372b263b372b263b3726532 2 8 (-102650048262245) box12112_15_gram338 box12112_15_gram339
private theorem box12112_15_gram337_checked : box12112_15_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram336_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram337_run box12112_15_gram337_left_eq box12112_15_gram337_right_eq box12112_15_gram338_checked box12112_15_gram339_checked

private def box12112_15_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram336_right.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b37276b3b2637263b3726532538676b38673b2637263b3726532538676b38673b263b3726532b2637263b37276b3b263b372b263b372b263b372b263b3728632))).map Grid.toRows)
private def box12112_15_gram340_run0 : Option (Grid 12) := box12112_15_gram340_run0Rows.map Grid.ofRows
private theorem box12112_15_gram340_run0_eq : (box12112_15_gram336_right.bind (run row12112Orientation.signs 32 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b37276b3b2637263b3726532538676b38673b2637263b3726532538676b38673b263b3726532b2637263b37276b3b263b372b263b372b263b372b263b3728632)) = box12112_15_gram340_run0 := by decide +kernel

private def box12112_15_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram340_run0.bind (run row12112Orientation.signs 31 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263))).map Grid.toRows)
private def box12112_15_gram340_run32 : Option (Grid 12) := box12112_15_gram340_run32Rows.map Grid.ofRows
private theorem box12112_15_gram340_run32_eq : (box12112_15_gram340_run0.bind (run row12112Orientation.signs 31 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263)) = box12112_15_gram340_run32 := by decide +kernel

private theorem box12112_15_gram340_run : box12112_15_gram336_right.bind (run row12112Orientation.signs 63 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b37276b3b2637263b3726532538676b38673b2637263b3726532538676b38673b263b3726532b2637263b37276b3b263b372b263b372b263b372b263b3728632) = box12112_15_gram340_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b37276b3b2637263b3726532538676b38673b2637263b3726532538676b38673b263b3726532b2637263b37276b3b263b372b263b372b263b372b263b3728632 box12112_15_gram340_run0_eq (box12112_15_gram340_run32_eq)

private def box12112_15_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram340_run32 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram340_left : Option (Grid 12) := box12112_15_gram340_leftRows.map Grid.ofRows
private theorem box12112_15_gram340_left_eq : splitChild? row12112Orientation.signs box12112_15_gram340_run32 0 0 2 8 (-102650048262245) false = box12112_15_gram340_left := by decide +kernel

private def box12112_15_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram340_run32 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram340_right : Option (Grid 12) := box12112_15_gram340_rightRows.map Grid.ofRows
private theorem box12112_15_gram340_right_eq : splitChild? row12112Orientation.signs box12112_15_gram340_run32 0 0 2 8 (-102650048262245) true = box12112_15_gram340_right := by decide +kernel

private def box12112_15_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram340_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5636582538291825182b372a152b13281325132a251))).map Grid.toRows)
private def box12112_15_gram341_run0 : Option (Grid 12) := box12112_15_gram341_run0Rows.map Grid.ofRows
private theorem box12112_15_gram341_run0_eq : (box12112_15_gram340_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5636582538291825182b372a152b13281325132a251)) = box12112_15_gram341_run0 := by decide +kernel

private theorem box12112_15_gram341_run : box12112_15_gram340_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5636582538291825182b372a152b13281325132a251) = box12112_15_gram341_run0 :=
  box12112_15_gram341_run0_eq

def box12112_15_gram341 : Tree 12 := .close 14 0x51bab1a5a194b5636582538291825182b372a152b13281325132a251
private theorem box12112_15_gram341_checked : box12112_15_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram340_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram341_run (by decide +kernel)

private def box12112_15_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram340_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658291825182863281327132))).map Grid.toRows)
private def box12112_15_gram342_run0 : Option (Grid 12) := box12112_15_gram342_run0Rows.map Grid.ofRows
private theorem box12112_15_gram342_run0_eq : (box12112_15_gram340_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658291825182863281327132)) = box12112_15_gram342_run0 := by decide +kernel

private theorem box12112_15_gram342_run : box12112_15_gram340_right.bind (run row12112Orientation.signs 11 0x21b7b1a5a1947283b563658291825182863281327132) = box12112_15_gram342_run0 :=
  box12112_15_gram342_run0_eq

def box12112_15_gram342 : Tree 12 := .close 11 0x21b7b1a5a1947283b563658291825182863281327132
private theorem box12112_15_gram342_checked : box12112_15_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram340_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram342_run (by decide +kernel)

def box12112_15_gram340 : Tree 12 := .split 63 0x5386a2858673b2637263b372653251325386a8b576b3b8738673b563b2637263b372b8326532538676b38673b2637263b3726532538676b38673b2637263b37276b3b2637263b3726532538676b38673b2637263b3726532538676b38673b263b3726532b2637263b37276b3b263b372b263b372b263b372b263b3728632 2 8 (-102650048262245) box12112_15_gram341 box12112_15_gram342
private theorem box12112_15_gram340_checked : box12112_15_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram336_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram340_run box12112_15_gram340_left_eq box12112_15_gram340_right_eq box12112_15_gram341_checked box12112_15_gram342_checked

def box12112_15_gram336 : Tree 12 := .split 11 0xb276b165768386327283865281526532613251322130 3 6 (-20338269811481) box12112_15_gram337 box12112_15_gram340
private theorem box12112_15_gram336_checked : box12112_15_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram336_run box12112_15_gram336_left_eq box12112_15_gram336_right_eq box12112_15_gram337_checked box12112_15_gram340_checked

private def box12112_15_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram335_right.bind (run row12112Orientation.signs 4 0x9271728351322130))).map Grid.toRows)
private def box12112_15_gram343_run0 : Option (Grid 12) := box12112_15_gram343_run0Rows.map Grid.ofRows
private theorem box12112_15_gram343_run0_eq : (box12112_15_gram335_right.bind (run row12112Orientation.signs 4 0x9271728351322130)) = box12112_15_gram343_run0 := by decide +kernel

private theorem box12112_15_gram343_run : box12112_15_gram335_right.bind (run row12112Orientation.signs 4 0x9271728351322130) = box12112_15_gram343_run0 :=
  box12112_15_gram343_run0_eq

private def box12112_15_gram343_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram343_run0 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram343_left : Option (Grid 12) := box12112_15_gram343_leftRows.map Grid.ofRows
private theorem box12112_15_gram343_left_eq : splitChild? row12112Orientation.signs box12112_15_gram343_run0 0 0 3 6 (-20338269811481) false = box12112_15_gram343_left := by decide +kernel

private def box12112_15_gram343_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram343_run0 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram343_right : Option (Grid 12) := box12112_15_gram343_rightRows.map Grid.ofRows
private theorem box12112_15_gram343_right_eq : splitChild? row12112Orientation.signs box12112_15_gram343_run0 0 0 3 6 (-20338269811481) true = box12112_15_gram343_right := by decide +kernel

private def box12112_15_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram343_left.bind (run row12112Orientation.signs 4 0x7263936261326032))).map Grid.toRows)
private def box12112_15_gram344_run0 : Option (Grid 12) := box12112_15_gram344_run0Rows.map Grid.ofRows
private theorem box12112_15_gram344_run0_eq : (box12112_15_gram343_left.bind (run row12112Orientation.signs 4 0x7263936261326032)) = box12112_15_gram344_run0 := by decide +kernel

private theorem box12112_15_gram344_run : box12112_15_gram343_left.bind (run row12112Orientation.signs 4 0x7263936261326032) = box12112_15_gram344_run0 :=
  box12112_15_gram344_run0_eq

private def box12112_15_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram344_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram344_left : Option (Grid 12) := box12112_15_gram344_leftRows.map Grid.ofRows
private theorem box12112_15_gram344_left_eq : splitChild? row12112Orientation.signs box12112_15_gram344_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram344_left := by decide +kernel

private def box12112_15_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram344_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram344_right : Option (Grid 12) := box12112_15_gram344_rightRows.map Grid.ofRows
private theorem box12112_15_gram344_right_eq : splitChild? row12112Orientation.signs box12112_15_gram344_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram344_right := by decide +kernel

private def box12112_15_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram344_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132))).map Grid.toRows)
private def box12112_15_gram345_run0 : Option (Grid 12) := box12112_15_gram345_run0Rows.map Grid.ofRows
private theorem box12112_15_gram345_run0_eq : (box12112_15_gram344_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132)) = box12112_15_gram345_run0 := by decide +kernel

private theorem box12112_15_gram345_run : box12112_15_gram344_left.bind (run row12112Orientation.signs 10 0x8296863282968632829692717283918386328132) = box12112_15_gram345_run0 :=
  box12112_15_gram345_run0_eq

def box12112_15_gram345 : Tree 12 := .close 10 0x8296863282968632829692717283918386328132
private theorem box12112_15_gram345_checked : box12112_15_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram344_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram345_run (by decide +kernel)

private def box12112_15_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram344_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a194619476836483b563a9826582b372b17284914391a8218690a194b26391829082b37290529271907195869286b27676838632653271327032a2519031b165a19472835382918251825082865281328032))).map Grid.toRows)
private def box12112_15_gram346_run0 : Option (Grid 12) := box12112_15_gram346_run0Rows.map Grid.ofRows
private theorem box12112_15_gram346_run0_eq : (box12112_15_gram344_right.bind (run row12112Orientation.signs 32 0x71b6b1a5a194619476836483b563a9826582b372b17284914391a8218690a194b26391829082b37290529271907195869286b27676838632653271327032a2519031b165a19472835382918251825082865281328032)) = box12112_15_gram346_run0 := by decide +kernel

private def box12112_15_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram346_run0.bind (run row12112Orientation.signs 11 0x71b6b1a5a194619476836483b563a9826582b372b172))).map Grid.toRows)
private def box12112_15_gram346_run32 : Option (Grid 12) := box12112_15_gram346_run32Rows.map Grid.ofRows
private theorem box12112_15_gram346_run32_eq : (box12112_15_gram346_run0.bind (run row12112Orientation.signs 11 0x71b6b1a5a194619476836483b563a9826582b372b172)) = box12112_15_gram346_run32 := by decide +kernel

private theorem box12112_15_gram346_run : box12112_15_gram344_right.bind (run row12112Orientation.signs 43 0x71b6b1a5a194619476836483b563a9826582b372b17284914391a8218690a194b26391829082b37290529271907195869286b27676838632653271327032a2519031b165a19472835382918251825082865281328032) = box12112_15_gram346_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x71b6b1a5a194619476836483b563a9826582b372b17284914391a8218690a194b26391829082b37290529271907195869286b27676838632653271327032a2519031b165a19472835382918251825082865281328032 box12112_15_gram346_run0_eq (box12112_15_gram346_run32_eq)

def box12112_15_gram346 : Tree 12 := .close 43 0x71b6b1a5a194619476836483b563a9826582b372b17284914391a8218690a194b26391829082b37290529271907195869286b27676838632653271327032a2519031b165a19472835382918251825082865281328032
private theorem box12112_15_gram346_checked : box12112_15_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram344_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram346_run (by decide +kernel)

def box12112_15_gram344 : Tree 12 := .split 4 0x7263936261326032 2 8 (-102650048262245) box12112_15_gram345 box12112_15_gram346
private theorem box12112_15_gram344_checked : box12112_15_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram343_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram344_run box12112_15_gram344_left_eq box12112_15_gram344_right_eq box12112_15_gram345_checked box12112_15_gram346_checked

private def box12112_15_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram343_right.bind (run row12112Orientation.signs 6 0x902172639362653261326032))).map Grid.toRows)
private def box12112_15_gram347_run0 : Option (Grid 12) := box12112_15_gram347_run0Rows.map Grid.ofRows
private theorem box12112_15_gram347_run0_eq : (box12112_15_gram343_right.bind (run row12112Orientation.signs 6 0x902172639362653261326032)) = box12112_15_gram347_run0 := by decide +kernel

private theorem box12112_15_gram347_run : box12112_15_gram343_right.bind (run row12112Orientation.signs 6 0x902172639362653261326032) = box12112_15_gram347_run0 :=
  box12112_15_gram347_run0_eq

private def box12112_15_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram347_run0 0 0 2 8 (-102650048262245) false).map Grid.toRows)
private def box12112_15_gram347_left : Option (Grid 12) := box12112_15_gram347_leftRows.map Grid.ofRows
private theorem box12112_15_gram347_left_eq : splitChild? row12112Orientation.signs box12112_15_gram347_run0 0 0 2 8 (-102650048262245) false = box12112_15_gram347_left := by decide +kernel

private def box12112_15_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram347_run0 0 0 2 8 (-102650048262245) true).map Grid.toRows)
private def box12112_15_gram347_right : Option (Grid 12) := box12112_15_gram347_rightRows.map Grid.ofRows
private theorem box12112_15_gram347_right_eq : splitChild? row12112Orientation.signs box12112_15_gram347_run0 0 0 2 8 (-102650048262245) true = box12112_15_gram347_right := by decide +kernel

private def box12112_15_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram347_left.bind (run row12112Orientation.signs 8 0x90717063768372839183815286328132))).map Grid.toRows)
private def box12112_15_gram348_run0 : Option (Grid 12) := box12112_15_gram348_run0Rows.map Grid.ofRows
private theorem box12112_15_gram348_run0_eq : (box12112_15_gram347_left.bind (run row12112Orientation.signs 8 0x90717063768372839183815286328132)) = box12112_15_gram348_run0 := by decide +kernel

private theorem box12112_15_gram348_run : box12112_15_gram347_left.bind (run row12112Orientation.signs 8 0x90717063768372839183815286328132) = box12112_15_gram348_run0 :=
  box12112_15_gram348_run0_eq

private def box12112_15_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram348_run0 0 0 2 3 (78576124709838) false).map Grid.toRows)
private def box12112_15_gram348_left : Option (Grid 12) := box12112_15_gram348_leftRows.map Grid.ofRows
private theorem box12112_15_gram348_left_eq : splitChild? row12112Orientation.signs box12112_15_gram348_run0 0 0 2 3 (78576124709838) false = box12112_15_gram348_left := by decide +kernel

private def box12112_15_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram348_run0 0 0 2 3 (78576124709838) true).map Grid.toRows)
private def box12112_15_gram348_right : Option (Grid 12) := box12112_15_gram348_rightRows.map Grid.ofRows
private theorem box12112_15_gram348_right_eq : splitChild? row12112Orientation.signs box12112_15_gram348_run0 0 0 2 3 (78576124709838) true = box12112_15_gram348_right := by decide +kernel

private def box12112_15_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram348_left.bind (run row12112Orientation.signs 10 0x6321619886909062865286328132803260322130))).map Grid.toRows)
private def box12112_15_gram349_run0 : Option (Grid 12) := box12112_15_gram349_run0Rows.map Grid.ofRows
private theorem box12112_15_gram349_run0_eq : (box12112_15_gram348_left.bind (run row12112Orientation.signs 10 0x6321619886909062865286328132803260322130)) = box12112_15_gram349_run0 := by decide +kernel

private theorem box12112_15_gram349_run : box12112_15_gram348_left.bind (run row12112Orientation.signs 10 0x6321619886909062865286328132803260322130) = box12112_15_gram349_run0 :=
  box12112_15_gram349_run0_eq

def box12112_15_gram349 : Tree 12 := .close 10 0x6321619886909062865286328132803260322130
private theorem box12112_15_gram349_checked : box12112_15_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram349_run (by decide +kernel)

private def box12112_15_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram348_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271))).map Grid.toRows)
private def box12112_15_gram350_run0 : Option (Grid 12) := box12112_15_gram350_run0Rows.map Grid.ofRows
private theorem box12112_15_gram350_run0_eq : (box12112_15_gram348_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271)) = box12112_15_gram350_run0 := by decide +kernel

private theorem box12112_15_gram350_run : box12112_15_gram348_right.bind (run row12112Orientation.signs 6 0x829692868652863265329271) = box12112_15_gram350_run0 :=
  box12112_15_gram350_run0_eq

def box12112_15_gram350 : Tree 12 := .close 6 0x829692868652863265329271
private theorem box12112_15_gram350_checked : box12112_15_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram350_run (by decide +kernel)

def box12112_15_gram348 : Tree 12 := .split 8 0x90717063768372839183815286328132 2 3 (78576124709838) box12112_15_gram349 box12112_15_gram350
private theorem box12112_15_gram348_checked : box12112_15_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram348_run box12112_15_gram348_left_eq box12112_15_gram348_right_eq box12112_15_gram349_checked box12112_15_gram350_checked

private def box12112_15_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram347_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b276768365828632b16572838652))).map Grid.toRows)
private def box12112_15_gram351_run0 : Option (Grid 12) := box12112_15_gram351_run0Rows.map Grid.ofRows
private theorem box12112_15_gram351_run0_eq : (box12112_15_gram347_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b276768365828632b16572838652)) = box12112_15_gram351_run0 := by decide +kernel

private theorem box12112_15_gram351_run : box12112_15_gram347_right.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b372b276768365828632b16572838652) = box12112_15_gram351_run0 :=
  box12112_15_gram351_run0_eq

private def box12112_15_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram351_run0 0 0 2 3 (78576124709838) false).map Grid.toRows)
private def box12112_15_gram351_left : Option (Grid 12) := box12112_15_gram351_leftRows.map Grid.ofRows
private theorem box12112_15_gram351_left_eq : splitChild? row12112Orientation.signs box12112_15_gram351_run0 0 0 2 3 (78576124709838) false = box12112_15_gram351_left := by decide +kernel

private def box12112_15_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram351_run0 0 0 2 3 (78576124709838) true).map Grid.toRows)
private def box12112_15_gram351_right : Option (Grid 12) := box12112_15_gram351_rightRows.map Grid.ofRows
private theorem box12112_15_gram351_right_eq : splitChild? row12112Orientation.signs box12112_15_gram351_run0 0 0 2 3 (78576124709838) true = box12112_15_gram351_right := by decide +kernel

private def box12112_15_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram351_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132))).map Grid.toRows)
private def box12112_15_gram352_run0 : Option (Grid 12) := box12112_15_gram352_run0Rows.map Grid.ofRows
private theorem box12112_15_gram352_run0_eq : (box12112_15_gram351_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132)) = box12112_15_gram352_run0 := by decide +kernel

private theorem box12112_15_gram352_run : box12112_15_gram351_left.bind (run row12112Orientation.signs 12 0xb1a5a194b5636582538291825182b372b172863281327132) = box12112_15_gram352_run0 :=
  box12112_15_gram352_run0_eq

def box12112_15_gram352 : Tree 12 := .close 12 0xb1a5a194b5636582538291825182b372b172863281327132
private theorem box12112_15_gram352_checked : box12112_15_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram351_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram352_run (by decide +kernel)

private def box12112_15_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram351_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130))).map Grid.toRows)
private def box12112_15_gram353_run0 : Option (Grid 12) := box12112_15_gram353_run0Rows.map Grid.ofRows
private theorem box12112_15_gram353_run0_eq : (box12112_15_gram351_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130)) = box12112_15_gram353_run0 := by decide +kernel

private theorem box12112_15_gram353_run : box12112_15_gram351_right.bind (run row12112Orientation.signs 13 0xb1a5a194b563538291825182b372b17265328132713251322130) = box12112_15_gram353_run0 :=
  box12112_15_gram353_run0_eq

def box12112_15_gram353 : Tree 12 := .close 13 0xb1a5a194b563538291825182b372b17265328132713251322130
private theorem box12112_15_gram353_checked : box12112_15_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram351_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram353_run (by decide +kernel)

def box12112_15_gram351 : Tree 12 := .split 13 0xb263b372b263b372b263b372b276768365828632b16572838652 2 3 (78576124709838) box12112_15_gram352 box12112_15_gram353
private theorem box12112_15_gram351_checked : box12112_15_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram351_run box12112_15_gram351_left_eq box12112_15_gram351_right_eq box12112_15_gram352_checked box12112_15_gram353_checked

def box12112_15_gram347 : Tree 12 := .split 6 0x902172639362653261326032 2 8 (-102650048262245) box12112_15_gram348 box12112_15_gram351
private theorem box12112_15_gram347_checked : box12112_15_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram343_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram347_run box12112_15_gram347_left_eq box12112_15_gram347_right_eq box12112_15_gram348_checked box12112_15_gram351_checked

def box12112_15_gram343 : Tree 12 := .split 4 0x9271728351322130 3 6 (-20338269811481) box12112_15_gram344 box12112_15_gram347
private theorem box12112_15_gram343_checked : box12112_15_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram343_run box12112_15_gram343_left_eq box12112_15_gram343_right_eq box12112_15_gram344_checked box12112_15_gram347_checked

def box12112_15_gram335 : Tree 12 := .split 0 0x0 2 3 (70449331964593) box12112_15_gram336 box12112_15_gram343
private theorem box12112_15_gram335_checked : box12112_15_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram334_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram335_run box12112_15_gram335_left_eq box12112_15_gram335_right_eq box12112_15_gram336_checked box12112_15_gram343_checked

private def box12112_15_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram334_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_15_gram354_run0 : Option (Grid 12) := box12112_15_gram354_run0Rows.map Grid.ofRows
private theorem box12112_15_gram354_run0_eq : (box12112_15_gram334_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_15_gram354_run0 := by decide +kernel

private theorem box12112_15_gram354_run : box12112_15_gram334_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_15_gram354_run0 :=
  box12112_15_gram354_run0_eq

private def box12112_15_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram354_run0 0 0 2 3 (70449331964593) false).map Grid.toRows)
private def box12112_15_gram354_left : Option (Grid 12) := box12112_15_gram354_leftRows.map Grid.ofRows
private theorem box12112_15_gram354_left_eq : splitChild? row12112Orientation.signs box12112_15_gram354_run0 0 0 2 3 (70449331964593) false = box12112_15_gram354_left := by decide +kernel

private def box12112_15_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram354_run0 0 0 2 3 (70449331964593) true).map Grid.toRows)
private def box12112_15_gram354_right : Option (Grid 12) := box12112_15_gram354_rightRows.map Grid.ofRows
private theorem box12112_15_gram354_right_eq : splitChild? row12112Orientation.signs box12112_15_gram354_run0 0 0 2 3 (70449331964593) true = box12112_15_gram354_right := by decide +kernel

private def box12112_15_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram354_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130))).map Grid.toRows)
private def box12112_15_gram355_run0 : Option (Grid 12) := box12112_15_gram355_run0Rows.map Grid.ofRows
private theorem box12112_15_gram355_run0_eq : (box12112_15_gram354_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130)) = box12112_15_gram355_run0 := by decide +kernel

private theorem box12112_15_gram355_run : box12112_15_gram354_left.bind (run row12112Orientation.signs 11 0x43214398428593628461421092868632813261322130) = box12112_15_gram355_run0 :=
  box12112_15_gram355_run0_eq

def box12112_15_gram355 : Tree 12 := .close 11 0x43214398428593628461421092868632813261322130
private theorem box12112_15_gram355_checked : box12112_15_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram355_run (by decide +kernel)

private def box12112_15_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram354_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b276b165768372835382518286328132613251322130))).map Grid.toRows)
private def box12112_15_gram356_run0 : Option (Grid 12) := box12112_15_gram356_run0Rows.map Grid.ofRows
private theorem box12112_15_gram356_run0_eq : (box12112_15_gram354_right.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b276b165768372835382518286328132613251322130)) = box12112_15_gram356_run0 := by decide +kernel

private def box12112_15_gram356_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram356_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_15_gram356_run32 : Option (Grid 12) := box12112_15_gram356_run32Rows.map Grid.ofRows
private theorem box12112_15_gram356_run32_eq : (box12112_15_gram356_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_15_gram356_run32 := by decide +kernel

private theorem box12112_15_gram356_run : box12112_15_gram354_right.bind (run row12112Orientation.signs 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b276b165768372835382518286328132613251322130) = box12112_15_gram356_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b276b165768372835382518286328132613251322130 box12112_15_gram356_run0_eq (box12112_15_gram356_run32_eq)

private def box12112_15_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram356_run32 0 0 3 6 (-20338269811481) false).map Grid.toRows)
private def box12112_15_gram356_left : Option (Grid 12) := box12112_15_gram356_leftRows.map Grid.ofRows
private theorem box12112_15_gram356_left_eq : splitChild? row12112Orientation.signs box12112_15_gram356_run32 0 0 3 6 (-20338269811481) false = box12112_15_gram356_left := by decide +kernel

private def box12112_15_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram356_run32 0 0 3 6 (-20338269811481) true).map Grid.toRows)
private def box12112_15_gram356_right : Option (Grid 12) := box12112_15_gram356_rightRows.map Grid.ofRows
private theorem box12112_15_gram356_right_eq : splitChild? row12112Orientation.signs box12112_15_gram356_run32 0 0 3 6 (-20338269811481) true = box12112_15_gram356_right := by decide +kernel

private def box12112_15_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram356_left.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86376b3b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532))).map Grid.toRows)
private def box12112_15_gram357_run0 : Option (Grid 12) := box12112_15_gram357_run0Rows.map Grid.ofRows
private theorem box12112_15_gram357_run0_eq : (box12112_15_gram356_left.bind (run row12112Orientation.signs 32 0xb3879286b8738673b86376b3b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532)) = box12112_15_gram357_run0 := by decide +kernel

private def box12112_15_gram357_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram357_run0.bind (run row12112Orientation.signs 5 0xb3879286b8738673b863))).map Grid.toRows)
private def box12112_15_gram357_run32 : Option (Grid 12) := box12112_15_gram357_run32Rows.map Grid.ofRows
private theorem box12112_15_gram357_run32_eq : (box12112_15_gram357_run0.bind (run row12112Orientation.signs 5 0xb3879286b8738673b863)) = box12112_15_gram357_run32 := by decide +kernel

private theorem box12112_15_gram357_run : box12112_15_gram356_left.bind (run row12112Orientation.signs 37 0xb3879286b8738673b86376b3b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532) = box12112_15_gram357_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb3879286b8738673b86376b3b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532 box12112_15_gram357_run0_eq (box12112_15_gram357_run32_eq)

private def box12112_15_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram357_run32 0 0 2 8 (-79518198899638) false).map Grid.toRows)
private def box12112_15_gram357_left : Option (Grid 12) := box12112_15_gram357_leftRows.map Grid.ofRows
private theorem box12112_15_gram357_left_eq : splitChild? row12112Orientation.signs box12112_15_gram357_run32 0 0 2 8 (-79518198899638) false = box12112_15_gram357_left := by decide +kernel

private def box12112_15_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_15_gram357_run32 0 0 2 8 (-79518198899638) true).map Grid.toRows)
private def box12112_15_gram357_right : Option (Grid 12) := box12112_15_gram357_rightRows.map Grid.ofRows
private theorem box12112_15_gram357_right_eq : splitChild? row12112Orientation.signs box12112_15_gram357_run32 0 0 2 8 (-79518198899638) true = box12112_15_gram357_right := by decide +kernel

private def box12112_15_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram357_left.bind (run row12112Orientation.signs 21 0x7296928686b376b3b8739271b321b387b1a5a19472837183b863b563b2636582538291825182b1328132))).map Grid.toRows)
private def box12112_15_gram358_run0 : Option (Grid 12) := box12112_15_gram358_run0Rows.map Grid.ofRows
private theorem box12112_15_gram358_run0_eq : (box12112_15_gram357_left.bind (run row12112Orientation.signs 21 0x7296928686b376b3b8739271b321b387b1a5a19472837183b863b563b2636582538291825182b1328132)) = box12112_15_gram358_run0 := by decide +kernel

private theorem box12112_15_gram358_run : box12112_15_gram357_left.bind (run row12112Orientation.signs 21 0x7296928686b376b3b8739271b321b387b1a5a19472837183b863b563b2636582538291825182b1328132) = box12112_15_gram358_run0 :=
  box12112_15_gram358_run0_eq

def box12112_15_gram358 : Tree 12 := .close 21 0x7296928686b376b3b8739271b321b387b1a5a19472837183b863b563b2636582538291825182b1328132
private theorem box12112_15_gram358_checked : box12112_15_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_15_gram358_run (by decide +kernel)

private def box12112_15_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram357_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_15_gram359_run0 : Option (Grid 12) := box12112_15_gram359_run0Rows.map Grid.ofRows
private theorem box12112_15_gram359_run0_eq : (box12112_15_gram357_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_15_gram359_run0 := by decide +kernel

private theorem box12112_15_gram359_run : box12112_15_gram357_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_15_gram359_run0 :=
  box12112_15_gram359_run0_eq

def box12112_15_gram359 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_15_gram359_checked : box12112_15_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram359_run (by decide +kernel)

def box12112_15_gram357 : Tree 12 := .split 37 0xb3879286b8738673b86376b3b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b863b387b873b8636532 2 8 (-79518198899638) box12112_15_gram358 box12112_15_gram359
private theorem box12112_15_gram357_checked : box12112_15_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram357_run box12112_15_gram357_left_eq box12112_15_gram357_right_eq box12112_15_gram358_checked box12112_15_gram359_checked

private def box12112_15_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram356_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b2636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b37286326532))).map Grid.toRows)
private def box12112_15_gram360_run0 : Option (Grid 12) := box12112_15_gram360_run0Rows.map Grid.ofRows
private theorem box12112_15_gram360_run0_eq : (box12112_15_gram356_right.bind (run row12112Orientation.signs 32 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b2636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b37286326532)) = box12112_15_gram360_run0 := by decide +kernel

private def box12112_15_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_15_gram360_run0.bind (run row12112Orientation.signs 6 0x51bab1a5a194b5639182a152))).map Grid.toRows)
private def box12112_15_gram360_run32 : Option (Grid 12) := box12112_15_gram360_run32Rows.map Grid.ofRows
private theorem box12112_15_gram360_run32_eq : (box12112_15_gram360_run0.bind (run row12112Orientation.signs 6 0x51bab1a5a194b5639182a152)) = box12112_15_gram360_run32 := by decide +kernel

private theorem box12112_15_gram360_run : box12112_15_gram356_right.bind (run row12112Orientation.signs 38 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b2636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b37286326532) = box12112_15_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b2636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b37286326532 box12112_15_gram360_run0_eq (box12112_15_gram360_run32_eq)

def box12112_15_gram360 : Tree 12 := .close 38 0x51bab1a5a194b5639182a1526532b132a2b8b38753869286a8b5b8738673b863b563b2636532b387538676b3b8738673b863b38776b3b873b863b387b873b863b387b873b863b37286326532
private theorem box12112_15_gram360_checked : box12112_15_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram356_right = true :=
  Tree.checkToFrom_close_eq box12112_15_gram360_run (by decide +kernel)

def box12112_15_gram356 : Tree 12 := .split 34 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3724210b276b165768372835382518286328132613251322130 3 6 (-20338269811481) box12112_15_gram357 box12112_15_gram360
private theorem box12112_15_gram356_checked : box12112_15_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram354_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram356_run box12112_15_gram356_left_eq box12112_15_gram356_right_eq box12112_15_gram357_checked box12112_15_gram360_checked

def box12112_15_gram354 : Tree 12 := .split 1 0x8652 2 3 (70449331964593) box12112_15_gram355 box12112_15_gram356
private theorem box12112_15_gram354_checked : box12112_15_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram334_right = true :=
  Tree.checkToFrom_split_eq box12112_15_gram354_run box12112_15_gram354_left_eq box12112_15_gram354_right_eq box12112_15_gram355_checked box12112_15_gram356_checked

def box12112_15_gram334 : Tree 12 := .split 5 0x51207263506365326032 2 8 (-91084123580941) box12112_15_gram335 box12112_15_gram354
theorem box12112_15_gram334_checked : box12112_15_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_15_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_15_gram334_run box12112_15_gram334_left_eq box12112_15_gram334_right_eq box12112_15_gram335_checked box12112_15_gram354_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
