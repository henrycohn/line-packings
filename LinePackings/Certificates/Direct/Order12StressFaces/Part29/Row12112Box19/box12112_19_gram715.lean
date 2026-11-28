module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_19_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram714_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_19_gram715_run0 : Option (Grid 12) := box12112_19_gram715_run0Rows.map Grid.ofRows
private theorem box12112_19_gram715_run0_eq : (box12112_19_gram714_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_19_gram715_run0 := by decide +kernel

private theorem box12112_19_gram715_run : box12112_19_gram714_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_19_gram715_run0 :=
  box12112_19_gram715_run0_eq

private def box12112_19_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram715_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram715_left : Option (Grid 12) := box12112_19_gram715_leftRows.map Grid.ofRows
private theorem box12112_19_gram715_left_eq : splitChild? row12112Orientation.signs box12112_19_gram715_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram715_left := by decide +kernel

private def box12112_19_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram715_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram715_right : Option (Grid 12) := box12112_19_gram715_rightRows.map Grid.ofRows
private theorem box12112_19_gram715_right_eq : splitChild? row12112Orientation.signs box12112_19_gram715_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram715_right := by decide +kernel

private theorem box12112_19_gram716_run : box12112_19_gram715_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram715_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram715_left

private def box12112_19_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram715_left 0 0 2 3 (56181675176522) false).map Grid.toRows)
private def box12112_19_gram716_left : Option (Grid 12) := box12112_19_gram716_leftRows.map Grid.ofRows
private theorem box12112_19_gram716_left_eq : splitChild? row12112Orientation.signs box12112_19_gram715_left 0 0 2 3 (56181675176522) false = box12112_19_gram716_left := by decide +kernel

private def box12112_19_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram715_left 0 0 2 3 (56181675176522) true).map Grid.toRows)
private def box12112_19_gram716_right : Option (Grid 12) := box12112_19_gram716_rightRows.map Grid.ofRows
private theorem box12112_19_gram716_right_eq : splitChild? row12112Orientation.signs box12112_19_gram715_left 0 0 2 3 (56181675176522) true = box12112_19_gram716_right := by decide +kernel

private def box12112_19_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram716_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_19_gram717_run0 : Option (Grid 12) := box12112_19_gram717_run0Rows.map Grid.ofRows
private theorem box12112_19_gram717_run0_eq : (box12112_19_gram716_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_19_gram717_run0 := by decide +kernel

private theorem box12112_19_gram717_run : box12112_19_gram716_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_19_gram717_run0 :=
  box12112_19_gram717_run0_eq

private def box12112_19_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram717_run0 0 0 3 6 (40959856402035) false).map Grid.toRows)
private def box12112_19_gram717_left : Option (Grid 12) := box12112_19_gram717_leftRows.map Grid.ofRows
private theorem box12112_19_gram717_left_eq : splitChild? row12112Orientation.signs box12112_19_gram717_run0 0 0 3 6 (40959856402035) false = box12112_19_gram717_left := by decide +kernel

private def box12112_19_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram717_run0 0 0 3 6 (40959856402035) true).map Grid.toRows)
private def box12112_19_gram717_right : Option (Grid 12) := box12112_19_gram717_rightRows.map Grid.ofRows
private theorem box12112_19_gram717_right_eq : splitChild? row12112Orientation.signs box12112_19_gram717_run0 0 0 3 6 (40959856402035) true = box12112_19_gram717_right := by decide +kernel

private def box12112_19_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram717_left.bind (run row12112Orientation.signs 32 0x51bab187a186a8b5b1a5b873b863b563a65363826532b132813261325132b1302130a3b753863286b3767683b26382638163b063638260825162863265326132))).map Grid.toRows)
private def box12112_19_gram718_run0 : Option (Grid 12) := box12112_19_gram718_run0Rows.map Grid.ofRows
private theorem box12112_19_gram718_run0_eq : (box12112_19_gram717_left.bind (run row12112Orientation.signs 32 0x51bab187a186a8b5b1a5b873b863b563a65363826532b132813261325132b1302130a3b753863286b3767683b26382638163b063638260825162863265326132)) = box12112_19_gram718_run0 := by decide +kernel

private theorem box12112_19_gram718_run : box12112_19_gram717_left.bind (run row12112Orientation.signs 32 0x51bab187a186a8b5b1a5b873b863b563a65363826532b132813261325132b1302130a3b753863286b3767683b26382638163b063638260825162863265326132) = box12112_19_gram718_run0 :=
  box12112_19_gram718_run0_eq

def box12112_19_gram718 : Tree 12 := .close 32 0x51bab187a186a8b5b1a5b873b863b563a65363826532b132813261325132b1302130a3b753863286b3767683b26382638163b063638260825162863265326132
private theorem box12112_19_gram718_checked : box12112_19_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram717_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram718_run (by decide +kernel)

private def box12112_19_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram717_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_19_gram719_run0 : Option (Grid 12) := box12112_19_gram719_run0Rows.map Grid.ofRows
private theorem box12112_19_gram719_run0_eq : (box12112_19_gram717_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_19_gram719_run0 := by decide +kernel

private theorem box12112_19_gram719_run : box12112_19_gram717_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_19_gram719_run0 :=
  box12112_19_gram719_run0_eq

def box12112_19_gram719 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_19_gram719_checked : box12112_19_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram717_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram719_run (by decide +kernel)

def box12112_19_gram717 : Tree 12 := .split 3 0x865265322130 3 6 (40959856402035) box12112_19_gram718 box12112_19_gram719
private theorem box12112_19_gram717_checked : box12112_19_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram716_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram717_run box12112_19_gram717_left_eq box12112_19_gram717_right_eq box12112_19_gram718_checked box12112_19_gram719_checked

private theorem box12112_19_gram720_run : box12112_19_gram716_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram716_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram716_right

private def box12112_19_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram716_right 0 0 3 6 (40959856402035) false).map Grid.toRows)
private def box12112_19_gram720_left : Option (Grid 12) := box12112_19_gram720_leftRows.map Grid.ofRows
private theorem box12112_19_gram720_left_eq : splitChild? row12112Orientation.signs box12112_19_gram716_right 0 0 3 6 (40959856402035) false = box12112_19_gram720_left := by decide +kernel

private def box12112_19_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram716_right 0 0 3 6 (40959856402035) true).map Grid.toRows)
private def box12112_19_gram720_right : Option (Grid 12) := box12112_19_gram720_rightRows.map Grid.ofRows
private theorem box12112_19_gram720_right_eq : splitChild? row12112Orientation.signs box12112_19_gram716_right 0 0 3 6 (40959856402035) true = box12112_19_gram720_right := by decide +kernel

private def box12112_19_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram720_left.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
private def box12112_19_gram721_run0 : Option (Grid 12) := box12112_19_gram721_run0Rows.map Grid.ofRows
private theorem box12112_19_gram721_run0_eq : (box12112_19_gram720_left.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_19_gram721_run0 := by decide +kernel

private theorem box12112_19_gram721_run : box12112_19_gram720_left.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_19_gram721_run0 :=
  box12112_19_gram721_run0_eq

private def box12112_19_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram721_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram721_left : Option (Grid 12) := box12112_19_gram721_leftRows.map Grid.ofRows
private theorem box12112_19_gram721_left_eq : splitChild? row12112Orientation.signs box12112_19_gram721_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram721_left := by decide +kernel

private def box12112_19_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram721_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram721_right : Option (Grid 12) := box12112_19_gram721_rightRows.map Grid.ofRows
private theorem box12112_19_gram721_right_eq : splitChild? row12112Orientation.signs box12112_19_gram721_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram721_right := by decide +kernel

private theorem box12112_19_gram722_run : box12112_19_gram721_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram721_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram721_left

private def box12112_19_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram721_left 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram722_left : Option (Grid 12) := box12112_19_gram722_leftRows.map Grid.ofRows
private theorem box12112_19_gram722_left_eq : splitChild? row12112Orientation.signs box12112_19_gram721_left 0 0 2 3 (72341852554399) false = box12112_19_gram722_left := by decide +kernel

private def box12112_19_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram721_left 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram722_right : Option (Grid 12) := box12112_19_gram722_rightRows.map Grid.ofRows
private theorem box12112_19_gram722_right_eq : splitChild? row12112Orientation.signs box12112_19_gram721_left 0 0 2 3 (72341852554399) true = box12112_19_gram722_right := by decide +kernel

private def box12112_19_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram722_left.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b263b832b387b873b263b3875386b8326532b873b263b372b263b37253867283b263b3727281863281327283b263b162865281526532613251322130))).map Grid.toRows)
private def box12112_19_gram723_run0 : Option (Grid 12) := box12112_19_gram723_run0Rows.map Grid.ofRows
private theorem box12112_19_gram723_run0_eq : (box12112_19_gram722_left.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b263b832b387b873b263b3875386b8326532b873b263b372b263b37253867283b263b3727281863281327283b263b162865281526532613251322130)) = box12112_19_gram723_run0 := by decide +kernel

private def box12112_19_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram723_run0.bind (run row12112Orientation.signs 3 0xb38776b3b873))).map Grid.toRows)
private def box12112_19_gram723_run32 : Option (Grid 12) := box12112_19_gram723_run32Rows.map Grid.ofRows
private theorem box12112_19_gram723_run32_eq : (box12112_19_gram723_run0.bind (run row12112Orientation.signs 3 0xb38776b3b873)) = box12112_19_gram723_run32 := by decide +kernel

private theorem box12112_19_gram723_run : box12112_19_gram722_left.bind (run row12112Orientation.signs 35 0xb38776b3b873b832b387b263b832b387b873b263b3875386b8326532b873b263b372b263b37253867283b263b3727281863281327283b263b162865281526532613251322130) = box12112_19_gram723_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb38776b3b873b832b387b263b832b387b873b263b3875386b8326532b873b263b372b263b37253867283b263b3727281863281327283b263b162865281526532613251322130 box12112_19_gram723_run0_eq (box12112_19_gram723_run32_eq)

private def box12112_19_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram723_run32 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram723_left : Option (Grid 12) := box12112_19_gram723_leftRows.map Grid.ofRows
private theorem box12112_19_gram723_left_eq : splitChild? row12112Orientation.signs box12112_19_gram723_run32 0 0 3 6 (29065400273049) false = box12112_19_gram723_left := by decide +kernel

private def box12112_19_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram723_run32 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram723_right : Option (Grid 12) := box12112_19_gram723_rightRows.map Grid.ofRows
private theorem box12112_19_gram723_right_eq : splitChild? row12112Orientation.signs box12112_19_gram723_run32 0 0 3 6 (29065400273049) true = box12112_19_gram723_right := by decide +kernel

private def box12112_19_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram723_left.bind (run row12112Orientation.signs 32 0xb1a551a4a154b563b372a152b1325461a25151baa2b854969586a8b5b1a5b873b863b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b8636132))).map Grid.toRows)
private def box12112_19_gram724_run0 : Option (Grid 12) := box12112_19_gram724_run0Rows.map Grid.ofRows
private theorem box12112_19_gram724_run0_eq : (box12112_19_gram723_left.bind (run row12112Orientation.signs 32 0xb1a551a4a154b563b372a152b1325461a25151baa2b854969586a8b5b1a5b873b863b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b8636132)) = box12112_19_gram724_run0 := by decide +kernel

private def box12112_19_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram724_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a154b563b372a152b132))).map Grid.toRows)
private def box12112_19_gram724_run32 : Option (Grid 12) := box12112_19_gram724_run32Rows.map Grid.ofRows
private theorem box12112_19_gram724_run32_eq : (box12112_19_gram724_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a154b563b372a152b132)) = box12112_19_gram724_run32 := by decide +kernel

private theorem box12112_19_gram724_run : box12112_19_gram723_left.bind (run row12112Orientation.signs 39 0xb1a551a4a154b563b372a152b1325461a25151baa2b854969586a8b5b1a5b873b863b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b8636132) = box12112_19_gram724_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a551a4a154b563b372a152b1325461a25151baa2b854969586a8b5b1a5b873b863b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b8636132 box12112_19_gram724_run0_eq (box12112_19_gram724_run32_eq)

def box12112_19_gram724 : Tree 12 := .close 39 0xb1a551a4a154b563b372a152b1325461a25151baa2b854969586a8b5b1a5b873b863b563b263b372a1526532b1325132a2b8b3875386a8b5b873b863b563b26372636532b387538676b3b8636132
private theorem box12112_19_gram724_checked : box12112_19_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram724_run (by decide +kernel)

private def box12112_19_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram723_right.bind (run row12112Orientation.signs 31 0xa154a1b2548242b15461a251425151ba5496a1b5b1a5b563b263b372a1526532b1325132a2b895865386a8b5a265b873b863b563b2637263863265326132))).map Grid.toRows)
private def box12112_19_gram725_run0 : Option (Grid 12) := box12112_19_gram725_run0Rows.map Grid.ofRows
private theorem box12112_19_gram725_run0_eq : (box12112_19_gram723_right.bind (run row12112Orientation.signs 31 0xa154a1b2548242b15461a251425151ba5496a1b5b1a5b563b263b372a1526532b1325132a2b895865386a8b5a265b873b863b563b2637263863265326132)) = box12112_19_gram725_run0 := by decide +kernel

private theorem box12112_19_gram725_run : box12112_19_gram723_right.bind (run row12112Orientation.signs 31 0xa154a1b2548242b15461a251425151ba5496a1b5b1a5b563b263b372a1526532b1325132a2b895865386a8b5a265b873b863b563b2637263863265326132) = box12112_19_gram725_run0 :=
  box12112_19_gram725_run0_eq

def box12112_19_gram725 : Tree 12 := .close 31 0xa154a1b2548242b15461a251425151ba5496a1b5b1a5b563b263b372a1526532b1325132a2b895865386a8b5a265b873b863b563b2637263863265326132
private theorem box12112_19_gram725_checked : box12112_19_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram725_run (by decide +kernel)

def box12112_19_gram723 : Tree 12 := .split 35 0xb38776b3b873b832b387b263b832b387b873b263b3875386b8326532b873b263b372b263b37253867283b263b3727281863281327283b263b162865281526532613251322130 3 6 (29065400273049) box12112_19_gram724 box12112_19_gram725
private theorem box12112_19_gram723_checked : box12112_19_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram722_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram723_run box12112_19_gram723_left_eq box12112_19_gram723_right_eq box12112_19_gram724_checked box12112_19_gram725_checked

private def box12112_19_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram722_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130))).map Grid.toRows)
private def box12112_19_gram726_run0 : Option (Grid 12) := box12112_19_gram726_run0Rows.map Grid.ofRows
private theorem box12112_19_gram726_run0_eq : (box12112_19_gram722_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130)) = box12112_19_gram726_run0 := by decide +kernel

private theorem box12112_19_gram726_run : box12112_19_gram722_right.bind (run row12112Orientation.signs 7 0x75217283b1626132513272302130) = box12112_19_gram726_run0 :=
  box12112_19_gram726_run0_eq

private def box12112_19_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram726_run0 0 0 3 6 (29065400273049) false).map Grid.toRows)
private def box12112_19_gram726_left : Option (Grid 12) := box12112_19_gram726_leftRows.map Grid.ofRows
private theorem box12112_19_gram726_left_eq : splitChild? row12112Orientation.signs box12112_19_gram726_run0 0 0 3 6 (29065400273049) false = box12112_19_gram726_left := by decide +kernel

private def box12112_19_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram726_run0 0 0 3 6 (29065400273049) true).map Grid.toRows)
private def box12112_19_gram726_right : Option (Grid 12) := box12112_19_gram726_rightRows.map Grid.ofRows
private theorem box12112_19_gram726_right_eq : splitChild? row12112Orientation.signs box12112_19_gram726_run0 0 0 3 6 (29065400273049) true = box12112_19_gram726_right := by decide +kernel

private theorem box12112_19_gram727_run : box12112_19_gram726_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram726_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram726_left

private def box12112_19_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram726_left 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram727_left : Option (Grid 12) := box12112_19_gram727_leftRows.map Grid.ofRows
private theorem box12112_19_gram727_left_eq : splitChild? row12112Orientation.signs box12112_19_gram726_left 0 0 2 8 (-104195473702613) false = box12112_19_gram727_left := by decide +kernel

private def box12112_19_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram726_left 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram727_right : Option (Grid 12) := box12112_19_gram727_rightRows.map Grid.ofRows
private theorem box12112_19_gram727_right_eq : splitChild? row12112Orientation.signs box12112_19_gram726_left 0 0 2 8 (-104195473702613) true = box12112_19_gram727_right := by decide +kernel

private def box12112_19_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram727_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_19_gram728_run0 : Option (Grid 12) := box12112_19_gram728_run0Rows.map Grid.ofRows
private theorem box12112_19_gram728_run0_eq : (box12112_19_gram727_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_19_gram728_run0 := by decide +kernel

private theorem box12112_19_gram728_run : box12112_19_gram727_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_19_gram728_run0 :=
  box12112_19_gram728_run0_eq

private def box12112_19_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram728_run0 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram728_left : Option (Grid 12) := box12112_19_gram728_leftRows.map Grid.ofRows
private theorem box12112_19_gram728_left_eq : splitChild? row12112Orientation.signs box12112_19_gram728_run0 0 0 2 3 (80421941243337) false = box12112_19_gram728_left := by decide +kernel

private def box12112_19_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram728_run0 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram728_right : Option (Grid 12) := box12112_19_gram728_rightRows.map Grid.ofRows
private theorem box12112_19_gram728_right_eq : splitChild? row12112Orientation.signs box12112_19_gram728_run0 0 0 2 3 (80421941243337) true = box12112_19_gram728_right := by decide +kernel

private def box12112_19_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram728_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271))).map Grid.toRows)
private def box12112_19_gram729_run0 : Option (Grid 12) := box12112_19_gram729_run0Rows.map Grid.ofRows
private theorem box12112_19_gram729_run0_eq : (box12112_19_gram728_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271)) = box12112_19_gram729_run0 := by decide +kernel

private theorem box12112_19_gram729_run : box12112_19_gram728_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271) = box12112_19_gram729_run0 :=
  box12112_19_gram729_run0_eq

def box12112_19_gram729 : Tree 12 := .close 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271
private theorem box12112_19_gram729_checked : box12112_19_gram729.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram728_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram729_run (by decide +kernel)

private def box12112_19_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram728_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613292712130))).map Grid.toRows)
private def box12112_19_gram730_run0 : Option (Grid 12) := box12112_19_gram730_run0Rows.map Grid.ofRows
private theorem box12112_19_gram730_run0_eq : (box12112_19_gram728_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613292712130)) = box12112_19_gram730_run0 := by decide +kernel

private theorem box12112_19_gram730_run : box12112_19_gram728_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132613292712130) = box12112_19_gram730_run0 :=
  box12112_19_gram730_run0_eq

def box12112_19_gram730 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132613292712130
private theorem box12112_19_gram730_checked : box12112_19_gram730.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram728_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram730_run (by decide +kernel)

def box12112_19_gram728 : Tree 12 := .split 3 0x728575217283 2 3 (80421941243337) box12112_19_gram729 box12112_19_gram730
private theorem box12112_19_gram728_checked : box12112_19_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram727_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram728_run box12112_19_gram728_left_eq box12112_19_gram728_right_eq box12112_19_gram729_checked box12112_19_gram730_checked

private def box12112_19_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram727_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382))).map Grid.toRows)
private def box12112_19_gram731_run0 : Option (Grid 12) := box12112_19_gram731_run0Rows.map Grid.ofRows
private theorem box12112_19_gram731_run0_eq : (box12112_19_gram727_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382)) = box12112_19_gram731_run0 := by decide +kernel

private theorem box12112_19_gram731_run : box12112_19_gram727_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b2637283728575835382) = box12112_19_gram731_run0 :=
  box12112_19_gram731_run0_eq

private def box12112_19_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram731_run0 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram731_left : Option (Grid 12) := box12112_19_gram731_leftRows.map Grid.ofRows
private theorem box12112_19_gram731_left_eq : splitChild? row12112Orientation.signs box12112_19_gram731_run0 0 0 2 3 (80421941243337) false = box12112_19_gram731_left := by decide +kernel

private def box12112_19_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram731_run0 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram731_right : Option (Grid 12) := box12112_19_gram731_rightRows.map Grid.ofRows
private theorem box12112_19_gram731_right_eq : splitChild? row12112Orientation.signs box12112_19_gram731_run0 0 0 2 3 (80421941243337) true = box12112_19_gram731_right := by decide +kernel

private def box12112_19_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram731_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563538291825182b372b172653281327132))).map Grid.toRows)
private def box12112_19_gram732_run0 : Option (Grid 12) := box12112_19_gram732_run0Rows.map Grid.ofRows
private theorem box12112_19_gram732_run0_eq : (box12112_19_gram731_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563538291825182b372b172653281327132)) = box12112_19_gram732_run0 := by decide +kernel

private theorem box12112_19_gram732_run : box12112_19_gram731_left.bind (run row12112Orientation.signs 11 0xb1a5a194b563538291825182b372b172653281327132) = box12112_19_gram732_run0 :=
  box12112_19_gram732_run0_eq

def box12112_19_gram732 : Tree 12 := .close 11 0xb1a5a194b563538291825182b372b172653281327132
private theorem box12112_19_gram732_checked : box12112_19_gram732.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram731_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram732_run (by decide +kernel)

private def box12112_19_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram731_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635182b372b1729362653281327132513292712130))).map Grid.toRows)
private def box12112_19_gram733_run0 : Option (Grid 12) := box12112_19_gram733_run0Rows.map Grid.ofRows
private theorem box12112_19_gram733_run0_eq : (box12112_19_gram731_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635182b372b1729362653281327132513292712130)) = box12112_19_gram733_run0 := by decide +kernel

private theorem box12112_19_gram733_run : box12112_19_gram731_right.bind (run row12112Orientation.signs 14 0xb1a5a1949183b5635182b372b1729362653281327132513292712130) = box12112_19_gram733_run0 :=
  box12112_19_gram733_run0_eq

def box12112_19_gram733 : Tree 12 := .close 14 0xb1a5a1949183b5635182b372b1729362653281327132513292712130
private theorem box12112_19_gram733_checked : box12112_19_gram733.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram731_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram733_run (by decide +kernel)

def box12112_19_gram731 : Tree 12 := .split 9 0xb263b372b263b372b2637283728575835382 2 3 (80421941243337) box12112_19_gram732 box12112_19_gram733
private theorem box12112_19_gram731_checked : box12112_19_gram731.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram727_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram731_run box12112_19_gram731_left_eq box12112_19_gram731_right_eq box12112_19_gram732_checked box12112_19_gram733_checked

def box12112_19_gram727 : Tree 12 := .split 0 0x0 2 8 (-104195473702613) box12112_19_gram728 box12112_19_gram731
private theorem box12112_19_gram727_checked : box12112_19_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram726_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram727_run box12112_19_gram727_left_eq box12112_19_gram727_right_eq box12112_19_gram728_checked box12112_19_gram731_checked

private def box12112_19_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram726_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_19_gram734_run0 : Option (Grid 12) := box12112_19_gram734_run0Rows.map Grid.ofRows
private theorem box12112_19_gram734_run0_eq : (box12112_19_gram726_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_19_gram734_run0 := by decide +kernel

private theorem box12112_19_gram734_run : box12112_19_gram726_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_19_gram734_run0 :=
  box12112_19_gram734_run0_eq

private def box12112_19_gram734_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram734_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram734_left : Option (Grid 12) := box12112_19_gram734_leftRows.map Grid.ofRows
private theorem box12112_19_gram734_left_eq : splitChild? row12112Orientation.signs box12112_19_gram734_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram734_left := by decide +kernel

private def box12112_19_gram734_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram734_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram734_right : Option (Grid 12) := box12112_19_gram734_rightRows.map Grid.ofRows
private theorem box12112_19_gram734_right_eq : splitChild? row12112Orientation.signs box12112_19_gram734_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram734_right := by decide +kernel

private def box12112_19_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram734_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_19_gram735_run0 : Option (Grid 12) := box12112_19_gram735_run0Rows.map Grid.ofRows
private theorem box12112_19_gram735_run0_eq : (box12112_19_gram734_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_19_gram735_run0 := by decide +kernel

private theorem box12112_19_gram735_run : box12112_19_gram734_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_19_gram735_run0 :=
  box12112_19_gram735_run0_eq

private def box12112_19_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram735_run0 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram735_left : Option (Grid 12) := box12112_19_gram735_leftRows.map Grid.ofRows
private theorem box12112_19_gram735_left_eq : splitChild? row12112Orientation.signs box12112_19_gram735_run0 0 0 2 3 (80421941243337) false = box12112_19_gram735_left := by decide +kernel

private def box12112_19_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram735_run0 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram735_right : Option (Grid 12) := box12112_19_gram735_rightRows.map Grid.ofRows
private theorem box12112_19_gram735_right_eq : splitChild? row12112Orientation.signs box12112_19_gram735_run0 0 0 2 3 (80421941243337) true = box12112_19_gram735_right := by decide +kernel

private def box12112_19_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram735_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271))).map Grid.toRows)
private def box12112_19_gram736_run0 : Option (Grid 12) := box12112_19_gram736_run0Rows.map Grid.ofRows
private theorem box12112_19_gram736_run0_eq : (box12112_19_gram735_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271)) = box12112_19_gram736_run0 := by decide +kernel

private theorem box12112_19_gram736_run : box12112_19_gram735_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271) = box12112_19_gram736_run0 :=
  box12112_19_gram736_run0_eq

def box12112_19_gram736 : Tree 12 := .close 16 0x21b7b1a5a194b563b263b37265327132513272839183b2635382936281329271
private theorem box12112_19_gram736_checked : box12112_19_gram736.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram735_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram736_run (by decide +kernel)

private def box12112_19_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram735_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130))).map Grid.toRows)
private def box12112_19_gram737_run0 : Option (Grid 12) := box12112_19_gram737_run0Rows.map Grid.ofRows
private theorem box12112_19_gram737_run0_eq : (box12112_19_gram735_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130)) = box12112_19_gram737_run0 := by decide +kernel

private theorem box12112_19_gram737_run : box12112_19_gram735_right.bind (run row12112Orientation.signs 12 0x619464304031432143914210918393628132603292712130) = box12112_19_gram737_run0 :=
  box12112_19_gram737_run0_eq

def box12112_19_gram737 : Tree 12 := .close 12 0x619464304031432143914210918393628132603292712130
private theorem box12112_19_gram737_checked : box12112_19_gram737.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram735_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram737_run (by decide +kernel)

def box12112_19_gram735 : Tree 12 := .split 3 0x728575217283 2 3 (80421941243337) box12112_19_gram736 box12112_19_gram737
private theorem box12112_19_gram735_checked : box12112_19_gram735.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram734_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram735_run box12112_19_gram735_left_eq box12112_19_gram735_right_eq box12112_19_gram736_checked box12112_19_gram737_checked

private def box12112_19_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram734_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563b372a152b132b1a5a285b563b263b372a8b5b873b863b563b263b372a194b26391825182b37281329271b2767683728365828152863251327285758353828652))).map Grid.toRows)
private def box12112_19_gram738_run0 : Option (Grid 12) := box12112_19_gram738_run0Rows.map Grid.ofRows
private theorem box12112_19_gram738_run0_eq : (box12112_19_gram734_right.bind (run row12112Orientation.signs 32 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563b372a152b132b1a5a285b563b263b372a8b5b873b863b563b263b372a194b26391825182b37281329271b2767683728365828152863251327285758353828652)) = box12112_19_gram738_run0 := by decide +kernel

private def box12112_19_gram738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram738_run0.bind (run row12112Orientation.signs 14 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563))).map Grid.toRows)
private def box12112_19_gram738_run32 : Option (Grid 12) := box12112_19_gram738_run32Rows.map Grid.ofRows
private theorem box12112_19_gram738_run32_eq : (box12112_19_gram738_run0.bind (run row12112Orientation.signs 14 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563)) = box12112_19_gram738_run32 := by decide +kernel

private theorem box12112_19_gram738_run : box12112_19_gram734_right.bind (run row12112Orientation.signs 46 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563b372a152b132b1a5a285b563b263b372a8b5b873b863b563b263b372a194b26391825182b37281329271b2767683728365828152863251327285758353828652) = box12112_19_gram738_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563b372a152b132b1a5a285b563b263b372a8b5b873b863b563b263b372a194b26391825182b37281329271b2767683728365828152863251327285758353828652 box12112_19_gram738_run0_eq (box12112_19_gram738_run32_eq)

def box12112_19_gram738 : Tree 12 := .close 46 0xb1a2b172a152a2b172b1a25151bab1a5a19471839182815251bab563b372a152b132b1a5a285b563b263b372a8b5b873b863b563b263b372a194b26391825182b37281329271b2767683728365828152863251327285758353828652
private theorem box12112_19_gram738_checked : box12112_19_gram738.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram734_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram738_run (by decide +kernel)

def box12112_19_gram734 : Tree 12 := .split 1 0x6532 2 8 (-104195473702613) box12112_19_gram735 box12112_19_gram738
private theorem box12112_19_gram734_checked : box12112_19_gram734.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram726_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram734_run box12112_19_gram734_left_eq box12112_19_gram734_right_eq box12112_19_gram735_checked box12112_19_gram738_checked

def box12112_19_gram726 : Tree 12 := .split 7 0x75217283b1626132513272302130 3 6 (29065400273049) box12112_19_gram727 box12112_19_gram734
private theorem box12112_19_gram726_checked : box12112_19_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram722_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram726_run box12112_19_gram726_left_eq box12112_19_gram726_right_eq box12112_19_gram727_checked box12112_19_gram734_checked

def box12112_19_gram722 : Tree 12 := .split 0 0x0 2 3 (72341852554399) box12112_19_gram723 box12112_19_gram726
private theorem box12112_19_gram722_checked : box12112_19_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram721_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram722_run box12112_19_gram722_left_eq box12112_19_gram722_right_eq box12112_19_gram723_checked box12112_19_gram726_checked

private def box12112_19_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram721_right.bind (run row12112Orientation.signs 3 0x428576838652))).map Grid.toRows)
private def box12112_19_gram739_run0 : Option (Grid 12) := box12112_19_gram739_run0Rows.map Grid.ofRows
private theorem box12112_19_gram739_run0_eq : (box12112_19_gram721_right.bind (run row12112Orientation.signs 3 0x428576838652)) = box12112_19_gram739_run0 := by decide +kernel

private theorem box12112_19_gram739_run : box12112_19_gram721_right.bind (run row12112Orientation.signs 3 0x428576838652) = box12112_19_gram739_run0 :=
  box12112_19_gram739_run0_eq

private def box12112_19_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram739_run0 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram739_left : Option (Grid 12) := box12112_19_gram739_leftRows.map Grid.ofRows
private theorem box12112_19_gram739_left_eq : splitChild? row12112Orientation.signs box12112_19_gram739_run0 0 0 2 3 (72341852554399) false = box12112_19_gram739_left := by decide +kernel

private def box12112_19_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram739_run0 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram739_right : Option (Grid 12) := box12112_19_gram739_rightRows.map Grid.ofRows
private theorem box12112_19_gram739_right_eq : splitChild? row12112Orientation.signs box12112_19_gram739_run0 0 0 2 3 (72341852554399) true = box12112_19_gram739_right := by decide +kernel

private def box12112_19_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram739_left.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_19_gram740_run0 : Option (Grid 12) := box12112_19_gram740_run0Rows.map Grid.ofRows
private theorem box12112_19_gram740_run0_eq : (box12112_19_gram739_left.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_19_gram740_run0 := by decide +kernel

private theorem box12112_19_gram740_run : box12112_19_gram739_left.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_19_gram740_run0 :=
  box12112_19_gram740_run0_eq

def box12112_19_gram740 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_19_gram740_checked : box12112_19_gram740.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram739_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram740_run (by decide +kernel)

private def box12112_19_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram739_right.bind (run row12112Orientation.signs 32 0x436264324281843143214310421043b240814031b387b873b26343b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863b372b2767683728372638632653281322130))).map Grid.toRows)
private def box12112_19_gram741_run0 : Option (Grid 12) := box12112_19_gram741_run0Rows.map Grid.ofRows
private theorem box12112_19_gram741_run0_eq : (box12112_19_gram739_right.bind (run row12112Orientation.signs 32 0x436264324281843143214310421043b240814031b387b873b26343b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863b372b2767683728372638632653281322130)) = box12112_19_gram741_run0 := by decide +kernel

private def box12112_19_gram741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram741_run0.bind (run row12112Orientation.signs 9 0x436264324281843143214310421043b24081))).map Grid.toRows)
private def box12112_19_gram741_run32 : Option (Grid 12) := box12112_19_gram741_run32Rows.map Grid.ofRows
private theorem box12112_19_gram741_run32_eq : (box12112_19_gram741_run0.bind (run row12112Orientation.signs 9 0x436264324281843143214310421043b24081)) = box12112_19_gram741_run32 := by decide +kernel

private theorem box12112_19_gram741_run : box12112_19_gram739_right.bind (run row12112Orientation.signs 41 0x436264324281843143214310421043b240814031b387b873b26343b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863b372b2767683728372638632653281322130) = box12112_19_gram741_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x436264324281843143214310421043b240814031b387b873b26343b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863b372b2767683728372638632653281322130 box12112_19_gram741_run0_eq (box12112_19_gram741_run32_eq)

def box12112_19_gram741 : Tree 12 := .close 41 0x436264324281843143214310421043b240814031b387b873b26343b24251b38754969586b873b863b26365325132b3875386b873b8636532b3875386b873b863b372b2767683728372638632653281322130
private theorem box12112_19_gram741_checked : box12112_19_gram741.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram739_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram741_run (by decide +kernel)

def box12112_19_gram739 : Tree 12 := .split 3 0x428576838652 2 3 (72341852554399) box12112_19_gram740 box12112_19_gram741
private theorem box12112_19_gram739_checked : box12112_19_gram739.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram739_run box12112_19_gram739_left_eq box12112_19_gram739_right_eq box12112_19_gram740_checked box12112_19_gram741_checked

def box12112_19_gram721 : Tree 12 := .split 4 0x5120506365326032 2 8 (-92719166090921) box12112_19_gram722 box12112_19_gram739
private theorem box12112_19_gram721_checked : box12112_19_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram720_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram721_run box12112_19_gram721_left_eq box12112_19_gram721_right_eq box12112_19_gram722_checked box12112_19_gram739_checked

private def box12112_19_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram720_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032))).map Grid.toRows)
private def box12112_19_gram742_run0 : Option (Grid 12) := box12112_19_gram742_run0Rows.map Grid.ofRows
private theorem box12112_19_gram742_run0_eq : (box12112_19_gram720_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032)) = box12112_19_gram742_run0 := by decide +kernel

private theorem box12112_19_gram742_run : box12112_19_gram720_right.bind (run row12112Orientation.signs 6 0x726351207683506365326032) = box12112_19_gram742_run0 :=
  box12112_19_gram742_run0_eq

private def box12112_19_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram742_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram742_left : Option (Grid 12) := box12112_19_gram742_leftRows.map Grid.ofRows
private theorem box12112_19_gram742_left_eq : splitChild? row12112Orientation.signs box12112_19_gram742_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram742_left := by decide +kernel

private def box12112_19_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram742_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram742_right : Option (Grid 12) := box12112_19_gram742_rightRows.map Grid.ofRows
private theorem box12112_19_gram742_right_eq : splitChild? row12112Orientation.signs box12112_19_gram742_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram742_right := by decide +kernel

private theorem box12112_19_gram743_run : box12112_19_gram742_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram742_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram742_left

private def box12112_19_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram742_left 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram743_left : Option (Grid 12) := box12112_19_gram743_leftRows.map Grid.ofRows
private theorem box12112_19_gram743_left_eq : splitChild? row12112Orientation.signs box12112_19_gram742_left 0 0 2 3 (72341852554399) false = box12112_19_gram743_left := by decide +kernel

private def box12112_19_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram742_left 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram743_right : Option (Grid 12) := box12112_19_gram743_rightRows.map Grid.ofRows
private theorem box12112_19_gram743_right_eq : splitChild? row12112Orientation.signs box12112_19_gram742_left 0 0 2 3 (72341852554399) true = box12112_19_gram743_right := by decide +kernel

private def box12112_19_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram743_left.bind (run row12112Orientation.signs 32 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132a2b8549695865386a8b5a265b873b863b563b263b3726532a194b263b37291625386928672838632813272857563b2637263b162865281526532613251322130))).map Grid.toRows)
private def box12112_19_gram744_run0 : Option (Grid 12) := box12112_19_gram744_run0Rows.map Grid.ofRows
private theorem box12112_19_gram744_run0_eq : (box12112_19_gram743_left.bind (run row12112Orientation.signs 32 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132a2b8549695865386a8b5a265b873b863b563b263b3726532a194b263b37291625386928672838632813272857563b2637263b162865281526532613251322130)) = box12112_19_gram744_run0 := by decide +kernel

private def box12112_19_gram744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram744_run0.bind (run row12112Orientation.signs 15 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132))).map Grid.toRows)
private def box12112_19_gram744_run32 : Option (Grid 12) := box12112_19_gram744_run32Rows.map Grid.ofRows
private theorem box12112_19_gram744_run32_eq : (box12112_19_gram744_run0.bind (run row12112Orientation.signs 15 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132)) = box12112_19_gram744_run32 := by decide +kernel

private theorem box12112_19_gram744_run : box12112_19_gram743_left.bind (run row12112Orientation.signs 47 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132a2b8549695865386a8b5a265b873b863b563b263b3726532a194b263b37291625386928672838632813272857563b2637263b162865281526532613251322130) = box12112_19_gram744_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132a2b8549695865386a8b5a265b873b863b563b263b3726532a194b263b37291625386928672838632813272857563b2637263b162865281526532613251322130 box12112_19_gram744_run0_eq (box12112_19_gram744_run32_eq)

def box12112_19_gram744 : Tree 12 := .close 47 0x864184314321429642b16451425151bab1a5b563b372a1526532b1325132a2b8549695865386a8b5a265b873b863b563b263b3726532a194b263b37291625386928672838632813272857563b2637263b162865281526532613251322130
private theorem box12112_19_gram744_checked : box12112_19_gram744.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram743_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram744_run (by decide +kernel)

private def box12112_19_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram743_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130))).map Grid.toRows)
private def box12112_19_gram745_run0 : Option (Grid 12) := box12112_19_gram745_run0Rows.map Grid.ofRows
private theorem box12112_19_gram745_run0_eq : (box12112_19_gram743_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130)) = box12112_19_gram745_run0 := by decide +kernel

private theorem box12112_19_gram745_run : box12112_19_gram743_right.bind (run row12112Orientation.signs 6 0x91639362b162613292712130) = box12112_19_gram745_run0 :=
  box12112_19_gram745_run0_eq

private def box12112_19_gram745_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram745_run0 0 0 3 6 (52854312531021) false).map Grid.toRows)
private def box12112_19_gram745_left : Option (Grid 12) := box12112_19_gram745_leftRows.map Grid.ofRows
private theorem box12112_19_gram745_left_eq : splitChild? row12112Orientation.signs box12112_19_gram745_run0 0 0 3 6 (52854312531021) false = box12112_19_gram745_left := by decide +kernel

private def box12112_19_gram745_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram745_run0 0 0 3 6 (52854312531021) true).map Grid.toRows)
private def box12112_19_gram745_right : Option (Grid 12) := box12112_19_gram745_rightRows.map Grid.ofRows
private theorem box12112_19_gram745_right_eq : splitChild? row12112Orientation.signs box12112_19_gram745_run0 0 0 3 6 (52854312531021) true = box12112_19_gram745_right := by decide +kernel

private def box12112_19_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram745_left.bind (run row12112Orientation.signs 5 0x75637263768365326132))).map Grid.toRows)
private def box12112_19_gram746_run0 : Option (Grid 12) := box12112_19_gram746_run0Rows.map Grid.ofRows
private theorem box12112_19_gram746_run0_eq : (box12112_19_gram745_left.bind (run row12112Orientation.signs 5 0x75637263768365326132)) = box12112_19_gram746_run0 := by decide +kernel

private theorem box12112_19_gram746_run : box12112_19_gram745_left.bind (run row12112Orientation.signs 5 0x75637263768365326132) = box12112_19_gram746_run0 :=
  box12112_19_gram746_run0_eq

private def box12112_19_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram746_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram746_left : Option (Grid 12) := box12112_19_gram746_leftRows.map Grid.ofRows
private theorem box12112_19_gram746_left_eq : splitChild? row12112Orientation.signs box12112_19_gram746_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram746_left := by decide +kernel

private def box12112_19_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram746_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram746_right : Option (Grid 12) := box12112_19_gram746_rightRows.map Grid.ofRows
private theorem box12112_19_gram746_right_eq : splitChild? row12112Orientation.signs box12112_19_gram746_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram746_right := by decide +kernel

private def box12112_19_gram747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram746_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_19_gram747_run0 : Option (Grid 12) := box12112_19_gram747_run0Rows.map Grid.ofRows
private theorem box12112_19_gram747_run0_eq : (box12112_19_gram746_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_19_gram747_run0 := by decide +kernel

private theorem box12112_19_gram747_run : box12112_19_gram746_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_19_gram747_run0 :=
  box12112_19_gram747_run0_eq

private def box12112_19_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram747_run0 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram747_left : Option (Grid 12) := box12112_19_gram747_leftRows.map Grid.ofRows
private theorem box12112_19_gram747_left_eq : splitChild? row12112Orientation.signs box12112_19_gram747_run0 0 0 2 3 (80421941243337) false = box12112_19_gram747_left := by decide +kernel

private def box12112_19_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram747_run0 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram747_right : Option (Grid 12) := box12112_19_gram747_rightRows.map Grid.ofRows
private theorem box12112_19_gram747_right_eq : splitChild? row12112Orientation.signs box12112_19_gram747_run0 0 0 2 3 (80421941243337) true = box12112_19_gram747_right := by decide +kernel

private def box12112_19_gram748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram747_left.bind (run row12112Orientation.signs 16 0x71b6b1a5b563b372b1727632653271325132a1947283b2635382916261322130))).map Grid.toRows)
private def box12112_19_gram748_run0 : Option (Grid 12) := box12112_19_gram748_run0Rows.map Grid.ofRows
private theorem box12112_19_gram748_run0_eq : (box12112_19_gram747_left.bind (run row12112Orientation.signs 16 0x71b6b1a5b563b372b1727632653271325132a1947283b2635382916261322130)) = box12112_19_gram748_run0 := by decide +kernel

private theorem box12112_19_gram748_run : box12112_19_gram747_left.bind (run row12112Orientation.signs 16 0x71b6b1a5b563b372b1727632653271325132a1947283b2635382916261322130) = box12112_19_gram748_run0 :=
  box12112_19_gram748_run0_eq

def box12112_19_gram748 : Tree 12 := .close 16 0x71b6b1a5b563b372b1727632653271325132a1947283b2635382916261322130
private theorem box12112_19_gram748_checked : box12112_19_gram748.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram747_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram748_run (by decide +kernel)

private def box12112_19_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram747_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130))).map Grid.toRows)
private def box12112_19_gram749_run0 : Option (Grid 12) := box12112_19_gram749_run0Rows.map Grid.ofRows
private theorem box12112_19_gram749_run0_eq : (box12112_19_gram747_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130)) = box12112_19_gram749_run0 := by decide +kernel

private theorem box12112_19_gram749_run : box12112_19_gram747_right.bind (run row12112Orientation.signs 13 0x6194643040314321439142109183425393628132603292712130) = box12112_19_gram749_run0 :=
  box12112_19_gram749_run0_eq

def box12112_19_gram749 : Tree 12 := .close 13 0x6194643040314321439142109183425393628132603292712130
private theorem box12112_19_gram749_checked : box12112_19_gram749.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram747_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram749_run (by decide +kernel)

def box12112_19_gram747 : Tree 12 := .split 1 0x7285 2 3 (80421941243337) box12112_19_gram748 box12112_19_gram749
private theorem box12112_19_gram747_checked : box12112_19_gram747.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram746_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram747_run box12112_19_gram747_left_eq box12112_19_gram747_right_eq box12112_19_gram748_checked box12112_19_gram749_checked

private def box12112_19_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram746_right.bind (run row12112Orientation.signs 32 0xb1a551a4a1949182a1528152a2b1546151bab1a5b563b263a182b372b172a251a8b5a194b873b863b563b26391825182b3726532813271325386b276768372838163863265325132728553828652))).map Grid.toRows)
private def box12112_19_gram750_run0 : Option (Grid 12) := box12112_19_gram750_run0Rows.map Grid.ofRows
private theorem box12112_19_gram750_run0_eq : (box12112_19_gram746_right.bind (run row12112Orientation.signs 32 0xb1a551a4a1949182a1528152a2b1546151bab1a5b563b263a182b372b172a251a8b5a194b873b863b563b26391825182b3726532813271325386b276768372838163863265325132728553828652)) = box12112_19_gram750_run0 := by decide +kernel

private def box12112_19_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram750_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a1949182a1528152a2b1))).map Grid.toRows)
private def box12112_19_gram750_run32 : Option (Grid 12) := box12112_19_gram750_run32Rows.map Grid.ofRows
private theorem box12112_19_gram750_run32_eq : (box12112_19_gram750_run0.bind (run row12112Orientation.signs 7 0xb1a551a4a1949182a1528152a2b1)) = box12112_19_gram750_run32 := by decide +kernel

private theorem box12112_19_gram750_run : box12112_19_gram746_right.bind (run row12112Orientation.signs 39 0xb1a551a4a1949182a1528152a2b1546151bab1a5b563b263a182b372b172a251a8b5a194b873b863b563b26391825182b3726532813271325386b276768372838163863265325132728553828652) = box12112_19_gram750_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a551a4a1949182a1528152a2b1546151bab1a5b563b263a182b372b172a251a8b5a194b873b863b563b26391825182b3726532813271325386b276768372838163863265325132728553828652 box12112_19_gram750_run0_eq (box12112_19_gram750_run32_eq)

def box12112_19_gram750 : Tree 12 := .close 39 0xb1a551a4a1949182a1528152a2b1546151bab1a5b563b263a182b372b172a251a8b5a194b873b863b563b26391825182b3726532813271325386b276768372838163863265325132728553828652
private theorem box12112_19_gram750_checked : box12112_19_gram750.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram746_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram750_run (by decide +kernel)

def box12112_19_gram746 : Tree 12 := .split 5 0x75637263768365326132 2 8 (-104195473702613) box12112_19_gram747 box12112_19_gram750
private theorem box12112_19_gram746_checked : box12112_19_gram746.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram745_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram746_run box12112_19_gram746_left_eq box12112_19_gram746_right_eq box12112_19_gram747_checked box12112_19_gram750_checked

private def box12112_19_gram751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram745_right.bind (run row12112Orientation.signs 8 0x72857563a1947683b263726391626132))).map Grid.toRows)
private def box12112_19_gram751_run0 : Option (Grid 12) := box12112_19_gram751_run0Rows.map Grid.ofRows
private theorem box12112_19_gram751_run0_eq : (box12112_19_gram745_right.bind (run row12112Orientation.signs 8 0x72857563a1947683b263726391626132)) = box12112_19_gram751_run0 := by decide +kernel

private theorem box12112_19_gram751_run : box12112_19_gram745_right.bind (run row12112Orientation.signs 8 0x72857563a1947683b263726391626132) = box12112_19_gram751_run0 :=
  box12112_19_gram751_run0_eq

private def box12112_19_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram751_run0 0 0 2 8 (-104195473702613) false).map Grid.toRows)
private def box12112_19_gram751_left : Option (Grid 12) := box12112_19_gram751_leftRows.map Grid.ofRows
private theorem box12112_19_gram751_left_eq : splitChild? row12112Orientation.signs box12112_19_gram751_run0 0 0 2 8 (-104195473702613) false = box12112_19_gram751_left := by decide +kernel

private def box12112_19_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram751_run0 0 0 2 8 (-104195473702613) true).map Grid.toRows)
private def box12112_19_gram751_right : Option (Grid 12) := box12112_19_gram751_rightRows.map Grid.ofRows
private theorem box12112_19_gram751_right_eq : splitChild? row12112Orientation.signs box12112_19_gram751_run0 0 0 2 8 (-104195473702613) true = box12112_19_gram751_right := by decide +kernel

private theorem box12112_19_gram752_run : box12112_19_gram751_left.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram751_left :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram751_left

private def box12112_19_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram751_left 0 0 2 3 (80421941243337) false).map Grid.toRows)
private def box12112_19_gram752_left : Option (Grid 12) := box12112_19_gram752_leftRows.map Grid.ofRows
private theorem box12112_19_gram752_left_eq : splitChild? row12112Orientation.signs box12112_19_gram751_left 0 0 2 3 (80421941243337) false = box12112_19_gram752_left := by decide +kernel

private def box12112_19_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram751_left 0 0 2 3 (80421941243337) true).map Grid.toRows)
private def box12112_19_gram752_right : Option (Grid 12) := box12112_19_gram752_rightRows.map Grid.ofRows
private theorem box12112_19_gram752_right_eq : splitChild? row12112Orientation.signs box12112_19_gram751_left 0 0 2 3 (80421941243337) true = box12112_19_gram752_right := by decide +kernel

private def box12112_19_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram752_left.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132a1947283b263538291628152613251329271))).map Grid.toRows)
private def box12112_19_gram753_run0 : Option (Grid 12) := box12112_19_gram753_run0Rows.map Grid.ofRows
private theorem box12112_19_gram753_run0_eq : (box12112_19_gram752_left.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132a1947283b263538291628152613251329271)) = box12112_19_gram753_run0 := by decide +kernel

private theorem box12112_19_gram753_run : box12112_19_gram752_left.bind (run row12112Orientation.signs 17 0xb1a5b5635182b372b172653281327132a1947283b263538291628152613251329271) = box12112_19_gram753_run0 :=
  box12112_19_gram753_run0_eq

def box12112_19_gram753 : Tree 12 := .close 17 0xb1a5b5635182b372b172653281327132a1947283b263538291628152613251329271
private theorem box12112_19_gram753_checked : box12112_19_gram753.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram752_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram753_run (by decide +kernel)

private def box12112_19_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram752_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130))).map Grid.toRows)
private def box12112_19_gram754_run0 : Option (Grid 12) := box12112_19_gram754_run0Rows.map Grid.ofRows
private theorem box12112_19_gram754_run0_eq : (box12112_19_gram752_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130)) = box12112_19_gram754_run0 := by decide +kernel

private theorem box12112_19_gram754_run : box12112_19_gram752_right.bind (run row12112Orientation.signs 12 0x619464304031432142534391421093629162613260322130) = box12112_19_gram754_run0 :=
  box12112_19_gram754_run0_eq

def box12112_19_gram754 : Tree 12 := .close 12 0x619464304031432142534391421093629162613260322130
private theorem box12112_19_gram754_checked : box12112_19_gram754.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram752_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram754_run (by decide +kernel)

def box12112_19_gram752 : Tree 12 := .split 0 0x0 2 3 (80421941243337) box12112_19_gram753 box12112_19_gram754
private theorem box12112_19_gram752_checked : box12112_19_gram752.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram751_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram752_run box12112_19_gram752_left_eq box12112_19_gram752_right_eq box12112_19_gram753_checked box12112_19_gram754_checked

private def box12112_19_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram751_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b2635182b372b17265328132b2636582b37281527132513272835382))).map Grid.toRows)
private def box12112_19_gram755_run0 : Option (Grid 12) := box12112_19_gram755_run0Rows.map Grid.ofRows
private theorem box12112_19_gram755_run0_eq : (box12112_19_gram751_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b2635182b372b17265328132b2636582b37281527132513272835382)) = box12112_19_gram755_run0 := by decide +kernel

private theorem box12112_19_gram755_run : box12112_19_gram751_right.bind (run row12112Orientation.signs 17 0x21b7b1a5b563b2635182b372b17265328132b2636582b37281527132513272835382) = box12112_19_gram755_run0 :=
  box12112_19_gram755_run0_eq

def box12112_19_gram755 : Tree 12 := .close 17 0x21b7b1a5b563b2635182b372b17265328132b2636582b37281527132513272835382
private theorem box12112_19_gram755_checked : box12112_19_gram755.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram751_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram755_run (by decide +kernel)

def box12112_19_gram751 : Tree 12 := .split 8 0x72857563a1947683b263726391626132 2 8 (-104195473702613) box12112_19_gram752 box12112_19_gram755
private theorem box12112_19_gram751_checked : box12112_19_gram751.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram745_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram751_run box12112_19_gram751_left_eq box12112_19_gram751_right_eq box12112_19_gram752_checked box12112_19_gram755_checked

def box12112_19_gram745 : Tree 12 := .split 6 0x91639362b162613292712130 3 6 (52854312531021) box12112_19_gram746 box12112_19_gram751
private theorem box12112_19_gram745_checked : box12112_19_gram745.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram743_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram745_run box12112_19_gram745_left_eq box12112_19_gram745_right_eq box12112_19_gram746_checked box12112_19_gram751_checked

def box12112_19_gram743 : Tree 12 := .split 0 0x0 2 3 (72341852554399) box12112_19_gram744 box12112_19_gram745
private theorem box12112_19_gram743_checked : box12112_19_gram743.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram742_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram743_run box12112_19_gram743_left_eq box12112_19_gram743_right_eq box12112_19_gram744_checked box12112_19_gram745_checked

private def box12112_19_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram742_right.bind (run row12112Orientation.signs 2 0x42858652))).map Grid.toRows)
private def box12112_19_gram756_run0 : Option (Grid 12) := box12112_19_gram756_run0Rows.map Grid.ofRows
private theorem box12112_19_gram756_run0_eq : (box12112_19_gram742_right.bind (run row12112Orientation.signs 2 0x42858652)) = box12112_19_gram756_run0 := by decide +kernel

private theorem box12112_19_gram756_run : box12112_19_gram742_right.bind (run row12112Orientation.signs 2 0x42858652) = box12112_19_gram756_run0 :=
  box12112_19_gram756_run0_eq

private def box12112_19_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram756_run0 0 0 2 3 (72341852554399) false).map Grid.toRows)
private def box12112_19_gram756_left : Option (Grid 12) := box12112_19_gram756_leftRows.map Grid.ofRows
private theorem box12112_19_gram756_left_eq : splitChild? row12112Orientation.signs box12112_19_gram756_run0 0 0 2 3 (72341852554399) false = box12112_19_gram756_left := by decide +kernel

private def box12112_19_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram756_run0 0 0 2 3 (72341852554399) true).map Grid.toRows)
private def box12112_19_gram756_right : Option (Grid 12) := box12112_19_gram756_rightRows.map Grid.ofRows
private theorem box12112_19_gram756_right_eq : splitChild? row12112Orientation.signs box12112_19_gram756_run0 0 0 2 3 (72341852554399) true = box12112_19_gram756_right := by decide +kernel

private def box12112_19_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram756_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_19_gram757_run0 : Option (Grid 12) := box12112_19_gram757_run0Rows.map Grid.ofRows
private theorem box12112_19_gram757_run0_eq : (box12112_19_gram756_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_19_gram757_run0 := by decide +kernel

private theorem box12112_19_gram757_run : box12112_19_gram756_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_19_gram757_run0 :=
  box12112_19_gram757_run0_eq

def box12112_19_gram757 : Tree 12 := .close 1 0x8632
private theorem box12112_19_gram757_checked : box12112_19_gram757.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram756_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram757_run (by decide +kernel)

private def box12112_19_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram756_right.bind (run row12112Orientation.signs 19 0x8142813242818461425121305496958632865186846565826382618286328132613251322130))).map Grid.toRows)
private def box12112_19_gram758_run0 : Option (Grid 12) := box12112_19_gram758_run0Rows.map Grid.ofRows
private theorem box12112_19_gram758_run0_eq : (box12112_19_gram756_right.bind (run row12112Orientation.signs 19 0x8142813242818461425121305496958632865186846565826382618286328132613251322130)) = box12112_19_gram758_run0 := by decide +kernel

private theorem box12112_19_gram758_run : box12112_19_gram756_right.bind (run row12112Orientation.signs 19 0x8142813242818461425121305496958632865186846565826382618286328132613251322130) = box12112_19_gram758_run0 :=
  box12112_19_gram758_run0_eq

def box12112_19_gram758 : Tree 12 := .close 19 0x8142813242818461425121305496958632865186846565826382618286328132613251322130
private theorem box12112_19_gram758_checked : box12112_19_gram758.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram756_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram758_run (by decide +kernel)

def box12112_19_gram756 : Tree 12 := .split 2 0x42858652 2 3 (72341852554399) box12112_19_gram757 box12112_19_gram758
private theorem box12112_19_gram756_checked : box12112_19_gram756.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram742_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram756_run box12112_19_gram756_left_eq box12112_19_gram756_right_eq box12112_19_gram757_checked box12112_19_gram758_checked

def box12112_19_gram742 : Tree 12 := .split 6 0x726351207683506365326032 2 8 (-92719166090921) box12112_19_gram743 box12112_19_gram756
private theorem box12112_19_gram742_checked : box12112_19_gram742.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram720_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram742_run box12112_19_gram742_left_eq box12112_19_gram742_right_eq box12112_19_gram743_checked box12112_19_gram756_checked

def box12112_19_gram720 : Tree 12 := .split 0 0x0 3 6 (40959856402035) box12112_19_gram721 box12112_19_gram742
private theorem box12112_19_gram720_checked : box12112_19_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram716_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram720_run box12112_19_gram720_left_eq box12112_19_gram720_right_eq box12112_19_gram721_checked box12112_19_gram742_checked

def box12112_19_gram716 : Tree 12 := .split 0 0x0 2 3 (56181675176522) box12112_19_gram717 box12112_19_gram720
private theorem box12112_19_gram716_checked : box12112_19_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram715_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram716_run box12112_19_gram716_left_eq box12112_19_gram716_right_eq box12112_19_gram717_checked box12112_19_gram720_checked

private def box12112_19_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram715_right.bind (run row12112Orientation.signs 2 0x65828632))).map Grid.toRows)
private def box12112_19_gram759_run0 : Option (Grid 12) := box12112_19_gram759_run0Rows.map Grid.ofRows
private theorem box12112_19_gram759_run0_eq : (box12112_19_gram715_right.bind (run row12112Orientation.signs 2 0x65828632)) = box12112_19_gram759_run0 := by decide +kernel

private theorem box12112_19_gram759_run : box12112_19_gram715_right.bind (run row12112Orientation.signs 2 0x65828632) = box12112_19_gram759_run0 :=
  box12112_19_gram759_run0_eq

private def box12112_19_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram759_run0 0 0 2 3 (56181675176522) false).map Grid.toRows)
private def box12112_19_gram759_left : Option (Grid 12) := box12112_19_gram759_leftRows.map Grid.ofRows
private theorem box12112_19_gram759_left_eq : splitChild? row12112Orientation.signs box12112_19_gram759_run0 0 0 2 3 (56181675176522) false = box12112_19_gram759_left := by decide +kernel

private def box12112_19_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram759_run0 0 0 2 3 (56181675176522) true).map Grid.toRows)
private def box12112_19_gram759_right : Option (Grid 12) := box12112_19_gram759_rightRows.map Grid.ofRows
private theorem box12112_19_gram759_right_eq : splitChild? row12112Orientation.signs box12112_19_gram759_run0 0 0 2 3 (56181675176522) true = box12112_19_gram759_right := by decide +kernel

private def box12112_19_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram759_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_19_gram760_run0 : Option (Grid 12) := box12112_19_gram760_run0Rows.map Grid.ofRows
private theorem box12112_19_gram760_run0_eq : (box12112_19_gram759_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_19_gram760_run0 := by decide +kernel

private theorem box12112_19_gram760_run : box12112_19_gram759_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_19_gram760_run0 :=
  box12112_19_gram760_run0_eq

def box12112_19_gram760 : Tree 12 := .close 1 0x6532
private theorem box12112_19_gram760_checked : box12112_19_gram760.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram759_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram760_run (by decide +kernel)

private def box12112_19_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram759_right.bind (run row12112Orientation.signs 3 0x836286526532))).map Grid.toRows)
private def box12112_19_gram761_run0 : Option (Grid 12) := box12112_19_gram761_run0Rows.map Grid.ofRows
private theorem box12112_19_gram761_run0_eq : (box12112_19_gram759_right.bind (run row12112Orientation.signs 3 0x836286526532)) = box12112_19_gram761_run0 := by decide +kernel

private theorem box12112_19_gram761_run : box12112_19_gram759_right.bind (run row12112Orientation.signs 3 0x836286526532) = box12112_19_gram761_run0 :=
  box12112_19_gram761_run0_eq

def box12112_19_gram761 : Tree 12 := .close 3 0x836286526532
private theorem box12112_19_gram761_checked : box12112_19_gram761.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram759_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram761_run (by decide +kernel)

def box12112_19_gram759 : Tree 12 := .split 2 0x65828632 2 3 (56181675176522) box12112_19_gram760 box12112_19_gram761
private theorem box12112_19_gram759_checked : box12112_19_gram759.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram715_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram759_run box12112_19_gram759_left_eq box12112_19_gram759_right_eq box12112_19_gram760_checked box12112_19_gram761_checked

def box12112_19_gram715 : Tree 12 := .split 2 0x61306032 2 8 (-69766550867537) box12112_19_gram716 box12112_19_gram759
theorem box12112_19_gram715_checked : box12112_19_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram715_run box12112_19_gram715_left_eq box12112_19_gram715_right_eq box12112_19_gram716_checked box12112_19_gram759_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
