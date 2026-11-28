module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram659_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132))).map Grid.toRows)
private def box12112_25_gram695_run0 : Option (Grid 12) := box12112_25_gram695_run0Rows.map Grid.ofRows
private theorem box12112_25_gram695_run0_eq : (box12112_25_gram659_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132)) = box12112_25_gram695_run0 := by decide +kernel

private theorem box12112_25_gram695_run : box12112_25_gram659_right.bind (run row12112Orientation.signs 7 0x7563726376835163516265326132) = box12112_25_gram695_run0 :=
  box12112_25_gram695_run0_eq

private def box12112_25_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram695_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram695_left : Option (Grid 12) := box12112_25_gram695_leftRows.map Grid.ofRows
private theorem box12112_25_gram695_left_eq : splitChild? row12112Orientation.signs box12112_25_gram695_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram695_left := by decide +kernel

private def box12112_25_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram695_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram695_right : Option (Grid 12) := box12112_25_gram695_rightRows.map Grid.ofRows
private theorem box12112_25_gram695_right_eq : splitChild? row12112Orientation.signs box12112_25_gram695_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram695_right := by decide +kernel

private def box12112_25_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram695_left.bind (run row12112Orientation.signs 1 0xb173))).map Grid.toRows)
private def box12112_25_gram696_run0 : Option (Grid 12) := box12112_25_gram696_run0Rows.map Grid.ofRows
private theorem box12112_25_gram696_run0_eq : (box12112_25_gram695_left.bind (run row12112Orientation.signs 1 0xb173)) = box12112_25_gram696_run0 := by decide +kernel

private theorem box12112_25_gram696_run : box12112_25_gram695_left.bind (run row12112Orientation.signs 1 0xb173) = box12112_25_gram696_run0 :=
  box12112_25_gram696_run0_eq

private def box12112_25_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram696_run0 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram696_left : Option (Grid 12) := box12112_25_gram696_leftRows.map Grid.ofRows
private theorem box12112_25_gram696_left_eq : splitChild? row12112Orientation.signs box12112_25_gram696_run0 0 0 2 3 (39795909543796) false = box12112_25_gram696_left := by decide +kernel

private def box12112_25_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram696_run0 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram696_right : Option (Grid 12) := box12112_25_gram696_rightRows.map Grid.ofRows
private theorem box12112_25_gram696_right_eq : splitChild? row12112Orientation.signs box12112_25_gram696_run0 0 0 2 3 (39795909543796) true = box12112_25_gram696_right := by decide +kernel

private def box12112_25_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram696_left.bind (run row12112Orientation.signs 7 0x7285b26375324210728572832130))).map Grid.toRows)
private def box12112_25_gram697_run0 : Option (Grid 12) := box12112_25_gram697_run0Rows.map Grid.ofRows
private theorem box12112_25_gram697_run0_eq : (box12112_25_gram696_left.bind (run row12112Orientation.signs 7 0x7285b26375324210728572832130)) = box12112_25_gram697_run0 := by decide +kernel

private theorem box12112_25_gram697_run : box12112_25_gram696_left.bind (run row12112Orientation.signs 7 0x7285b26375324210728572832130) = box12112_25_gram697_run0 :=
  box12112_25_gram697_run0_eq

private def box12112_25_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram697_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram697_left : Option (Grid 12) := box12112_25_gram697_leftRows.map Grid.ofRows
private theorem box12112_25_gram697_left_eq : splitChild? row12112Orientation.signs box12112_25_gram697_run0 0 0 3 6 (55104310989342) false = box12112_25_gram697_left := by decide +kernel

private def box12112_25_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram697_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram697_right : Option (Grid 12) := box12112_25_gram697_rightRows.map Grid.ofRows
private theorem box12112_25_gram697_right_eq : splitChild? row12112Orientation.signs box12112_25_gram697_run0 0 0 3 6 (55104310989342) true = box12112_25_gram697_right := by decide +kernel

private def box12112_25_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram697_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37265326132))).map Grid.toRows)
private def box12112_25_gram698_run0 : Option (Grid 12) := box12112_25_gram698_run0Rows.map Grid.ofRows
private theorem box12112_25_gram698_run0_eq : (box12112_25_gram697_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37265326132)) = box12112_25_gram698_run0 := by decide +kernel

private theorem box12112_25_gram698_run : box12112_25_gram697_left.bind (run row12112Orientation.signs 6 0xb263b372b263b37265326132) = box12112_25_gram698_run0 :=
  box12112_25_gram698_run0_eq

private def box12112_25_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram698_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram698_left : Option (Grid 12) := box12112_25_gram698_leftRows.map Grid.ofRows
private theorem box12112_25_gram698_left_eq : splitChild? row12112Orientation.signs box12112_25_gram698_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram698_left := by decide +kernel

private def box12112_25_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram698_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram698_right : Option (Grid 12) := box12112_25_gram698_rightRows.map Grid.ofRows
private theorem box12112_25_gram698_right_eq : splitChild? row12112Orientation.signs box12112_25_gram698_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram698_right := by decide +kernel

private def box12112_25_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram698_left.bind (run row12112Orientation.signs 13 0xb37272858673a6b2b263b3727632753272857532a28572835082))).map Grid.toRows)
private def box12112_25_gram699_run0 : Option (Grid 12) := box12112_25_gram699_run0Rows.map Grid.ofRows
private theorem box12112_25_gram699_run0_eq : (box12112_25_gram698_left.bind (run row12112Orientation.signs 13 0xb37272858673a6b2b263b3727632753272857532a28572835082)) = box12112_25_gram699_run0 := by decide +kernel

private theorem box12112_25_gram699_run : box12112_25_gram698_left.bind (run row12112Orientation.signs 13 0xb37272858673a6b2b263b3727632753272857532a28572835082) = box12112_25_gram699_run0 :=
  box12112_25_gram699_run0_eq

private def box12112_25_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram699_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram699_left : Option (Grid 12) := box12112_25_gram699_leftRows.map Grid.ofRows
private theorem box12112_25_gram699_left_eq : splitChild? row12112Orientation.signs box12112_25_gram699_run0 0 0 2 3 (33465446947437) false = box12112_25_gram699_left := by decide +kernel

private def box12112_25_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram699_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram699_right : Option (Grid 12) := box12112_25_gram699_rightRows.map Grid.ofRows
private theorem box12112_25_gram699_right_eq : splitChild? row12112Orientation.signs box12112_25_gram699_run0 0 0 2 3 (33465446947437) true = box12112_25_gram699_right := by decide +kernel

private def box12112_25_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram699_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b5a154b56343b2b372b5324251405154bab263b372b362b4324251421054baa3b6b563b2635163b372653251322130))).map Grid.toRows)
private def box12112_25_gram700_run0 : Option (Grid 12) := box12112_25_gram700_run0Rows.map Grid.ofRows
private theorem box12112_25_gram700_run0_eq : (box12112_25_gram699_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b5a154b56343b2b372b5324251405154bab263b372b362b4324251421054baa3b6b563b2635163b372653251322130)) = box12112_25_gram700_run0 := by decide +kernel

private theorem box12112_25_gram700_run : box12112_25_gram699_left.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a34142314310a3b5a154b56343b2b372b5324251405154bab263b372b362b4324251421054baa3b6b563b2635163b372653251322130) = box12112_25_gram700_run0 :=
  box12112_25_gram700_run0_eq

def box12112_25_gram700 : Tree 12 := .close 31 0xb1a4b432b132a132a34142314310a3b5a154b56343b2b372b5324251405154bab263b372b362b4324251421054baa3b6b563b2635163b372653251322130
private theorem box12112_25_gram700_checked : box12112_25_gram700.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram699_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram700_run (by decide +kernel)

private def box12112_25_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram699_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b563b372a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b572857283b563b263b0635063b0628062b83275326532513260322130))).map Grid.toRows)
private def box12112_25_gram701_run0 : Option (Grid 12) := box12112_25_gram701_run0Rows.map Grid.ofRows
private theorem box12112_25_gram701_run0_eq : (box12112_25_gram699_right.bind (run row12112Orientation.signs 32 0x51baa1b5b1a4b563b372a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b572857283b563b263b0635063b0628062b83275326532513260322130)) = box12112_25_gram701_run0 := by decide +kernel

private def box12112_25_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram701_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a4b563b372a152b432b132a2b14231a150))).map Grid.toRows)
private def box12112_25_gram701_run32 : Option (Grid 12) := box12112_25_gram701_run32Rows.map Grid.ofRows
private theorem box12112_25_gram701_run32_eq : (box12112_25_gram701_run0.bind (run row12112Orientation.signs 11 0x51baa1b5b1a4b563b372a152b432b132a2b14231a150)) = box12112_25_gram701_run32 := by decide +kernel

private theorem box12112_25_gram701_run : box12112_25_gram699_right.bind (run row12112Orientation.signs 43 0x51baa1b5b1a4b563b372a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b572857283b563b263b0635063b0628062b83275326532513260322130) = box12112_25_gram701_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b5b1a4b563b372a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b572857283b563b263b0635063b0628062b83275326532513260322130 box12112_25_gram701_run0_eq (box12112_25_gram701_run32_eq)

def box12112_25_gram701 : Tree 12 := .close 43 0x51baa1b5b1a4b563b372a152b432b132a2b14231a1504310a0b8a8b5b1a5b563b26343b2b372b132b03242514051a150421054baa0b8a0b6a8b572857283b563b263b0635063b0628062b83275326532513260322130
private theorem box12112_25_gram701_checked : box12112_25_gram701.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram699_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram701_run (by decide +kernel)

def box12112_25_gram699 : Tree 12 := .split 13 0xb37272858673a6b2b263b3727632753272857532a28572835082 2 3 (33465446947437) box12112_25_gram700 box12112_25_gram701
private theorem box12112_25_gram699_checked : box12112_25_gram699.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram698_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram699_run box12112_25_gram699_left_eq box12112_25_gram699_right_eq box12112_25_gram700_checked box12112_25_gram701_checked

private def box12112_25_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram698_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a186a8b5a3b5a6b2b8324031a2b8a8b5b863b563b26343b2b372a3b6429653869286b2638163b3728632a28572838652))).map Grid.toRows)
private def box12112_25_gram702_run0 : Option (Grid 12) := box12112_25_gram702_run0Rows.map Grid.ofRows
private theorem box12112_25_gram702_run0_eq : (box12112_25_gram698_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a186a8b5a3b5a6b2b8324031a2b8a8b5b863b563b26343b2b372a3b6429653869286b2638163b3728632a28572838652)) = box12112_25_gram702_run0 := by decide +kernel

private theorem box12112_25_gram702_run : box12112_25_gram698_right.bind (run row12112Orientation.signs 30 0xb1a4b432b132a132a3414310a186a8b5a3b5a6b2b8324031a2b8a8b5b863b563b26343b2b372a3b6429653869286b2638163b3728632a28572838652) = box12112_25_gram702_run0 :=
  box12112_25_gram702_run0_eq

def box12112_25_gram702 : Tree 12 := .close 30 0xb1a4b432b132a132a3414310a186a8b5a3b5a6b2b8324031a2b8a8b5b863b563b26343b2b372a3b6429653869286b2638163b3728632a28572838652
private theorem box12112_25_gram702_checked : box12112_25_gram702.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram698_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram702_run (by decide +kernel)

def box12112_25_gram698 : Tree 12 := .split 6 0xb263b372b263b37265326132 2 8 (-151885685685653) box12112_25_gram699 box12112_25_gram702
private theorem box12112_25_gram698_checked : box12112_25_gram698.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram697_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram698_run box12112_25_gram698_left_eq box12112_25_gram698_right_eq box12112_25_gram699_checked box12112_25_gram702_checked

private def box12112_25_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram697_right.bind (run row12112Orientation.signs 32 0xb263b372b36272857563b26376b2b372a152a2b8a3b6a8b572b3b873b563b263a6b2b372b36272857563b2637263b372b362728576837563b2635163b372b36265326132))).map Grid.toRows)
private def box12112_25_gram703_run0 : Option (Grid 12) := box12112_25_gram703_run0Rows.map Grid.ofRows
private theorem box12112_25_gram703_run0_eq : (box12112_25_gram697_right.bind (run row12112Orientation.signs 32 0xb263b372b36272857563b26376b2b372a152a2b8a3b6a8b572b3b873b563b263a6b2b372b36272857563b2637263b372b362728576837563b2635163b372b36265326132)) = box12112_25_gram703_run0 := by decide +kernel

private def box12112_25_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram703_run0.bind (run row12112Orientation.signs 2 0xb263b372))).map Grid.toRows)
private def box12112_25_gram703_run32 : Option (Grid 12) := box12112_25_gram703_run32Rows.map Grid.ofRows
private theorem box12112_25_gram703_run32_eq : (box12112_25_gram703_run0.bind (run row12112Orientation.signs 2 0xb263b372)) = box12112_25_gram703_run32 := by decide +kernel

private theorem box12112_25_gram703_run : box12112_25_gram697_right.bind (run row12112Orientation.signs 34 0xb263b372b36272857563b26376b2b372a152a2b8a3b6a8b572b3b873b563b263a6b2b372b36272857563b2637263b372b362728576837563b2635163b372b36265326132) = box12112_25_gram703_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0xb263b372b36272857563b26376b2b372a152a2b8a3b6a8b572b3b873b563b263a6b2b372b36272857563b2637263b372b362728576837563b2635163b372b36265326132 box12112_25_gram703_run0_eq (box12112_25_gram703_run32_eq)

private def box12112_25_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram703_run32 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram703_left : Option (Grid 12) := box12112_25_gram703_leftRows.map Grid.ofRows
private theorem box12112_25_gram703_left_eq : splitChild? row12112Orientation.signs box12112_25_gram703_run32 0 0 2 8 (-151885685685653) false = box12112_25_gram703_left := by decide +kernel

private def box12112_25_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram703_run32 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram703_right : Option (Grid 12) := box12112_25_gram703_rightRows.map Grid.ofRows
private theorem box12112_25_gram703_right_eq : splitChild? row12112Orientation.signs box12112_25_gram703_run32 0 0 2 8 (-151885685685653) true = box12112_25_gram703_right := by decide +kernel

private def box12112_25_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram703_left.bind (run row12112Orientation.signs 29 0xa132a3b8a2b8a8b5a3b5b873b563b372b36272857563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362a285728572b3))).map Grid.toRows)
private def box12112_25_gram704_run0 : Option (Grid 12) := box12112_25_gram704_run0Rows.map Grid.ofRows
private theorem box12112_25_gram704_run0_eq : (box12112_25_gram703_left.bind (run row12112Orientation.signs 29 0xa132a3b8a2b8a8b5a3b5b873b563b372b36272857563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362a285728572b3)) = box12112_25_gram704_run0 := by decide +kernel

private theorem box12112_25_gram704_run : box12112_25_gram703_left.bind (run row12112Orientation.signs 29 0xa132a3b8a2b8a8b5a3b5b873b563b372b36272857563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362a285728572b3) = box12112_25_gram704_run0 :=
  box12112_25_gram704_run0_eq

private def box12112_25_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram704_run0 0 0 2 3 (33465446947437) false).map Grid.toRows)
private def box12112_25_gram704_left : Option (Grid 12) := box12112_25_gram704_leftRows.map Grid.ofRows
private theorem box12112_25_gram704_left_eq : splitChild? row12112Orientation.signs box12112_25_gram704_run0 0 0 2 3 (33465446947437) false = box12112_25_gram704_left := by decide +kernel

private def box12112_25_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram704_run0 0 0 2 3 (33465446947437) true).map Grid.toRows)
private def box12112_25_gram704_right : Option (Grid 12) := box12112_25_gram704_rightRows.map Grid.ofRows
private theorem box12112_25_gram704_right_eq : splitChild? row12112Orientation.signs box12112_25_gram704_run0 0 0 2 3 (33465446947437) true = box12112_25_gram704_right := by decide +kernel

private def box12112_25_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram704_left.bind (run row12112Orientation.signs 8 0x51bab1a5b5636532b132a13251322130))).map Grid.toRows)
private def box12112_25_gram705_run0 : Option (Grid 12) := box12112_25_gram705_run0Rows.map Grid.ofRows
private theorem box12112_25_gram705_run0_eq : (box12112_25_gram704_left.bind (run row12112Orientation.signs 8 0x51bab1a5b5636532b132a13251322130)) = box12112_25_gram705_run0 := by decide +kernel

private theorem box12112_25_gram705_run : box12112_25_gram704_left.bind (run row12112Orientation.signs 8 0x51bab1a5b5636532b132a13251322130) = box12112_25_gram705_run0 :=
  box12112_25_gram705_run0_eq

def box12112_25_gram705 : Tree 12 := .close 8 0x51bab1a5b5636532b132a13251322130
private theorem box12112_25_gram705_checked : box12112_25_gram705.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram704_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram705_run (by decide +kernel)

private def box12112_25_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram704_right.bind (run row12112Orientation.signs 7 0x21baa2b3a253b132a132a3212130))).map Grid.toRows)
private def box12112_25_gram706_run0 : Option (Grid 12) := box12112_25_gram706_run0Rows.map Grid.ofRows
private theorem box12112_25_gram706_run0_eq : (box12112_25_gram704_right.bind (run row12112Orientation.signs 7 0x21baa2b3a253b132a132a3212130)) = box12112_25_gram706_run0 := by decide +kernel

private theorem box12112_25_gram706_run : box12112_25_gram704_right.bind (run row12112Orientation.signs 7 0x21baa2b3a253b132a132a3212130) = box12112_25_gram706_run0 :=
  box12112_25_gram706_run0_eq

def box12112_25_gram706 : Tree 12 := .close 7 0x21baa2b3a253b132a132a3212130
private theorem box12112_25_gram706_checked : box12112_25_gram706.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram704_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram706_run (by decide +kernel)

def box12112_25_gram704 : Tree 12 := .split 29 0xa132a3b8a2b8a8b5a3b5b873b563b372b36272857563b26376b2b372b532a3b8a8b5728572b3b873b5637563b26376b2b372b362a285728572b3 2 3 (33465446947437) box12112_25_gram705 box12112_25_gram706
private theorem box12112_25_gram704_checked : box12112_25_gram704.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram703_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram704_run box12112_25_gram704_left_eq box12112_25_gram704_right_eq box12112_25_gram705_checked box12112_25_gram706_checked

private def box12112_25_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram703_right.bind (run row12112Orientation.signs 26 0x51baa186a865a6b386b3b873b5638163b372a3528632b1325132a3b8a2b8b387a8b586b372b37283b8735382b372b362b832a632))).map Grid.toRows)
private def box12112_25_gram707_run0 : Option (Grid 12) := box12112_25_gram707_run0Rows.map Grid.ofRows
private theorem box12112_25_gram707_run0_eq : (box12112_25_gram703_right.bind (run row12112Orientation.signs 26 0x51baa186a865a6b386b3b873b5638163b372a3528632b1325132a3b8a2b8b387a8b586b372b37283b8735382b372b362b832a632)) = box12112_25_gram707_run0 := by decide +kernel

private theorem box12112_25_gram707_run : box12112_25_gram703_right.bind (run row12112Orientation.signs 26 0x51baa186a865a6b386b3b873b5638163b372a3528632b1325132a3b8a2b8b387a8b586b372b37283b8735382b372b362b832a632) = box12112_25_gram707_run0 :=
  box12112_25_gram707_run0_eq

def box12112_25_gram707 : Tree 12 := .close 26 0x51baa186a865a6b386b3b873b5638163b372a3528632b1325132a3b8a2b8b387a8b586b372b37283b8735382b372b362b832a632
private theorem box12112_25_gram707_checked : box12112_25_gram707.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram703_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram707_run (by decide +kernel)

def box12112_25_gram703 : Tree 12 := .split 34 0xb263b372b36272857563b26376b2b372a152a2b8a3b6a8b572b3b873b563b263a6b2b372b36272857563b2637263b372b362728576837563b2635163b372b36265326132 2 8 (-151885685685653) box12112_25_gram704 box12112_25_gram707
private theorem box12112_25_gram703_checked : box12112_25_gram703.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram697_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram703_run box12112_25_gram703_left_eq box12112_25_gram703_right_eq box12112_25_gram704_checked box12112_25_gram707_checked

def box12112_25_gram697 : Tree 12 := .split 7 0x7285b26375324210728572832130 3 6 (55104310989342) box12112_25_gram698 box12112_25_gram703
private theorem box12112_25_gram697_checked : box12112_25_gram697.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram696_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram697_run box12112_25_gram697_left_eq box12112_25_gram697_right_eq box12112_25_gram698_checked box12112_25_gram703_checked

private def box12112_25_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram696_right.bind (run row12112Orientation.signs 10 0x7532927172857532728575327285728351322130))).map Grid.toRows)
private def box12112_25_gram708_run0 : Option (Grid 12) := box12112_25_gram708_run0Rows.map Grid.ofRows
private theorem box12112_25_gram708_run0_eq : (box12112_25_gram696_right.bind (run row12112Orientation.signs 10 0x7532927172857532728575327285728351322130)) = box12112_25_gram708_run0 := by decide +kernel

private theorem box12112_25_gram708_run : box12112_25_gram696_right.bind (run row12112Orientation.signs 10 0x7532927172857532728575327285728351322130) = box12112_25_gram708_run0 :=
  box12112_25_gram708_run0_eq

private def box12112_25_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram708_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram708_left : Option (Grid 12) := box12112_25_gram708_leftRows.map Grid.ofRows
private theorem box12112_25_gram708_left_eq : splitChild? row12112Orientation.signs box12112_25_gram708_run0 0 0 3 6 (55104310989342) false = box12112_25_gram708_left := by decide +kernel

private def box12112_25_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram708_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram708_right : Option (Grid 12) := box12112_25_gram708_rightRows.map Grid.ofRows
private theorem box12112_25_gram708_right_eq : splitChild? row12112Orientation.signs box12112_25_gram708_run0 0 0 3 6 (55104310989342) true = box12112_25_gram708_right := by decide +kernel

private def box12112_25_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram708_left.bind (run row12112Orientation.signs 14 0xb132b263b372b263b372b263b372b263b372b263b372b26393626132))).map Grid.toRows)
private def box12112_25_gram709_run0 : Option (Grid 12) := box12112_25_gram709_run0Rows.map Grid.ofRows
private theorem box12112_25_gram709_run0_eq : (box12112_25_gram708_left.bind (run row12112Orientation.signs 14 0xb132b263b372b263b372b263b372b263b372b263b372b26393626132)) = box12112_25_gram709_run0 := by decide +kernel

private theorem box12112_25_gram709_run : box12112_25_gram708_left.bind (run row12112Orientation.signs 14 0xb132b263b372b263b372b263b372b263b372b263b372b26393626132) = box12112_25_gram709_run0 :=
  box12112_25_gram709_run0_eq

private def box12112_25_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram709_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram709_left : Option (Grid 12) := box12112_25_gram709_leftRows.map Grid.ofRows
private theorem box12112_25_gram709_left_eq : splitChild? row12112Orientation.signs box12112_25_gram709_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram709_left := by decide +kernel

private def box12112_25_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram709_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram709_right : Option (Grid 12) := box12112_25_gram709_rightRows.map Grid.ofRows
private theorem box12112_25_gram709_right_eq : splitChild? row12112Orientation.signs box12112_25_gram709_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram709_right := by decide +kernel

private def box12112_25_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram709_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532653271329271512072857283918371835382508281528132))).map Grid.toRows)
private def box12112_25_gram710_run0 : Option (Grid 12) := box12112_25_gram710_run0Rows.map Grid.ofRows
private theorem box12112_25_gram710_run0_eq : (box12112_25_gram709_left.bind (run row12112Orientation.signs 32 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532653271329271512072857283918371835382508281528132)) = box12112_25_gram710_run0 := by decide +kernel

private def box12112_25_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram710_run0.bind (run row12112Orientation.signs 6 0x51a4a1b2a152a2b15461a251))).map Grid.toRows)
private def box12112_25_gram710_run32 : Option (Grid 12) := box12112_25_gram710_run32Rows.map Grid.ofRows
private theorem box12112_25_gram710_run32_eq : (box12112_25_gram710_run0.bind (run row12112Orientation.signs 6 0x51a4a1b2a152a2b15461a251)) = box12112_25_gram710_run32 := by decide +kernel

private theorem box12112_25_gram710_run : box12112_25_gram709_left.bind (run row12112Orientation.signs 38 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532653271329271512072857283918371835382508281528132) = box12112_25_gram710_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532653271329271512072857283918371835382508281528132 box12112_25_gram710_run0_eq (box12112_25_gram710_run32_eq)

def box12112_25_gram710 : Tree 12 := .close 38 0x51a4a1b2a152a2b15461a25151bab1a5a1949183b563b3729362a152b132a2b19271b1a57285a1949183b563b263b37293627532653271329271512072857283918371835382508281528132
private theorem box12112_25_gram710_checked : box12112_25_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram710_run (by decide +kernel)

private def box12112_25_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram709_right.bind (run row12112Orientation.signs 4 0x7132b263b3727285))).map Grid.toRows)
private def box12112_25_gram711_run0 : Option (Grid 12) := box12112_25_gram711_run0Rows.map Grid.ofRows
private theorem box12112_25_gram711_run0_eq : (box12112_25_gram709_right.bind (run row12112Orientation.signs 4 0x7132b263b3727285)) = box12112_25_gram711_run0 := by decide +kernel

private theorem box12112_25_gram711_run : box12112_25_gram709_right.bind (run row12112Orientation.signs 4 0x7132b263b3727285) = box12112_25_gram711_run0 :=
  box12112_25_gram711_run0_eq

private def box12112_25_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram711_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram711_left : Option (Grid 12) := box12112_25_gram711_leftRows.map Grid.ofRows
private theorem box12112_25_gram711_left_eq : splitChild? row12112Orientation.signs box12112_25_gram711_run0 0 0 2 3 (46126372140155) false = box12112_25_gram711_left := by decide +kernel

private def box12112_25_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram711_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram711_right : Option (Grid 12) := box12112_25_gram711_rightRows.map Grid.ofRows
private theorem box12112_25_gram711_right_eq : splitChild? row12112Orientation.signs box12112_25_gram711_run0 0 0 2 3 (46126372140155) true = box12112_25_gram711_right := by decide +kernel

private def box12112_25_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram711_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729162613251322130))).map Grid.toRows)
private def box12112_25_gram712_run0 : Option (Grid 12) := box12112_25_gram712_run0Rows.map Grid.ofRows
private theorem box12112_25_gram712_run0_eq : (box12112_25_gram711_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729162613251322130)) = box12112_25_gram712_run0 := by decide +kernel

private theorem box12112_25_gram712_run : box12112_25_gram711_left.bind (run row12112Orientation.signs 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729162613251322130) = box12112_25_gram712_run0 :=
  box12112_25_gram712_run0_eq

def box12112_25_gram712 : Tree 12 := .close 16 0x51bab1a5b563b372a152b132a2b1b1a5a194b563b263b3729162613251322130
private theorem box12112_25_gram712_checked : box12112_25_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram711_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram712_run (by decide +kernel)

private def box12112_25_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram711_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram713_run0 : Option (Grid 12) := box12112_25_gram713_run0Rows.map Grid.ofRows
private theorem box12112_25_gram713_run0_eq : (box12112_25_gram711_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram713_run0 := by decide +kernel

private theorem box12112_25_gram713_run : box12112_25_gram711_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram713_run0 :=
  box12112_25_gram713_run0_eq

def box12112_25_gram713 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram713_checked : box12112_25_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram711_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram713_run (by decide +kernel)

def box12112_25_gram711 : Tree 12 := .split 4 0x7132b263b3727285 2 3 (46126372140155) box12112_25_gram712 box12112_25_gram713
private theorem box12112_25_gram711_checked : box12112_25_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram711_run box12112_25_gram711_left_eq box12112_25_gram711_right_eq box12112_25_gram712_checked box12112_25_gram713_checked

def box12112_25_gram709 : Tree 12 := .split 14 0xb132b263b372b263b372b263b372b263b372b263b372b26393626132 2 8 (-151885685685653) box12112_25_gram710 box12112_25_gram711
private theorem box12112_25_gram709_checked : box12112_25_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram708_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram709_run box12112_25_gram709_left_eq box12112_25_gram709_right_eq box12112_25_gram710_checked box12112_25_gram711_checked

private def box12112_25_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram708_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032))).map Grid.toRows)
private def box12112_25_gram714_run0 : Option (Grid 12) := box12112_25_gram714_run0Rows.map Grid.ofRows
private theorem box12112_25_gram714_run0_eq : (box12112_25_gram708_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032)) = box12112_25_gram714_run0 := by decide +kernel

private theorem box12112_25_gram714_run : box12112_25_gram708_right.bind (run row12112Orientation.signs 6 0xb063b372a052b26350636032) = box12112_25_gram714_run0 :=
  box12112_25_gram714_run0_eq

private def box12112_25_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram714_run0 0 0 2 8 (-151885685685653) false).map Grid.toRows)
private def box12112_25_gram714_left : Option (Grid 12) := box12112_25_gram714_leftRows.map Grid.ofRows
private theorem box12112_25_gram714_left_eq : splitChild? row12112Orientation.signs box12112_25_gram714_run0 0 0 2 8 (-151885685685653) false = box12112_25_gram714_left := by decide +kernel

private def box12112_25_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram714_run0 0 0 2 8 (-151885685685653) true).map Grid.toRows)
private def box12112_25_gram714_right : Option (Grid 12) := box12112_25_gram714_rightRows.map Grid.ofRows
private theorem box12112_25_gram714_right_eq : splitChild? row12112Orientation.signs box12112_25_gram714_run0 0 0 2 8 (-151885685685653) true = box12112_25_gram714_right := by decide +kernel

private def box12112_25_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram714_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b372b832b563b263b372b263b372b263b3728062728586737563b26376326532503272835382b0825082))).map Grid.toRows)
private def box12112_25_gram715_run0 : Option (Grid 12) := box12112_25_gram715_run0Rows.map Grid.ofRows
private theorem box12112_25_gram715_run0_eq : (box12112_25_gram714_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b372b832b563b263b372b263b372b263b3728062728586737563b26376326532503272835382b0825082)) = box12112_25_gram715_run0 := by decide +kernel

private theorem box12112_25_gram715_run : box12112_25_gram714_left.bind (run row12112Orientation.signs 23 0xa0b8a8b5b372b832b563b263b372b263b372b263b3728062728586737563b26376326532503272835382b0825082) = box12112_25_gram715_run0 :=
  box12112_25_gram715_run0_eq

private def box12112_25_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram715_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram715_left : Option (Grid 12) := box12112_25_gram715_leftRows.map Grid.ofRows
private theorem box12112_25_gram715_left_eq : splitChild? row12112Orientation.signs box12112_25_gram715_run0 0 0 2 3 (46126372140155) false = box12112_25_gram715_left := by decide +kernel

private def box12112_25_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram715_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram715_right : Option (Grid 12) := box12112_25_gram715_rightRows.map Grid.ofRows
private theorem box12112_25_gram715_right_eq : splitChild? row12112Orientation.signs box12112_25_gram715_run0 0 0 2 3 (46126372140155) true = box12112_25_gram715_right := by decide +kernel

private def box12112_25_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram715_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130))).map Grid.toRows)
private def box12112_25_gram716_run0 : Option (Grid 12) := box12112_25_gram716_run0Rows.map Grid.ofRows
private theorem box12112_25_gram716_run0_eq : (box12112_25_gram715_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130)) = box12112_25_gram716_run0 := by decide +kernel

private theorem box12112_25_gram716_run : box12112_25_gram715_left.bind (run row12112Orientation.signs 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130) = box12112_25_gram716_run0 :=
  box12112_25_gram716_run0_eq

def box12112_25_gram716 : Tree 12 := .close 14 0x51bab1a5a194b5635382b37291626532b132613251329271a1502130
private theorem box12112_25_gram716_checked : box12112_25_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram715_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram716_run (by decide +kernel)

private def box12112_25_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram715_right.bind (run row12112Orientation.signs 7 0xb1a5a194918351829362b1328132))).map Grid.toRows)
private def box12112_25_gram717_run0 : Option (Grid 12) := box12112_25_gram717_run0Rows.map Grid.ofRows
private theorem box12112_25_gram717_run0_eq : (box12112_25_gram715_right.bind (run row12112Orientation.signs 7 0xb1a5a194918351829362b1328132)) = box12112_25_gram717_run0 := by decide +kernel

private theorem box12112_25_gram717_run : box12112_25_gram715_right.bind (run row12112Orientation.signs 7 0xb1a5a194918351829362b1328132) = box12112_25_gram717_run0 :=
  box12112_25_gram717_run0_eq

def box12112_25_gram717 : Tree 12 := .close 7 0xb1a5a194918351829362b1328132
private theorem box12112_25_gram717_checked : box12112_25_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram717_run (by decide +kernel)

def box12112_25_gram715 : Tree 12 := .split 23 0xa0b8a8b5b372b832b563b263b372b263b372b263b3728062728586737563b26376326532503272835382b0825082 2 3 (46126372140155) box12112_25_gram716 box12112_25_gram717
private theorem box12112_25_gram715_checked : box12112_25_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram714_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram715_run box12112_25_gram715_left_eq box12112_25_gram715_right_eq box12112_25_gram716_checked box12112_25_gram717_checked

private def box12112_25_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram714_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285))).map Grid.toRows)
private def box12112_25_gram718_run0 : Option (Grid 12) := box12112_25_gram718_run0Rows.map Grid.ofRows
private theorem box12112_25_gram718_run0_eq : (box12112_25_gram714_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285)) = box12112_25_gram718_run0 := by decide +kernel

private theorem box12112_25_gram718_run : box12112_25_gram714_right.bind (run row12112Orientation.signs 6 0xb263b372b263b372b2637285) = box12112_25_gram718_run0 :=
  box12112_25_gram718_run0_eq

private def box12112_25_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram718_run0 0 0 2 3 (46126372140155) false).map Grid.toRows)
private def box12112_25_gram718_left : Option (Grid 12) := box12112_25_gram718_leftRows.map Grid.ofRows
private theorem box12112_25_gram718_left_eq : splitChild? row12112Orientation.signs box12112_25_gram718_run0 0 0 2 3 (46126372140155) false = box12112_25_gram718_left := by decide +kernel

private def box12112_25_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram718_run0 0 0 2 3 (46126372140155) true).map Grid.toRows)
private def box12112_25_gram718_right : Option (Grid 12) := box12112_25_gram718_rightRows.map Grid.ofRows
private theorem box12112_25_gram718_right_eq : splitChild? row12112Orientation.signs box12112_25_gram718_run0 0 0 2 3 (46126372140155) true = box12112_25_gram718_right := by decide +kernel

private def box12112_25_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram718_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b873b563b372b362916280526532b13261325132b032503292712130))).map Grid.toRows)
private def box12112_25_gram719_run0 : Option (Grid 12) := box12112_25_gram719_run0Rows.map Grid.ofRows
private theorem box12112_25_gram719_run0_eq : (box12112_25_gram718_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b873b563b372b362916280526532b13261325132b032503292712130)) = box12112_25_gram719_run0 := by decide +kernel

private theorem box12112_25_gram719_run : box12112_25_gram718_left.bind (run row12112Orientation.signs 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b873b563b372b362916280526532b13261325132b032503292712130) = box12112_25_gram719_run0 :=
  box12112_25_gram719_run0_eq

def box12112_25_gram719 : Tree 12 := .close 22 0xa2b1a251a15051baa0b8a8b5b1a5a194b873b563b372b362916280526532b13261325132b032503292712130
private theorem box12112_25_gram719_checked : box12112_25_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram718_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram719_run (by decide +kernel)

private def box12112_25_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram718_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56391626532b1326132513292712130))).map Grid.toRows)
private def box12112_25_gram720_run0 : Option (Grid 12) := box12112_25_gram720_run0Rows.map Grid.ofRows
private theorem box12112_25_gram720_run0_eq : (box12112_25_gram718_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56391626532b1326132513292712130)) = box12112_25_gram720_run0 := by decide +kernel

private theorem box12112_25_gram720_run : box12112_25_gram718_right.bind (run row12112Orientation.signs 10 0xb1a5a194b56391626532b1326132513292712130) = box12112_25_gram720_run0 :=
  box12112_25_gram720_run0_eq

def box12112_25_gram720 : Tree 12 := .close 10 0xb1a5a194b56391626532b1326132513292712130
private theorem box12112_25_gram720_checked : box12112_25_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram718_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram720_run (by decide +kernel)

def box12112_25_gram718 : Tree 12 := .split 6 0xb263b372b263b372b2637285 2 3 (46126372140155) box12112_25_gram719 box12112_25_gram720
private theorem box12112_25_gram718_checked : box12112_25_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram714_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram718_run box12112_25_gram718_left_eq box12112_25_gram718_right_eq box12112_25_gram719_checked box12112_25_gram720_checked

def box12112_25_gram714 : Tree 12 := .split 6 0xb063b372a052b26350636032 2 8 (-151885685685653) box12112_25_gram715 box12112_25_gram718
private theorem box12112_25_gram714_checked : box12112_25_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram708_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram714_run box12112_25_gram714_left_eq box12112_25_gram714_right_eq box12112_25_gram715_checked box12112_25_gram718_checked

def box12112_25_gram708 : Tree 12 := .split 10 0x7532927172857532728575327285728351322130 3 6 (55104310989342) box12112_25_gram709 box12112_25_gram714
private theorem box12112_25_gram708_checked : box12112_25_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram696_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram708_run box12112_25_gram708_left_eq box12112_25_gram708_right_eq box12112_25_gram709_checked box12112_25_gram714_checked

def box12112_25_gram696 : Tree 12 := .split 1 0xb173 2 3 (39795909543796) box12112_25_gram697 box12112_25_gram708
private theorem box12112_25_gram696_checked : box12112_25_gram696.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram695_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram696_run box12112_25_gram696_left_eq box12112_25_gram696_right_eq box12112_25_gram697_checked box12112_25_gram708_checked

private def box12112_25_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram695_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285))).map Grid.toRows)
private def box12112_25_gram721_run0 : Option (Grid 12) := box12112_25_gram721_run0Rows.map Grid.ofRows
private theorem box12112_25_gram721_run0_eq : (box12112_25_gram695_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285)) = box12112_25_gram721_run0 := by decide +kernel

private theorem box12112_25_gram721_run : box12112_25_gram695_right.bind (run row12112Orientation.signs 8 0xb263b372b263b3727283b173b2637285) = box12112_25_gram721_run0 :=
  box12112_25_gram721_run0_eq

private def box12112_25_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram721_run0 0 0 2 3 (39795909543796) false).map Grid.toRows)
private def box12112_25_gram721_left : Option (Grid 12) := box12112_25_gram721_leftRows.map Grid.ofRows
private theorem box12112_25_gram721_left_eq : splitChild? row12112Orientation.signs box12112_25_gram721_run0 0 0 2 3 (39795909543796) false = box12112_25_gram721_left := by decide +kernel

private def box12112_25_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram721_run0 0 0 2 3 (39795909543796) true).map Grid.toRows)
private def box12112_25_gram721_right : Option (Grid 12) := box12112_25_gram721_rightRows.map Grid.ofRows
private theorem box12112_25_gram721_right_eq : splitChild? row12112Orientation.signs box12112_25_gram721_run0 0 0 2 3 (39795909543796) true = box12112_25_gram721_right := by decide +kernel

private def box12112_25_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram721_left.bind (run row12112Orientation.signs 32 0xb1a881a6a186b1a561a5a865a165a1528632b5326532b132813261325132a6b8a2b85386a8b5b863b56381635163a6b26382b372b83286326532a2657283b26372635382b372865265322130))).map Grid.toRows)
private def box12112_25_gram722_run0 : Option (Grid 12) := box12112_25_gram722_run0Rows.map Grid.ofRows
private theorem box12112_25_gram722_run0_eq : (box12112_25_gram721_left.bind (run row12112Orientation.signs 32 0xb1a881a6a186b1a561a5a865a165a1528632b5326532b132813261325132a6b8a2b85386a8b5b863b56381635163a6b26382b372b83286326532a2657283b26372635382b372865265322130)) = box12112_25_gram722_run0 := by decide +kernel

private def box12112_25_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram722_run0.bind (run row12112Orientation.signs 6 0xb1a881a6a186b1a561a5a865))).map Grid.toRows)
private def box12112_25_gram722_run32 : Option (Grid 12) := box12112_25_gram722_run32Rows.map Grid.ofRows
private theorem box12112_25_gram722_run32_eq : (box12112_25_gram722_run0.bind (run row12112Orientation.signs 6 0xb1a881a6a186b1a561a5a865)) = box12112_25_gram722_run32 := by decide +kernel

private theorem box12112_25_gram722_run : box12112_25_gram721_left.bind (run row12112Orientation.signs 38 0xb1a881a6a186b1a561a5a865a165a1528632b5326532b132813261325132a6b8a2b85386a8b5b863b56381635163a6b26382b372b83286326532a2657283b26372635382b372865265322130) = box12112_25_gram722_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb1a881a6a186b1a561a5a865a165a1528632b5326532b132813261325132a6b8a2b85386a8b5b863b56381635163a6b26382b372b83286326532a2657283b26372635382b372865265322130 box12112_25_gram722_run0_eq (box12112_25_gram722_run32_eq)

def box12112_25_gram722 : Tree 12 := .close 38 0xb1a881a6a186b1a561a5a865a165a1528632b5326532b132813261325132a6b8a2b85386a8b5b863b56381635163a6b26382b372b83286326532a2657283b26372635382b372865265322130
private theorem box12112_25_gram722_checked : box12112_25_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram721_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram722_run (by decide +kernel)

private def box12112_25_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram721_right.bind (run row12112Orientation.signs 10 0xb3728673b263b372763242107283b26351322130))).map Grid.toRows)
private def box12112_25_gram723_run0 : Option (Grid 12) := box12112_25_gram723_run0Rows.map Grid.ofRows
private theorem box12112_25_gram723_run0_eq : (box12112_25_gram721_right.bind (run row12112Orientation.signs 10 0xb3728673b263b372763242107283b26351322130)) = box12112_25_gram723_run0 := by decide +kernel

private theorem box12112_25_gram723_run : box12112_25_gram721_right.bind (run row12112Orientation.signs 10 0xb3728673b263b372763242107283b26351322130) = box12112_25_gram723_run0 :=
  box12112_25_gram723_run0_eq

private def box12112_25_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram723_run0 0 0 3 6 (55104310989342) false).map Grid.toRows)
private def box12112_25_gram723_left : Option (Grid 12) := box12112_25_gram723_leftRows.map Grid.ofRows
private theorem box12112_25_gram723_left_eq : splitChild? row12112Orientation.signs box12112_25_gram723_run0 0 0 3 6 (55104310989342) false = box12112_25_gram723_left := by decide +kernel

private def box12112_25_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram723_run0 0 0 3 6 (55104310989342) true).map Grid.toRows)
private def box12112_25_gram723_right : Option (Grid 12) := box12112_25_gram723_rightRows.map Grid.ofRows
private theorem box12112_25_gram723_right_eq : splitChild? row12112Orientation.signs box12112_25_gram723_run0 0 0 3 6 (55104310989342) true = box12112_25_gram723_right := by decide +kernel

private def box12112_25_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram723_left.bind (run row12112Orientation.signs 32 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152b832653251326481645142514031a2b854965386a8b5b863b563b263726343b2b3726532813251324251a3b654969586538692867683b2638163863265326132))).map Grid.toRows)
private def box12112_25_gram724_run0 : Option (Grid 12) := box12112_25_gram724_run0Rows.map Grid.ofRows
private theorem box12112_25_gram724_run0_eq : (box12112_25_gram723_left.bind (run row12112Orientation.signs 32 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152b832653251326481645142514031a2b854965386a8b5b863b563b263726343b2b3726532813251324251a3b654969586538692867683b2638163863265326132)) = box12112_25_gram724_run0 := by decide +kernel

private def box12112_25_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram724_run0.bind (run row12112Orientation.signs 32 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152))).map Grid.toRows)
private def box12112_25_gram724_run32 : Option (Grid 12) := box12112_25_gram724_run32Rows.map Grid.ofRows
private theorem box12112_25_gram724_run32_eq : (box12112_25_gram724_run0.bind (run row12112Orientation.signs 32 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152)) = box12112_25_gram724_run32 := by decide +kernel

private def box12112_25_gram724_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram724_run32.bind (run row12112Orientation.signs 1 0x4362))).map Grid.toRows)
private def box12112_25_gram724_run64 : Option (Grid 12) := box12112_25_gram724_run64Rows.map Grid.ofRows
private theorem box12112_25_gram724_run64_eq : (box12112_25_gram724_run32.bind (run row12112Orientation.signs 1 0x4362)) = box12112_25_gram724_run64 := by decide +kernel

private theorem box12112_25_gram724_run : box12112_25_gram723_left.bind (run row12112Orientation.signs 65 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152b832653251326481645142514031a2b854965386a8b5b863b563b263726343b2b3726532813251324251a3b654969586538692867683b2638163863265326132) = box12112_25_gram724_run64 :=
  run_from_eq row12112Orientation.signs 32 33 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152b832653251326481645142514031a2b854965386a8b5b863b563b263726343b2b3726532813251324251a3b654969586538692867683b2638163863265326132 box12112_25_gram724_run0_eq (run_from_eq row12112Orientation.signs 32 1 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152 box12112_25_gram724_run32_eq (box12112_25_gram724_run64_eq))

def box12112_25_gram724 : Tree 12 := .close 65 0x4362435142514231431054ba51bab1a5b56343b2b3726532b432b132a132425140314310a2b85496429695865386a8b5a3b5a365a265b863b563b26343b2b372a152b832653251326481645142514031a2b854965386a8b5b863b563b263726343b2b3726532813251324251a3b654969586538692867683b2638163863265326132
private theorem box12112_25_gram724_checked : box12112_25_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram723_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram724_run (by decide +kernel)

private def box12112_25_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram723_right.bind (run row12112Orientation.signs 32 0xb1a4a19491838153a1528152b432b132a2514251532151baa2b854969586b1a5b863b563b3729362a1526532b1325132a2b853869286a8b5b863b563b2637263b372b832863276838673b26372636532))).map Grid.toRows)
private def box12112_25_gram725_run0 : Option (Grid 12) := box12112_25_gram725_run0Rows.map Grid.ofRows
private theorem box12112_25_gram725_run0_eq : (box12112_25_gram723_right.bind (run row12112Orientation.signs 32 0xb1a4a19491838153a1528152b432b132a2514251532151baa2b854969586b1a5b863b563b3729362a1526532b1325132a2b853869286a8b5b863b563b2637263b372b832863276838673b26372636532)) = box12112_25_gram725_run0 := by decide +kernel

private def box12112_25_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram725_run0.bind (run row12112Orientation.signs 8 0xb1a4a19491838153a1528152b432b132))).map Grid.toRows)
private def box12112_25_gram725_run32 : Option (Grid 12) := box12112_25_gram725_run32Rows.map Grid.ofRows
private theorem box12112_25_gram725_run32_eq : (box12112_25_gram725_run0.bind (run row12112Orientation.signs 8 0xb1a4a19491838153a1528152b432b132)) = box12112_25_gram725_run32 := by decide +kernel

private theorem box12112_25_gram725_run : box12112_25_gram723_right.bind (run row12112Orientation.signs 40 0xb1a4a19491838153a1528152b432b132a2514251532151baa2b854969586b1a5b863b563b3729362a1526532b1325132a2b853869286a8b5b863b563b2637263b372b832863276838673b26372636532) = box12112_25_gram725_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4a19491838153a1528152b432b132a2514251532151baa2b854969586b1a5b863b563b3729362a1526532b1325132a2b853869286a8b5b863b563b2637263b372b832863276838673b26372636532 box12112_25_gram725_run0_eq (box12112_25_gram725_run32_eq)

def box12112_25_gram725 : Tree 12 := .close 40 0xb1a4a19491838153a1528152b432b132a2514251532151baa2b854969586b1a5b863b563b3729362a1526532b1325132a2b853869286a8b5b863b563b2637263b372b832863276838673b26372636532
private theorem box12112_25_gram725_checked : box12112_25_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram723_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram725_run (by decide +kernel)

def box12112_25_gram723 : Tree 12 := .split 10 0xb3728673b263b372763242107283b26351322130 3 6 (55104310989342) box12112_25_gram724 box12112_25_gram725
private theorem box12112_25_gram723_checked : box12112_25_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram721_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram723_run box12112_25_gram723_left_eq box12112_25_gram723_right_eq box12112_25_gram724_checked box12112_25_gram725_checked

def box12112_25_gram721 : Tree 12 := .split 8 0xb263b372b263b3727283b173b2637285 2 3 (39795909543796) box12112_25_gram722 box12112_25_gram723
private theorem box12112_25_gram721_checked : box12112_25_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram695_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram721_run box12112_25_gram721_left_eq box12112_25_gram721_right_eq box12112_25_gram722_checked box12112_25_gram723_checked

def box12112_25_gram695 : Tree 12 := .split 7 0x7563726376835163516265326132 2 8 (-140544712837055) box12112_25_gram696 box12112_25_gram721
theorem box12112_25_gram695_checked : box12112_25_gram695.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram659_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram695_run box12112_25_gram695_left_eq box12112_25_gram695_right_eq box12112_25_gram696_checked box12112_25_gram721_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
