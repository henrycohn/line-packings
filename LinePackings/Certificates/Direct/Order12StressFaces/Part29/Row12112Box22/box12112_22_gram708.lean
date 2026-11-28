module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram707_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_22_gram708_run0 : Option (Grid 12) := box12112_22_gram708_run0Rows.map Grid.ofRows
private theorem box12112_22_gram708_run0_eq : (box12112_22_gram707_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_22_gram708_run0 := by decide +kernel

private theorem box12112_22_gram708_run : box12112_22_gram707_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_22_gram708_run0 :=
  box12112_22_gram708_run0_eq

private def box12112_22_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_run0 0 0 3 6 (89527927366841) false).map Grid.toRows)
private def box12112_22_gram708_left : Option (Grid 12) := box12112_22_gram708_leftRows.map Grid.ofRows
private theorem box12112_22_gram708_left_eq : splitChild? row12112Orientation.signs box12112_22_gram708_run0 0 0 3 6 (89527927366841) false = box12112_22_gram708_left := by decide +kernel

private def box12112_22_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_run0 0 0 3 6 (89527927366841) true).map Grid.toRows)
private def box12112_22_gram708_right : Option (Grid 12) := box12112_22_gram708_rightRows.map Grid.ofRows
private theorem box12112_22_gram708_right_eq : splitChild? row12112Orientation.signs box12112_22_gram708_run0 0 0 3 6 (89527927366841) true = box12112_22_gram708_right := by decide +kernel

private theorem box12112_22_gram709_run : box12112_22_gram708_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram708_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram708_left

private def box12112_22_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_left 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram709_left : Option (Grid 12) := box12112_22_gram709_leftRows.map Grid.ofRows
private theorem box12112_22_gram709_left_eq : splitChild? row12112Orientation.signs box12112_22_gram708_left 0 0 2 8 (-185218842860348) false = box12112_22_gram709_left := by decide +kernel

private def box12112_22_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_left 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram709_right : Option (Grid 12) := box12112_22_gram709_rightRows.map Grid.ofRows
private theorem box12112_22_gram709_right_eq : splitChild? row12112Orientation.signs box12112_22_gram708_left 0 0 2 8 (-185218842860348) true = box12112_22_gram709_right := by decide +kernel

private def box12112_22_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram709_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram710_run0 : Option (Grid 12) := box12112_22_gram710_run0Rows.map Grid.ofRows
private theorem box12112_22_gram710_run0_eq : (box12112_22_gram709_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram710_run0 := by decide +kernel

private theorem box12112_22_gram710_run : box12112_22_gram709_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram710_run0 :=
  box12112_22_gram710_run0_eq

def box12112_22_gram710 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram710_checked : box12112_22_gram710.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram709_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram710_run (by decide +kernel)

private def box12112_22_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram709_right.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_22_gram711_run0 : Option (Grid 12) := box12112_22_gram711_run0Rows.map Grid.ofRows
private theorem box12112_22_gram711_run0_eq : (box12112_22_gram709_right.bind (run row12112Orientation.signs 1 0xb263)) = box12112_22_gram711_run0 := by decide +kernel

private theorem box12112_22_gram711_run : box12112_22_gram709_right.bind (run row12112Orientation.signs 1 0xb263) = box12112_22_gram711_run0 :=
  box12112_22_gram711_run0_eq

private def box12112_22_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram711_run0 0 0 2 3 (47521243267712) false).map Grid.toRows)
private def box12112_22_gram711_left : Option (Grid 12) := box12112_22_gram711_leftRows.map Grid.ofRows
private theorem box12112_22_gram711_left_eq : splitChild? row12112Orientation.signs box12112_22_gram711_run0 0 0 2 3 (47521243267712) false = box12112_22_gram711_left := by decide +kernel

private def box12112_22_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram711_run0 0 0 2 3 (47521243267712) true).map Grid.toRows)
private def box12112_22_gram711_right : Option (Grid 12) := box12112_22_gram711_rightRows.map Grid.ofRows
private theorem box12112_22_gram711_right_eq : splitChild? row12112Orientation.signs box12112_22_gram711_run0 0 0 2 3 (47521243267712) true = box12112_22_gram711_right := by decide +kernel

private def box12112_22_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram711_left.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285756376b27285756376b2b263b387b873b173b362b3877283b873b263b3625162653261322130))).map Grid.toRows)
private def box12112_22_gram712_run0 : Option (Grid 12) := box12112_22_gram712_run0Rows.map Grid.ofRows
private theorem box12112_22_gram712_run0_eq : (box12112_22_gram711_left.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285756376b27285756376b2b263b387b873b173b362b3877283b873b263b3625162653261322130)) = box12112_22_gram712_run0 := by decide +kernel

private def box12112_22_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram712_run0.bind (run row12112Orientation.signs 11 0x72857563b26376b2b372b36272857563b26376b2b372))).map Grid.toRows)
private def box12112_22_gram712_run32 : Option (Grid 12) := box12112_22_gram712_run32Rows.map Grid.ofRows
private theorem box12112_22_gram712_run32_eq : (box12112_22_gram712_run0.bind (run row12112Orientation.signs 11 0x72857563b26376b2b372b36272857563b26376b2b372)) = box12112_22_gram712_run32 := by decide +kernel

private theorem box12112_22_gram712_run : box12112_22_gram711_left.bind (run row12112Orientation.signs 43 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285756376b27285756376b2b263b387b873b173b362b3877283b873b263b3625162653261322130) = box12112_22_gram712_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285756376b27285756376b2b263b387b873b173b362b3877283b873b263b3625162653261322130 box12112_22_gram712_run0_eq (box12112_22_gram712_run32_eq)

private def box12112_22_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram712_run32 0 0 3 6 (77677080496701) false).map Grid.toRows)
private def box12112_22_gram712_left : Option (Grid 12) := box12112_22_gram712_leftRows.map Grid.ofRows
private theorem box12112_22_gram712_left_eq : splitChild? row12112Orientation.signs box12112_22_gram712_run32 0 0 3 6 (77677080496701) false = box12112_22_gram712_left := by decide +kernel

private def box12112_22_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram712_run32 0 0 3 6 (77677080496701) true).map Grid.toRows)
private def box12112_22_gram712_right : Option (Grid 12) := box12112_22_gram712_rightRows.map Grid.ofRows
private theorem box12112_22_gram712_right_eq : splitChild? row12112Orientation.signs box12112_22_gram712_run32 0 0 3 6 (77677080496701) true = box12112_22_gram712_right := by decide +kernel

private theorem box12112_22_gram713_run : box12112_22_gram712_left.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram712_left :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram712_left

private def box12112_22_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram712_left 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram713_left : Option (Grid 12) := box12112_22_gram713_leftRows.map Grid.ofRows
private theorem box12112_22_gram713_left_eq : splitChild? row12112Orientation.signs box12112_22_gram712_left 0 0 2 8 (-173810066256402) false = box12112_22_gram713_left := by decide +kernel

private def box12112_22_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram712_left 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram713_right : Option (Grid 12) := box12112_22_gram713_rightRows.map Grid.ofRows
private theorem box12112_22_gram713_right_eq : splitChild? row12112Orientation.signs box12112_22_gram712_left 0 0 2 8 (-173810066256402) true = box12112_22_gram713_right := by decide +kernel

private def box12112_22_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram713_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram714_run0 : Option (Grid 12) := box12112_22_gram714_run0Rows.map Grid.ofRows
private theorem box12112_22_gram714_run0_eq : (box12112_22_gram713_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram714_run0 := by decide +kernel

private theorem box12112_22_gram714_run : box12112_22_gram713_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram714_run0 :=
  box12112_22_gram714_run0_eq

def box12112_22_gram714 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram714_checked : box12112_22_gram714.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram713_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram714_run (by decide +kernel)

private def box12112_22_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram713_right.bind (run row12112Orientation.signs 9 0xa3b6a8b5b563b263b372b263b3727285b873))).map Grid.toRows)
private def box12112_22_gram715_run0 : Option (Grid 12) := box12112_22_gram715_run0Rows.map Grid.ofRows
private theorem box12112_22_gram715_run0_eq : (box12112_22_gram713_right.bind (run row12112Orientation.signs 9 0xa3b6a8b5b563b263b372b263b3727285b873)) = box12112_22_gram715_run0 := by decide +kernel

private theorem box12112_22_gram715_run : box12112_22_gram713_right.bind (run row12112Orientation.signs 9 0xa3b6a8b5b563b263b372b263b3727285b873) = box12112_22_gram715_run0 :=
  box12112_22_gram715_run0_eq

private def box12112_22_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram715_run0 0 0 2 3 (36508606836405) false).map Grid.toRows)
private def box12112_22_gram715_left : Option (Grid 12) := box12112_22_gram715_leftRows.map Grid.ofRows
private theorem box12112_22_gram715_left_eq : splitChild? row12112Orientation.signs box12112_22_gram715_run0 0 0 2 3 (36508606836405) false = box12112_22_gram715_left := by decide +kernel

private def box12112_22_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram715_run0 0 0 2 3 (36508606836405) true).map Grid.toRows)
private def box12112_22_gram715_right : Option (Grid 12) := box12112_22_gram715_rightRows.map Grid.ofRows
private theorem box12112_22_gram715_right_eq : splitChild? row12112Orientation.signs box12112_22_gram715_run0 0 0 2 3 (36508606836405) true = box12112_22_gram715_right := by decide +kernel

private def box12112_22_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram715_left.bind (run row12112Orientation.signs 26 0x51bab583b873b563b372b362b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130))).map Grid.toRows)
private def box12112_22_gram716_run0 : Option (Grid 12) := box12112_22_gram716_run0Rows.map Grid.ofRows
private theorem box12112_22_gram716_run0_eq : (box12112_22_gram715_left.bind (run row12112Orientation.signs 26 0x51bab583b873b563b372b362b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130)) = box12112_22_gram716_run0 := by decide +kernel

private theorem box12112_22_gram716_run : box12112_22_gram715_left.bind (run row12112Orientation.signs 26 0x51bab583b873b563b372b362b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130) = box12112_22_gram716_run0 :=
  box12112_22_gram716_run0_eq

def box12112_22_gram716 : Tree 12 := .close 26 0x51bab583b873b563b372b362b132a1325132a3b853b8a2b8a8b5a2857285b873b5637563b263516376b25382b372b36265322130
private theorem box12112_22_gram716_checked : box12112_22_gram716.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram715_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram716_run (by decide +kernel)

private def box12112_22_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram715_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram717_run0 : Option (Grid 12) := box12112_22_gram717_run0Rows.map Grid.ofRows
private theorem box12112_22_gram717_run0_eq : (box12112_22_gram715_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram717_run0 := by decide +kernel

private theorem box12112_22_gram717_run : box12112_22_gram715_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram717_run0 :=
  box12112_22_gram717_run0_eq

def box12112_22_gram717 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram717_checked : box12112_22_gram717.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram715_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram717_run (by decide +kernel)

def box12112_22_gram715 : Tree 12 := .split 9 0xa3b6a8b5b563b263b372b263b3727285b873 2 3 (36508606836405) box12112_22_gram716 box12112_22_gram717
private theorem box12112_22_gram715_checked : box12112_22_gram715.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram713_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram715_run box12112_22_gram715_left_eq box12112_22_gram715_right_eq box12112_22_gram716_checked box12112_22_gram717_checked

def box12112_22_gram713 : Tree 12 := .split 0 0x0 2 8 (-173810066256402) box12112_22_gram714 box12112_22_gram715
private theorem box12112_22_gram713_checked : box12112_22_gram713.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram712_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram713_run box12112_22_gram713_left_eq box12112_22_gram713_right_eq box12112_22_gram714_checked box12112_22_gram715_checked

private def box12112_22_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram712_right.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_22_gram718_run0 : Option (Grid 12) := box12112_22_gram718_run0Rows.map Grid.ofRows
private theorem box12112_22_gram718_run0_eq : (box12112_22_gram712_right.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b3626532)) = box12112_22_gram718_run0 := by decide +kernel

private def box12112_22_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram718_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372))).map Grid.toRows)
private def box12112_22_gram718_run32 : Option (Grid 12) := box12112_22_gram718_run32Rows.map Grid.ofRows
private theorem box12112_22_gram718_run32_eq : (box12112_22_gram718_run0.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372)) = box12112_22_gram718_run32 := by decide +kernel

private def box12112_22_gram718_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram718_run32.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563))).map Grid.toRows)
private def box12112_22_gram718_run64 : Option (Grid 12) := box12112_22_gram718_run64Rows.map Grid.ofRows
private theorem box12112_22_gram718_run64_eq : (box12112_22_gram718_run32.bind (run row12112Orientation.signs 32 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563)) = box12112_22_gram718_run64 := by decide +kernel

private def box12112_22_gram718_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram718_run64.bind (run row12112Orientation.signs 14 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873))).map Grid.toRows)
private def box12112_22_gram718_run96 : Option (Grid 12) := box12112_22_gram718_run96Rows.map Grid.ofRows
private theorem box12112_22_gram718_run96_eq : (box12112_22_gram718_run64.bind (run row12112Orientation.signs 14 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873)) = box12112_22_gram718_run96 := by decide +kernel

private theorem box12112_22_gram718_run : box12112_22_gram712_right.bind (run row12112Orientation.signs 110 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b3626532) = box12112_22_gram718_run96 :=
  run_from_eq row12112Orientation.signs 32 78 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b3626532 box12112_22_gram718_run0_eq (run_from_eq row12112Orientation.signs 32 46 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372 box12112_22_gram718_run32_eq (run_from_eq row12112Orientation.signs 32 14 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563 box12112_22_gram718_run64_eq (box12112_22_gram718_run96_eq)))

private def box12112_22_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram718_run96 0 0 2 8 (-173810066256402) false).map Grid.toRows)
private def box12112_22_gram718_left : Option (Grid 12) := box12112_22_gram718_leftRows.map Grid.ofRows
private theorem box12112_22_gram718_left_eq : splitChild? row12112Orientation.signs box12112_22_gram718_run96 0 0 2 8 (-173810066256402) false = box12112_22_gram718_left := by decide +kernel

private def box12112_22_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram718_run96 0 0 2 8 (-173810066256402) true).map Grid.toRows)
private def box12112_22_gram718_right : Option (Grid 12) := box12112_22_gram718_rightRows.map Grid.ofRows
private theorem box12112_22_gram718_right_eq : splitChild? row12112Orientation.signs box12112_22_gram718_run96 0 0 2 8 (-173810066256402) true = box12112_22_gram718_right := by decide +kernel

private def box12112_22_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram718_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram719_run0 : Option (Grid 12) := box12112_22_gram719_run0Rows.map Grid.ofRows
private theorem box12112_22_gram719_run0_eq : (box12112_22_gram718_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram719_run0 := by decide +kernel

private theorem box12112_22_gram719_run : box12112_22_gram718_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram719_run0 :=
  box12112_22_gram719_run0_eq

def box12112_22_gram719 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram719_checked : box12112_22_gram719.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram718_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram719_run (by decide +kernel)

private def box12112_22_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram718_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6a194b563b3729172b362a1526532b13271325132213053b8a2b832b69286a8b5728586b372b3b583b8738673b5637563b2635163b372b3627632653253b8728576b372b3b873b5637563b263b372b3626532))).map Grid.toRows)
private def box12112_22_gram720_run0 : Option (Grid 12) := box12112_22_gram720_run0Rows.map Grid.ofRows
private theorem box12112_22_gram720_run0_eq : (box12112_22_gram718_right.bind (run row12112Orientation.signs 32 0x3251213051ba32b6a194b563b3729172b362a1526532b13271325132213053b8a2b832b69286a8b5728586b372b3b583b8738673b5637563b2635163b372b3627632653253b8728576b372b3b873b5637563b263b372b3626532)) = box12112_22_gram720_run0 := by decide +kernel

private def box12112_22_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram720_run0.bind (run row12112Orientation.signs 13 0x3251213051ba32b6a194b563b3729172b362a1526532b1327132))).map Grid.toRows)
private def box12112_22_gram720_run32 : Option (Grid 12) := box12112_22_gram720_run32Rows.map Grid.ofRows
private theorem box12112_22_gram720_run32_eq : (box12112_22_gram720_run0.bind (run row12112Orientation.signs 13 0x3251213051ba32b6a194b563b3729172b362a1526532b1327132)) = box12112_22_gram720_run32 := by decide +kernel

private theorem box12112_22_gram720_run : box12112_22_gram718_right.bind (run row12112Orientation.signs 45 0x3251213051ba32b6a194b563b3729172b362a1526532b13271325132213053b8a2b832b69286a8b5728586b372b3b583b8738673b5637563b2635163b372b3627632653253b8728576b372b3b873b5637563b263b372b3626532) = box12112_22_gram720_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x3251213051ba32b6a194b563b3729172b362a1526532b13271325132213053b8a2b832b69286a8b5728586b372b3b583b8738673b5637563b2635163b372b3627632653253b8728576b372b3b873b5637563b263b372b3626532 box12112_22_gram720_run0_eq (box12112_22_gram720_run32_eq)

def box12112_22_gram720 : Tree 12 := .close 45 0x3251213051ba32b6a194b563b3729172b362a1526532b13271325132213053b8a2b832b69286a8b5728586b372b3b583b8738673b5637563b2635163b372b3627632653253b8728576b372b3b873b5637563b263b372b3626532
private theorem box12112_22_gram720_checked : box12112_22_gram720.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram718_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram720_run (by decide +kernel)

def box12112_22_gram718 : Tree 12 := .split 110 0x53b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b876b3b873b563b263b372b36272857563b26376b2b372b36272857563b26376b2b372b3626532 2 8 (-173810066256402) box12112_22_gram719 box12112_22_gram720
private theorem box12112_22_gram718_checked : box12112_22_gram718.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram712_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram718_run box12112_22_gram718_left_eq box12112_22_gram718_right_eq box12112_22_gram719_checked box12112_22_gram720_checked

def box12112_22_gram712 : Tree 12 := .split 43 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b37272857563b26376b2b372b3627285756376b27285756376b2b263b387b873b173b362b3877283b873b263b3625162653261322130 3 6 (77677080496701) box12112_22_gram713 box12112_22_gram718
private theorem box12112_22_gram712_checked : box12112_22_gram712.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram711_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram712_run box12112_22_gram712_left_eq box12112_22_gram712_right_eq box12112_22_gram713_checked box12112_22_gram718_checked

private def box12112_22_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram711_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram721_run0 : Option (Grid 12) := box12112_22_gram721_run0Rows.map Grid.ofRows
private theorem box12112_22_gram721_run0_eq : (box12112_22_gram711_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram721_run0 := by decide +kernel

private theorem box12112_22_gram721_run : box12112_22_gram711_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram721_run0 :=
  box12112_22_gram721_run0_eq

def box12112_22_gram721 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram721_checked : box12112_22_gram721.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram711_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram721_run (by decide +kernel)

def box12112_22_gram711 : Tree 12 := .split 1 0xb263 2 3 (47521243267712) box12112_22_gram712 box12112_22_gram721
private theorem box12112_22_gram711_checked : box12112_22_gram711.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram709_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram711_run box12112_22_gram711_left_eq box12112_22_gram711_right_eq box12112_22_gram712_checked box12112_22_gram721_checked

def box12112_22_gram709 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram710 box12112_22_gram711
private theorem box12112_22_gram709_checked : box12112_22_gram709.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram708_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram709_run box12112_22_gram709_left_eq box12112_22_gram709_right_eq box12112_22_gram710_checked box12112_22_gram711_checked

private theorem box12112_22_gram722_run : box12112_22_gram708_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram708_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram708_right

private def box12112_22_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_right 0 0 2 8 (-185218842860348) false).map Grid.toRows)
private def box12112_22_gram722_left : Option (Grid 12) := box12112_22_gram722_leftRows.map Grid.ofRows
private theorem box12112_22_gram722_left_eq : splitChild? row12112Orientation.signs box12112_22_gram708_right 0 0 2 8 (-185218842860348) false = box12112_22_gram722_left := by decide +kernel

private def box12112_22_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram708_right 0 0 2 8 (-185218842860348) true).map Grid.toRows)
private def box12112_22_gram722_right : Option (Grid 12) := box12112_22_gram722_rightRows.map Grid.ofRows
private theorem box12112_22_gram722_right_eq : splitChild? row12112Orientation.signs box12112_22_gram708_right 0 0 2 8 (-185218842860348) true = box12112_22_gram722_right := by decide +kernel

private def box12112_22_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram722_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_22_gram723_run0 : Option (Grid 12) := box12112_22_gram723_run0Rows.map Grid.ofRows
private theorem box12112_22_gram723_run0_eq : (box12112_22_gram722_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_22_gram723_run0 := by decide +kernel

private theorem box12112_22_gram723_run : box12112_22_gram722_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_22_gram723_run0 :=
  box12112_22_gram723_run0_eq

def box12112_22_gram723 : Tree 12 := .close 1 0x8120
private theorem box12112_22_gram723_checked : box12112_22_gram723.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram722_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram723_run (by decide +kernel)

private def box12112_22_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram722_right.bind (run row12112Orientation.signs 4 0xb387b873b362b263))).map Grid.toRows)
private def box12112_22_gram724_run0 : Option (Grid 12) := box12112_22_gram724_run0Rows.map Grid.ofRows
private theorem box12112_22_gram724_run0_eq : (box12112_22_gram722_right.bind (run row12112Orientation.signs 4 0xb387b873b362b263)) = box12112_22_gram724_run0 := by decide +kernel

private theorem box12112_22_gram724_run : box12112_22_gram722_right.bind (run row12112Orientation.signs 4 0xb387b873b362b263) = box12112_22_gram724_run0 :=
  box12112_22_gram724_run0_eq

private def box12112_22_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram724_run0 0 0 2 3 (47521243267712) false).map Grid.toRows)
private def box12112_22_gram724_left : Option (Grid 12) := box12112_22_gram724_leftRows.map Grid.ofRows
private theorem box12112_22_gram724_left_eq : splitChild? row12112Orientation.signs box12112_22_gram724_run0 0 0 2 3 (47521243267712) false = box12112_22_gram724_left := by decide +kernel

private def box12112_22_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram724_run0 0 0 2 3 (47521243267712) true).map Grid.toRows)
private def box12112_22_gram724_right : Option (Grid 12) := box12112_22_gram724_rightRows.map Grid.ofRows
private theorem box12112_22_gram724_right_eq : splitChild? row12112Orientation.signs box12112_22_gram724_run0 0 0 2 3 (47521243267712) true = box12112_22_gram724_right := by decide +kernel

private def box12112_22_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram724_left.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b36272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532))).map Grid.toRows)
private def box12112_22_gram725_run0 : Option (Grid 12) := box12112_22_gram725_run0Rows.map Grid.ofRows
private theorem box12112_22_gram725_run0_eq : (box12112_22_gram724_left.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b36272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532)) = box12112_22_gram725_run0 := by decide +kernel

private def box12112_22_gram725_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram725_run0.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563))).map Grid.toRows)
private def box12112_22_gram725_run32 : Option (Grid 12) := box12112_22_gram725_run32Rows.map Grid.ofRows
private theorem box12112_22_gram725_run32_eq : (box12112_22_gram725_run0.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563)) = box12112_22_gram725_run32 := by decide +kernel

private def box12112_22_gram725_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram725_run32.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3))).map Grid.toRows)
private def box12112_22_gram725_run64 : Option (Grid 12) := box12112_22_gram725_run64Rows.map Grid.ofRows
private theorem box12112_22_gram725_run64_eq : (box12112_22_gram725_run32.bind (run row12112Orientation.signs 32 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3)) = box12112_22_gram725_run64 := by decide +kernel

private def box12112_22_gram725_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram725_run64.bind (run row12112Orientation.signs 6 0x53b832b6728572b3b8737563))).map Grid.toRows)
private def box12112_22_gram725_run96 : Option (Grid 12) := box12112_22_gram725_run96Rows.map Grid.ofRows
private theorem box12112_22_gram725_run96_eq : (box12112_22_gram725_run64.bind (run row12112Orientation.signs 6 0x53b832b6728572b3b8737563)) = box12112_22_gram725_run96 := by decide +kernel

private theorem box12112_22_gram725_run : box12112_22_gram724_left.bind (run row12112Orientation.signs 102 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b36272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532) = box12112_22_gram725_run96 :=
  run_from_eq row12112Orientation.signs 32 70 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b36272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532 box12112_22_gram725_run0_eq (run_from_eq row12112Orientation.signs 32 38 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563 box12112_22_gram725_run32_eq (run_from_eq row12112Orientation.signs 32 6 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3 box12112_22_gram725_run64_eq (box12112_22_gram725_run96_eq)))

private def box12112_22_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram725_run96 0 0 3 6 (101378774236981) false).map Grid.toRows)
private def box12112_22_gram725_left : Option (Grid 12) := box12112_22_gram725_leftRows.map Grid.ofRows
private theorem box12112_22_gram725_left_eq : splitChild? row12112Orientation.signs box12112_22_gram725_run96 0 0 3 6 (101378774236981) false = box12112_22_gram725_left := by decide +kernel

private def box12112_22_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram725_run96 0 0 3 6 (101378774236981) true).map Grid.toRows)
private def box12112_22_gram725_right : Option (Grid 12) := box12112_22_gram725_rightRows.map Grid.ofRows
private theorem box12112_22_gram725_right_eq : splitChild? row12112Orientation.signs box12112_22_gram725_run96 0 0 3 6 (101378774236981) true = box12112_22_gram725_right := by decide +kernel

private def box12112_22_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram725_left.bind (run row12112Orientation.signs 20 0x32b6b28582b3b583b873b563b263b372b362653253b832b67285b5637563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_22_gram726_run0 : Option (Grid 12) := box12112_22_gram726_run0Rows.map Grid.ofRows
private theorem box12112_22_gram726_run0_eq : (box12112_22_gram725_left.bind (run row12112Orientation.signs 20 0x32b6b28582b3b583b873b563b263b372b362653253b832b67285b5637563b26376b2b372b3626532)) = box12112_22_gram726_run0 := by decide +kernel

private theorem box12112_22_gram726_run : box12112_22_gram725_left.bind (run row12112Orientation.signs 20 0x32b6b28582b3b583b873b563b263b372b362653253b832b67285b5637563b26376b2b372b3626532) = box12112_22_gram726_run0 :=
  box12112_22_gram726_run0_eq

def box12112_22_gram726 : Tree 12 := .close 20 0x32b6b28582b3b583b873b563b263b372b362653253b832b67285b5637563b26376b2b372b3626532
private theorem box12112_22_gram726_checked : box12112_22_gram726.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram725_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram726_run (by decide +kernel)

private def box12112_22_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram725_right.bind (run row12112Orientation.signs 5 0x326565b3b583b873b362))).map Grid.toRows)
private def box12112_22_gram727_run0 : Option (Grid 12) := box12112_22_gram727_run0Rows.map Grid.ofRows
private theorem box12112_22_gram727_run0_eq : (box12112_22_gram725_right.bind (run row12112Orientation.signs 5 0x326565b3b583b873b362)) = box12112_22_gram727_run0 := by decide +kernel

private theorem box12112_22_gram727_run : box12112_22_gram725_right.bind (run row12112Orientation.signs 5 0x326565b3b583b873b362) = box12112_22_gram727_run0 :=
  box12112_22_gram727_run0_eq

def box12112_22_gram727 : Tree 12 := .close 5 0x326565b3b583b873b362
private theorem box12112_22_gram727_checked : box12112_22_gram727.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram725_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram727_run (by decide +kernel)

def box12112_22_gram725 : Tree 12 := .split 102 0x53b832b6728572b3b8737563b26376b2b372b362b532653253b832b6728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b26376b2b372b362b532653253b8728572b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532653253b8728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b36272857563b26376b2b362b3877285b8737563b26376b2b362b3877283b873b263b3626532 3 6 (101378774236981) box12112_22_gram726 box12112_22_gram727
private theorem box12112_22_gram725_checked : box12112_22_gram725.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram724_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram725_run box12112_22_gram725_left_eq box12112_22_gram725_right_eq box12112_22_gram726_checked box12112_22_gram727_checked

private def box12112_22_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram724_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram728_run0 : Option (Grid 12) := box12112_22_gram728_run0Rows.map Grid.ofRows
private theorem box12112_22_gram728_run0_eq : (box12112_22_gram724_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram728_run0 := by decide +kernel

private theorem box12112_22_gram728_run : box12112_22_gram724_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram728_run0 :=
  box12112_22_gram728_run0_eq

def box12112_22_gram728 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram728_checked : box12112_22_gram728.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram724_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram728_run (by decide +kernel)

def box12112_22_gram724 : Tree 12 := .split 4 0xb387b873b362b263 2 3 (47521243267712) box12112_22_gram725 box12112_22_gram728
private theorem box12112_22_gram724_checked : box12112_22_gram724.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram722_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram724_run box12112_22_gram724_left_eq box12112_22_gram724_right_eq box12112_22_gram725_checked box12112_22_gram728_checked

def box12112_22_gram722 : Tree 12 := .split 0 0x0 2 8 (-185218842860348) box12112_22_gram723 box12112_22_gram724
private theorem box12112_22_gram722_checked : box12112_22_gram722.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram708_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram722_run box12112_22_gram722_left_eq box12112_22_gram722_right_eq box12112_22_gram723_checked box12112_22_gram724_checked

def box12112_22_gram708 : Tree 12 := .split 1 0x6582 3 6 (89527927366841) box12112_22_gram709 box12112_22_gram722
theorem box12112_22_gram708_checked : box12112_22_gram708.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram707_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram708_run box12112_22_gram708_left_eq box12112_22_gram708_right_eq box12112_22_gram709_checked box12112_22_gram722_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
