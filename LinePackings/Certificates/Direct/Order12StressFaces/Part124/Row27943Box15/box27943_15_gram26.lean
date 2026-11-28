module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box15.Bounds

/-! # Gram checks for row 27943 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27943_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093))).map Grid.toRows)
private def box27943_15_gram26_run0 : Option (Grid 12) := box27943_15_gram26_run0Rows.map Grid.ofRows
private theorem box27943_15_gram26_run0_eq : (box27943_15_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093)) = box27943_15_gram26_run0 := by decide +kernel

private theorem box27943_15_gram26_run : box27943_15_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093) = box27943_15_gram26_run0 :=
  box27943_15_gram26_run0_eq

private def box27943_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram26_run0 0 0 1 11 (87323216799632) false).map Grid.toRows)
private def box27943_15_gram26_left : Option (Grid 12) := box27943_15_gram26_leftRows.map Grid.ofRows
private theorem box27943_15_gram26_left_eq : splitChild? row27943Orientation.signs box27943_15_gram26_run0 0 0 1 11 (87323216799632) false = box27943_15_gram26_left := by decide +kernel

private def box27943_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram26_run0 0 0 1 11 (87323216799632) true).map Grid.toRows)
private def box27943_15_gram26_right : Option (Grid 12) := box27943_15_gram26_rightRows.map Grid.ofRows
private theorem box27943_15_gram26_right_eq : splitChild? row27943Orientation.signs box27943_15_gram26_run0 0 0 1 11 (87323216799632) true = box27943_15_gram26_right := by decide +kernel

private def box27943_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram26_left.bind (run row27943Orientation.signs 2 0x635161b5))).map Grid.toRows)
private def box27943_15_gram27_run0 : Option (Grid 12) := box27943_15_gram27_run0Rows.map Grid.ofRows
private theorem box27943_15_gram27_run0_eq : (box27943_15_gram26_left.bind (run row27943Orientation.signs 2 0x635161b5)) = box27943_15_gram27_run0 := by decide +kernel

private theorem box27943_15_gram27_run : box27943_15_gram26_left.bind (run row27943Orientation.signs 2 0x635161b5) = box27943_15_gram27_run0 :=
  box27943_15_gram27_run0_eq

private def box27943_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram27_run0 0 0 3 11 (-74831993377562) false).map Grid.toRows)
private def box27943_15_gram27_left : Option (Grid 12) := box27943_15_gram27_leftRows.map Grid.ofRows
private theorem box27943_15_gram27_left_eq : splitChild? row27943Orientation.signs box27943_15_gram27_run0 0 0 3 11 (-74831993377562) false = box27943_15_gram27_left := by decide +kernel

private def box27943_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram27_run0 0 0 3 11 (-74831993377562) true).map Grid.toRows)
private def box27943_15_gram27_right : Option (Grid 12) := box27943_15_gram27_rightRows.map Grid.ofRows
private theorem box27943_15_gram27_right_eq : splitChild? row27943Orientation.signs box27943_15_gram27_run0 0 0 3 11 (-74831993377562) true = box27943_15_gram27_right := by decide +kernel

private def box27943_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram27_left.bind (run row27943Orientation.signs 2 0xa395a3b9))).map Grid.toRows)
private def box27943_15_gram28_run0 : Option (Grid 12) := box27943_15_gram28_run0Rows.map Grid.ofRows
private theorem box27943_15_gram28_run0_eq : (box27943_15_gram27_left.bind (run row27943Orientation.signs 2 0xa395a3b9)) = box27943_15_gram28_run0 := by decide +kernel

private theorem box27943_15_gram28_run : box27943_15_gram27_left.bind (run row27943Orientation.signs 2 0xa395a3b9) = box27943_15_gram28_run0 :=
  box27943_15_gram28_run0_eq

private def box27943_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram28_run0 0 0 1 11 (58599794376617) false).map Grid.toRows)
private def box27943_15_gram28_left : Option (Grid 12) := box27943_15_gram28_leftRows.map Grid.ofRows
private theorem box27943_15_gram28_left_eq : splitChild? row27943Orientation.signs box27943_15_gram28_run0 0 0 1 11 (58599794376617) false = box27943_15_gram28_left := by decide +kernel

private def box27943_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram28_run0 0 0 1 11 (58599794376617) true).map Grid.toRows)
private def box27943_15_gram28_right : Option (Grid 12) := box27943_15_gram28_rightRows.map Grid.ofRows
private theorem box27943_15_gram28_right_eq : splitChild? row27943Orientation.signs box27943_15_gram28_run0 0 0 1 11 (58599794376617) true = box27943_15_gram28_right := by decide +kernel

private theorem box27943_15_gram29_run : box27943_15_gram28_left.bind (run row27943Orientation.signs 0 0x0) = box27943_15_gram28_left :=
  run_from_zero row27943Orientation.signs 0 box27943_15_gram28_left

private def box27943_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram28_left 0 0 3 11 (-97309804089542) false).map Grid.toRows)
private def box27943_15_gram29_left : Option (Grid 12) := box27943_15_gram29_leftRows.map Grid.ofRows
private theorem box27943_15_gram29_left_eq : splitChild? row27943Orientation.signs box27943_15_gram28_left 0 0 3 11 (-97309804089542) false = box27943_15_gram29_left := by decide +kernel

private def box27943_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram28_left 0 0 3 11 (-97309804089542) true).map Grid.toRows)
private def box27943_15_gram29_right : Option (Grid 12) := box27943_15_gram29_rightRows.map Grid.ofRows
private theorem box27943_15_gram29_right_eq : splitChild? row27943Orientation.signs box27943_15_gram28_left 0 0 3 11 (-97309804089542) true = box27943_15_gram29_right := by decide +kernel

private def box27943_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram29_left.bind (run row27943Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27943_15_gram30_run0 : Option (Grid 12) := box27943_15_gram30_run0Rows.map Grid.ofRows
private theorem box27943_15_gram30_run0_eq : (box27943_15_gram29_left.bind (run row27943Orientation.signs 1 0x98b3)) = box27943_15_gram30_run0 := by decide +kernel

private theorem box27943_15_gram30_run : box27943_15_gram29_left.bind (run row27943Orientation.signs 1 0x98b3) = box27943_15_gram30_run0 :=
  box27943_15_gram30_run0_eq

private def box27943_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram30_run0 0 0 1 11 (44238083165109) false).map Grid.toRows)
private def box27943_15_gram30_left : Option (Grid 12) := box27943_15_gram30_leftRows.map Grid.ofRows
private theorem box27943_15_gram30_left_eq : splitChild? row27943Orientation.signs box27943_15_gram30_run0 0 0 1 11 (44238083165109) false = box27943_15_gram30_left := by decide +kernel

private def box27943_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_15_gram30_run0 0 0 1 11 (44238083165109) true).map Grid.toRows)
private def box27943_15_gram30_right : Option (Grid 12) := box27943_15_gram30_rightRows.map Grid.ofRows
private theorem box27943_15_gram30_right_eq : splitChild? row27943Orientation.signs box27943_15_gram30_run0 0 0 1 11 (44238083165109) true = box27943_15_gram30_right := by decide +kernel

private def box27943_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram30_left.bind (run row27943Orientation.signs 32 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321532121306320321092a591b332b160b1b261b32121303210a25391b252b132b1b26121303210928363b182b132b16081b26121b063b961b5968585b180b1b031))).map Grid.toRows)
private def box27943_15_gram31_run0 : Option (Grid 12) := box27943_15_gram31_run0Rows.map Grid.ofRows
private theorem box27943_15_gram31_run0_eq : (box27943_15_gram30_left.bind (run row27943Orientation.signs 32 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321532121306320321092a591b332b160b1b261b32121303210a25391b252b132b1b26121303210928363b182b132b16081b26121b063b961b5968585b180b1b031)) = box27943_15_gram31_run0 := by decide +kernel

private def box27943_15_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram31_run0.bind (run row27943Orientation.signs 31 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321))).map Grid.toRows)
private def box27943_15_gram31_run32 : Option (Grid 12) := box27943_15_gram31_run32Rows.map Grid.ofRows
private theorem box27943_15_gram31_run32_eq : (box27943_15_gram31_run0.bind (run row27943Orientation.signs 31 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321)) = box27943_15_gram31_run32 := by decide +kernel

private theorem box27943_15_gram31_run : box27943_15_gram30_left.bind (run row27943Orientation.signs 63 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321532121306320321092a591b332b160b1b261b32121303210a25391b252b132b1b26121303210928363b182b132b16081b26121b063b961b5968585b180b1b031) = box27943_15_gram31_run32 :=
  run_from_eq row27943Orientation.signs 32 31 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321532121306320321092a591b332b160b1b261b32121303210a25391b252b132b1b26121303210928363b182b132b16081b26121b063b961b5968585b180b1b031 box27943_15_gram31_run0_eq (box27943_15_gram31_run32_eq)

def box27943_15_gram31 : Tree 12 := .close 63 0x92b592a5a295a5b3ba9395b295a2a592ba52a35232b1b261b2319231b32153212130321052a952b692a5a39591b3a263526391b232b1b261b2319231b321532121306320321092a591b332b160b1b261b32121303210a25391b252b132b1b26121303210928363b182b132b16081b26121b063b961b5968585b180b1b031
private theorem box27943_15_gram31_checked : box27943_15_gram31.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram30_left = true :=
  Tree.checkToFrom_close_eq box27943_15_gram31_run (by decide +kernel)

private def box27943_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram30_right.bind (run row27943Orientation.signs 32 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b185b180b150b1b26150616021a2b021b0a0958193a0939083a06280b160b17681b051b031a2b391b3ba638461b06150616351603163b991b661b5968581b385b1))).map Grid.toRows)
private def box27943_15_gram32_run0 : Option (Grid 12) := box27943_15_gram32_run0Rows.map Grid.ofRows
private theorem box27943_15_gram32_run0_eq : (box27943_15_gram30_right.bind (run row27943Orientation.signs 32 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b185b180b150b1b26150616021a2b021b0a0958193a0939083a06280b160b17681b051b031a2b391b3ba638461b06150616351603163b991b661b5968581b385b1)) = box27943_15_gram32_run0 := by decide +kernel

private def box27943_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram32_run0.bind (run row27943Orientation.signs 26 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b1))).map Grid.toRows)
private def box27943_15_gram32_run32 : Option (Grid 12) := box27943_15_gram32_run32Rows.map Grid.ofRows
private theorem box27943_15_gram32_run32_eq : (box27943_15_gram32_run0.bind (run row27943Orientation.signs 26 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b1)) = box27943_15_gram32_run32 := by decide +kernel

private theorem box27943_15_gram32_run : box27943_15_gram30_right.bind (run row27943Orientation.signs 58 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b185b180b150b1b26150616021a2b021b0a0958193a0939083a06280b160b17681b051b031a2b391b3ba638461b06150616351603163b991b661b5968581b385b1) = box27943_15_gram32_run32 :=
  run_from_eq row27943Orientation.signs 32 26 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b185b180b150b1b26150616021a2b021b0a0958193a0939083a06280b160b17681b051b031a2b391b3ba638461b06150616351603163b991b661b5968581b385b1 box27943_15_gram32_run0_eq (box27943_15_gram32_run32_eq)

def box27943_15_gram32 : Tree 12 := .close 58 0x218771a48193a76391b27382a16282b132b1b26176216321a2b092b021b0ba90321092a6a09571848193968390839853a06286b185b180b150b1b26150616021a2b021b0a0958193a0939083a06280b160b17681b051b031a2b391b3ba638461b06150616351603163b991b661b5968581b385b1
private theorem box27943_15_gram32_checked : box27943_15_gram32.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram32_run (by decide +kernel)

def box27943_15_gram30 : Tree 12 := .split 1 0x98b3 1 11 (44238083165109) box27943_15_gram31 box27943_15_gram32
private theorem box27943_15_gram30_checked : box27943_15_gram30.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram30_run box27943_15_gram30_left_eq box27943_15_gram30_right_eq box27943_15_gram31_checked box27943_15_gram32_checked

private def box27943_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram29_right.bind (run row27943Orientation.signs 12 0x53b663b5632121306320321060b232b1b0312130b09332b1))).map Grid.toRows)
private def box27943_15_gram33_run0 : Option (Grid 12) := box27943_15_gram33_run0Rows.map Grid.ofRows
private theorem box27943_15_gram33_run0_eq : (box27943_15_gram29_right.bind (run row27943Orientation.signs 12 0x53b663b5632121306320321060b232b1b0312130b09332b1)) = box27943_15_gram33_run0 := by decide +kernel

private theorem box27943_15_gram33_run : box27943_15_gram29_right.bind (run row27943Orientation.signs 12 0x53b663b5632121306320321060b232b1b0312130b09332b1) = box27943_15_gram33_run0 :=
  box27943_15_gram33_run0_eq

def box27943_15_gram33 : Tree 12 := .close 12 0x53b663b5632121306320321060b232b1b0312130b09332b1
private theorem box27943_15_gram33_checked : box27943_15_gram33.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram33_run (by decide +kernel)

def box27943_15_gram29 : Tree 12 := .split 0 0x0 3 11 (-97309804089542) box27943_15_gram30 box27943_15_gram33
private theorem box27943_15_gram29_checked : box27943_15_gram29.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram29_run box27943_15_gram29_left_eq box27943_15_gram29_right_eq box27943_15_gram30_checked box27943_15_gram33_checked

private def box27943_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram28_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba6376816481b26132b021303210a3b963b953b632a6a395b36521b063b953b6a2b6b365ba63b061b051603163b953b6968350616351603163b961b5968585b1b781))).map Grid.toRows)
private def box27943_15_gram34_run0 : Option (Grid 12) := box27943_15_gram34_run0Rows.map Grid.ofRows
private theorem box27943_15_gram34_run0_eq : (box27943_15_gram28_right.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba6376816481b26132b021303210a3b963b953b632a6a395b36521b063b953b6a2b6b365ba63b061b051603163b953b6968350616351603163b961b5968585b1b781)) = box27943_15_gram34_run0 := by decide +kernel

private def box27943_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram34_run0.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba63))).map Grid.toRows)
private def box27943_15_gram34_run32 : Option (Grid 12) := box27943_15_gram34_run32Rows.map Grid.ofRows
private theorem box27943_15_gram34_run32_eq : (box27943_15_gram34_run0.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba63)) = box27943_15_gram34_run32 := by decide +kernel

private def box27943_15_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram34_run32.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b9))).map Grid.toRows)
private def box27943_15_gram34_run64 : Option (Grid 12) := box27943_15_gram34_run64Rows.map Grid.ofRows
private theorem box27943_15_gram34_run64_eq : (box27943_15_gram34_run32.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b9)) = box27943_15_gram34_run64 := by decide +kernel

private def box27943_15_gram34_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram34_run64.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395))).map Grid.toRows)
private def box27943_15_gram34_run96 : Option (Grid 12) := box27943_15_gram34_run96Rows.map Grid.ofRows
private theorem box27943_15_gram34_run96_eq : (box27943_15_gram34_run64.bind (run row27943Orientation.signs 32 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395)) = box27943_15_gram34_run96 := by decide +kernel

private def box27943_15_gram34_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram34_run96.bind (run row27943Orientation.signs 13 0x3210218732a6a39571a4a76464a3a763a5638163a16276818671))).map Grid.toRows)
private def box27943_15_gram34_run128 : Option (Grid 12) := box27943_15_gram34_run128Rows.map Grid.ofRows
private theorem box27943_15_gram34_run128_eq : (box27943_15_gram34_run96.bind (run row27943Orientation.signs 13 0x3210218732a6a39571a4a76464a3a763a5638163a16276818671)) = box27943_15_gram34_run128 := by decide +kernel

private theorem box27943_15_gram34_run : box27943_15_gram28_right.bind (run row27943Orientation.signs 141 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba6376816481b26132b021303210a3b963b953b632a6a395b36521b063b953b6a2b6b365ba63b061b051603163b953b6968350616351603163b961b5968585b1b781) = box27943_15_gram34_run128 :=
  run_from_eq row27943Orientation.signs 32 109 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba6376816481b26132b021303210a3b963b953b632a6a395b36521b063b953b6a2b6b365ba63b061b051603163b953b6968350616351603163b961b5968585b1b781 box27943_15_gram34_run0_eq (run_from_eq row27943Orientation.signs 32 77 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba63 box27943_15_gram34_run32_eq (run_from_eq row27943Orientation.signs 32 45 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b9 box27943_15_gram34_run64_eq (run_from_eq row27943Orientation.signs 32 13 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395 box27943_15_gram34_run96_eq (box27943_15_gram34_run128_eq))))

def box27943_15_gram34 : Tree 12 := .close 141 0x3210218732a6a39571a4a76464a3a763a5638163a1627681867173614361826176212130321063b973b853b632a6a395b36571a4a76464a3a763a563a2638163a16273614361b721762121303210a3b963b973b853b632a6a395b36571a464a3ba63a763a563a263a1624361b261b72176212130321063b973b853b632a6a395b36571a464a3a763a563a263a16243a1b261762121303210a3b963b973b853b632a6a395b36571a4ba63a763a563a263a153a162763221303210a3b963b973b853b632a6a395b3652130321063b953b632a6a395b365a2b3ba6376816481b26132b021303210a3b963b953b632a6a395b36521b063b953b6a2b6b365ba63b061b051603163b953b6968350616351603163b961b5968585b1b781
private theorem box27943_15_gram34_checked : box27943_15_gram34.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram34_run (by decide +kernel)

def box27943_15_gram28 : Tree 12 := .split 2 0xa395a3b9 1 11 (58599794376617) box27943_15_gram29 box27943_15_gram34
private theorem box27943_15_gram28_checked : box27943_15_gram28.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram28_run box27943_15_gram28_left_eq box27943_15_gram28_right_eq box27943_15_gram29_checked box27943_15_gram34_checked

private def box27943_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram27_right.bind (run row27943Orientation.signs 5 0x63106153603163b563b8))).map Grid.toRows)
private def box27943_15_gram35_run0 : Option (Grid 12) := box27943_15_gram35_run0Rows.map Grid.ofRows
private theorem box27943_15_gram35_run0_eq : (box27943_15_gram27_right.bind (run row27943Orientation.signs 5 0x63106153603163b563b8)) = box27943_15_gram35_run0 := by decide +kernel

private theorem box27943_15_gram35_run : box27943_15_gram27_right.bind (run row27943Orientation.signs 5 0x63106153603163b563b8) = box27943_15_gram35_run0 :=
  box27943_15_gram35_run0_eq

def box27943_15_gram35 : Tree 12 := .close 5 0x63106153603163b563b8
private theorem box27943_15_gram35_checked : box27943_15_gram35.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram35_run (by decide +kernel)

def box27943_15_gram27 : Tree 12 := .split 2 0x635161b5 3 11 (-74831993377562) box27943_15_gram28 box27943_15_gram35
private theorem box27943_15_gram27_checked : box27943_15_gram27.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box27943_15_gram27_run box27943_15_gram27_left_eq box27943_15_gram27_right_eq box27943_15_gram28_checked box27943_15_gram35_checked

private def box27943_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_15_gram26_right.bind (run row27943Orientation.signs 15 0xb653536163b9b39898b69683985386b185b1635161b5b16581b561b5b185))).map Grid.toRows)
private def box27943_15_gram36_run0 : Option (Grid 12) := box27943_15_gram36_run0Rows.map Grid.ofRows
private theorem box27943_15_gram36_run0_eq : (box27943_15_gram26_right.bind (run row27943Orientation.signs 15 0xb653536163b9b39898b69683985386b185b1635161b5b16581b561b5b185)) = box27943_15_gram36_run0 := by decide +kernel

private theorem box27943_15_gram36_run : box27943_15_gram26_right.bind (run row27943Orientation.signs 15 0xb653536163b9b39898b69683985386b185b1635161b5b16581b561b5b185) = box27943_15_gram36_run0 :=
  box27943_15_gram36_run0_eq

def box27943_15_gram36 : Tree 12 := .close 15 0xb653536163b9b39898b69683985386b185b1635161b5b16581b561b5b185
private theorem box27943_15_gram36_checked : box27943_15_gram36.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box27943_15_gram36_run (by decide +kernel)

def box27943_15_gram26 : Tree 12 := .split 3 0x63b898b3b093 1 11 (87323216799632) box27943_15_gram27 box27943_15_gram36
theorem box27943_15_gram26_checked : box27943_15_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_15_gram26_run box27943_15_gram26_left_eq box27943_15_gram26_right_eq box27943_15_gram27_checked box27943_15_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
