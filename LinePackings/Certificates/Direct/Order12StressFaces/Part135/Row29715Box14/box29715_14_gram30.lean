module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Box14.Bounds

/-! # Gram checks for row 29715 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29715_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_14_gram30_run0 : Option (Grid 12) := box29715_14_gram30_run0Rows.map Grid.ofRows
private theorem box29715_14_gram30_run0_eq : (box29715_14_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_14_gram30_run0 := by decide +kernel

private theorem box29715_14_gram30_run : box29715_14_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_14_gram30_run0 :=
  box29715_14_gram30_run0_eq

private def box29715_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram30_run0 0 0 1 2 (93259581437970) false).map Grid.toRows)
private def box29715_14_gram30_left : Option (Grid 12) := box29715_14_gram30_leftRows.map Grid.ofRows
private theorem box29715_14_gram30_left_eq : splitChild? row29715Orientation.signs box29715_14_gram30_run0 0 0 1 2 (93259581437970) false = box29715_14_gram30_left := by decide +kernel

private def box29715_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram30_run0 0 0 1 2 (93259581437970) true).map Grid.toRows)
private def box29715_14_gram30_right : Option (Grid 12) := box29715_14_gram30_rightRows.map Grid.ofRows
private theorem box29715_14_gram30_right_eq : splitChild? row29715Orientation.signs box29715_14_gram30_run0 0 0 1 2 (93259581437970) true = box29715_14_gram30_right := by decide +kernel

private theorem box29715_14_gram31_run : box29715_14_gram30_left.bind (run row29715Orientation.signs 0 0x0) = box29715_14_gram30_left :=
  run_from_zero row29715Orientation.signs 0 box29715_14_gram30_left

private def box29715_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram30_left 0 0 2 4 (-68806597946881) false).map Grid.toRows)
private def box29715_14_gram31_left : Option (Grid 12) := box29715_14_gram31_leftRows.map Grid.ofRows
private theorem box29715_14_gram31_left_eq : splitChild? row29715Orientation.signs box29715_14_gram30_left 0 0 2 4 (-68806597946881) false = box29715_14_gram31_left := by decide +kernel

private def box29715_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram30_left 0 0 2 4 (-68806597946881) true).map Grid.toRows)
private def box29715_14_gram31_right : Option (Grid 12) := box29715_14_gram31_rightRows.map Grid.ofRows
private theorem box29715_14_gram31_right_eq : splitChild? row29715Orientation.signs box29715_14_gram30_left 0 0 2 4 (-68806597946881) true = box29715_14_gram31_right := by decide +kernel

private theorem box29715_14_gram32_run : box29715_14_gram31_left.bind (run row29715Orientation.signs 0 0x0) = box29715_14_gram31_left :=
  run_from_zero row29715Orientation.signs 0 box29715_14_gram31_left

private def box29715_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram31_left 0 0 1 2 (61567976695786) false).map Grid.toRows)
private def box29715_14_gram32_left : Option (Grid 12) := box29715_14_gram32_leftRows.map Grid.ofRows
private theorem box29715_14_gram32_left_eq : splitChild? row29715Orientation.signs box29715_14_gram31_left 0 0 1 2 (61567976695786) false = box29715_14_gram32_left := by decide +kernel

private def box29715_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram31_left 0 0 1 2 (61567976695786) true).map Grid.toRows)
private def box29715_14_gram32_right : Option (Grid 12) := box29715_14_gram32_rightRows.map Grid.ofRows
private theorem box29715_14_gram32_right_eq : splitChild? row29715Orientation.signs box29715_14_gram31_left 0 0 1 2 (61567976695786) true = box29715_14_gram32_right := by decide +kernel

private def box29715_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram32_left.bind (run row29715Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29715_14_gram33_run0 : Option (Grid 12) := box29715_14_gram33_run0Rows.map Grid.ofRows
private theorem box29715_14_gram33_run0_eq : (box29715_14_gram32_left.bind (run row29715Orientation.signs 1 0x3210)) = box29715_14_gram33_run0 := by decide +kernel

private theorem box29715_14_gram33_run : box29715_14_gram32_left.bind (run row29715Orientation.signs 1 0x3210) = box29715_14_gram33_run0 :=
  box29715_14_gram33_run0_eq

private def box29715_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram33_run0 0 0 2 4 (-88271710943521) false).map Grid.toRows)
private def box29715_14_gram33_left : Option (Grid 12) := box29715_14_gram33_leftRows.map Grid.ofRows
private theorem box29715_14_gram33_left_eq : splitChild? row29715Orientation.signs box29715_14_gram33_run0 0 0 2 4 (-88271710943521) false = box29715_14_gram33_left := by decide +kernel

private def box29715_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram33_run0 0 0 2 4 (-88271710943521) true).map Grid.toRows)
private def box29715_14_gram33_right : Option (Grid 12) := box29715_14_gram33_rightRows.map Grid.ofRows
private theorem box29715_14_gram33_right_eq : splitChild? row29715Orientation.signs box29715_14_gram33_run0 0 0 2 4 (-88271710943521) true = box29715_14_gram33_right := by decide +kernel

private def box29715_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram33_left.bind (run row29715Orientation.signs 1 0x7182))).map Grid.toRows)
private def box29715_14_gram34_run0 : Option (Grid 12) := box29715_14_gram34_run0Rows.map Grid.ofRows
private theorem box29715_14_gram34_run0_eq : (box29715_14_gram33_left.bind (run row29715Orientation.signs 1 0x7182)) = box29715_14_gram34_run0 := by decide +kernel

private theorem box29715_14_gram34_run : box29715_14_gram33_left.bind (run row29715Orientation.signs 1 0x7182) = box29715_14_gram34_run0 :=
  box29715_14_gram34_run0_eq

private def box29715_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram34_run0 0 0 1 2 (45722174324694) false).map Grid.toRows)
private def box29715_14_gram34_left : Option (Grid 12) := box29715_14_gram34_leftRows.map Grid.ofRows
private theorem box29715_14_gram34_left_eq : splitChild? row29715Orientation.signs box29715_14_gram34_run0 0 0 1 2 (45722174324694) false = box29715_14_gram34_left := by decide +kernel

private def box29715_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram34_run0 0 0 1 2 (45722174324694) true).map Grid.toRows)
private def box29715_14_gram34_right : Option (Grid 12) := box29715_14_gram34_rightRows.map Grid.ofRows
private theorem box29715_14_gram34_right_eq : splitChild? row29715Orientation.signs box29715_14_gram34_run0 0 0 1 2 (45722174324694) true = box29715_14_gram34_right := by decide +kernel

private def box29715_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram34_left.bind (run row29715Orientation.signs 5 0xb321a470b26552413210))).map Grid.toRows)
private def box29715_14_gram35_run0 : Option (Grid 12) := box29715_14_gram35_run0Rows.map Grid.ofRows
private theorem box29715_14_gram35_run0_eq : (box29715_14_gram34_left.bind (run row29715Orientation.signs 5 0xb321a470b26552413210)) = box29715_14_gram35_run0 := by decide +kernel

private theorem box29715_14_gram35_run : box29715_14_gram34_left.bind (run row29715Orientation.signs 5 0xb321a470b26552413210) = box29715_14_gram35_run0 :=
  box29715_14_gram35_run0_eq

private def box29715_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram35_run0 0 0 2 4 (-98004267441841) false).map Grid.toRows)
private def box29715_14_gram35_left : Option (Grid 12) := box29715_14_gram35_leftRows.map Grid.ofRows
private theorem box29715_14_gram35_left_eq : splitChild? row29715Orientation.signs box29715_14_gram35_run0 0 0 2 4 (-98004267441841) false = box29715_14_gram35_left := by decide +kernel

private def box29715_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram35_run0 0 0 2 4 (-98004267441841) true).map Grid.toRows)
private def box29715_14_gram35_right : Option (Grid 12) := box29715_14_gram35_rightRows.map Grid.ofRows
private theorem box29715_14_gram35_right_eq : splitChild? row29715Orientation.signs box29715_14_gram35_run0 0 0 2 4 (-98004267441841) true = box29715_14_gram35_right := by decide +kernel

private def box29715_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram35_left.bind (run row29715Orientation.signs 11 0x219391b2b15292b1b2919281b2658174874271425241))).map Grid.toRows)
private def box29715_14_gram36_run0 : Option (Grid 12) := box29715_14_gram36_run0Rows.map Grid.ofRows
private theorem box29715_14_gram36_run0_eq : (box29715_14_gram35_left.bind (run row29715Orientation.signs 11 0x219391b2b15292b1b2919281b2658174874271425241)) = box29715_14_gram36_run0 := by decide +kernel

private theorem box29715_14_gram36_run : box29715_14_gram35_left.bind (run row29715Orientation.signs 11 0x219391b2b15292b1b2919281b2658174874271425241) = box29715_14_gram36_run0 :=
  box29715_14_gram36_run0_eq

def box29715_14_gram36 : Tree 12 := .close 11 0x219391b2b15292b1b2919281b2658174874271425241
private theorem box29715_14_gram36_checked : box29715_14_gram36.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram36_run (by decide +kernel)

private def box29715_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram35_right.bind (run row29715Orientation.signs 21 0x21b9b265b165219391b26192b152614292b1928152b664b5b2658174b4a36152874271425241b4214321))).map Grid.toRows)
private def box29715_14_gram37_run0 : Option (Grid 12) := box29715_14_gram37_run0Rows.map Grid.ofRows
private theorem box29715_14_gram37_run0_eq : (box29715_14_gram35_right.bind (run row29715Orientation.signs 21 0x21b9b265b165219391b26192b152614292b1928152b664b5b2658174b4a36152874271425241b4214321)) = box29715_14_gram37_run0 := by decide +kernel

private theorem box29715_14_gram37_run : box29715_14_gram35_right.bind (run row29715Orientation.signs 21 0x21b9b265b165219391b26192b152614292b1928152b664b5b2658174b4a36152874271425241b4214321) = box29715_14_gram37_run0 :=
  box29715_14_gram37_run0_eq

def box29715_14_gram37 : Tree 12 := .close 21 0x21b9b265b165219391b26192b152614292b1928152b664b5b2658174b4a36152874271425241b4214321
private theorem box29715_14_gram37_checked : box29715_14_gram37.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram37_run (by decide +kernel)

def box29715_14_gram35 : Tree 12 := .split 5 0xb321a470b26552413210 2 4 (-98004267441841) box29715_14_gram36 box29715_14_gram37
private theorem box29715_14_gram35_checked : box29715_14_gram35.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram35_run box29715_14_gram35_left_eq box29715_14_gram35_right_eq box29715_14_gram36_checked box29715_14_gram37_checked

private def box29715_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram34_right.bind (run row29715Orientation.signs 3 0x532152413210))).map Grid.toRows)
private def box29715_14_gram38_run0 : Option (Grid 12) := box29715_14_gram38_run0Rows.map Grid.ofRows
private theorem box29715_14_gram38_run0_eq : (box29715_14_gram34_right.bind (run row29715Orientation.signs 3 0x532152413210)) = box29715_14_gram38_run0 := by decide +kernel

private theorem box29715_14_gram38_run : box29715_14_gram34_right.bind (run row29715Orientation.signs 3 0x532152413210) = box29715_14_gram38_run0 :=
  box29715_14_gram38_run0_eq

private def box29715_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram38_run0 0 0 2 4 (-98004267441841) false).map Grid.toRows)
private def box29715_14_gram38_left : Option (Grid 12) := box29715_14_gram38_leftRows.map Grid.ofRows
private theorem box29715_14_gram38_left_eq : splitChild? row29715Orientation.signs box29715_14_gram38_run0 0 0 2 4 (-98004267441841) false = box29715_14_gram38_left := by decide +kernel

private def box29715_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram38_run0 0 0 2 4 (-98004267441841) true).map Grid.toRows)
private def box29715_14_gram38_right : Option (Grid 12) := box29715_14_gram38_rightRows.map Grid.ofRows
private theorem box29715_14_gram38_right_eq : splitChild? row29715Orientation.signs box29715_14_gram38_run0 0 0 2 4 (-98004267441841) true = box29715_14_gram38_right := by decide +kernel

private def box29715_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram38_left.bind (run row29715Orientation.signs 17 0xb562b291928152b6b16561929132b291928191329281b26581746152874271425241))).map Grid.toRows)
private def box29715_14_gram39_run0 : Option (Grid 12) := box29715_14_gram39_run0Rows.map Grid.ofRows
private theorem box29715_14_gram39_run0_eq : (box29715_14_gram38_left.bind (run row29715Orientation.signs 17 0xb562b291928152b6b16561929132b291928191329281b26581746152874271425241)) = box29715_14_gram39_run0 := by decide +kernel

private theorem box29715_14_gram39_run : box29715_14_gram38_left.bind (run row29715Orientation.signs 17 0xb562b291928152b6b16561929132b291928191329281b26581746152874271425241) = box29715_14_gram39_run0 :=
  box29715_14_gram39_run0_eq

def box29715_14_gram39 : Tree 12 := .close 17 0xb562b291928152b6b16561929132b291928191329281b26581746152874271425241
private theorem box29715_14_gram39_checked : box29715_14_gram39.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram39_run (by decide +kernel)

private def box29715_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram38_right.bind (run row29715Orientation.signs 28 0x21b9b265b1656183526363819281328163ba83b9b392a672867261527642913292b19281b821b321b26576848174a2538742864271425241))).map Grid.toRows)
private def box29715_14_gram40_run0 : Option (Grid 12) := box29715_14_gram40_run0Rows.map Grid.ofRows
private theorem box29715_14_gram40_run0_eq : (box29715_14_gram38_right.bind (run row29715Orientation.signs 28 0x21b9b265b1656183526363819281328163ba83b9b392a672867261527642913292b19281b821b321b26576848174a2538742864271425241)) = box29715_14_gram40_run0 := by decide +kernel

private theorem box29715_14_gram40_run : box29715_14_gram38_right.bind (run row29715Orientation.signs 28 0x21b9b265b1656183526363819281328163ba83b9b392a672867261527642913292b19281b821b321b26576848174a2538742864271425241) = box29715_14_gram40_run0 :=
  box29715_14_gram40_run0_eq

def box29715_14_gram40 : Tree 12 := .close 28 0x21b9b265b1656183526363819281328163ba83b9b392a672867261527642913292b19281b821b321b26576848174a2538742864271425241
private theorem box29715_14_gram40_checked : box29715_14_gram40.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram40_run (by decide +kernel)

def box29715_14_gram38 : Tree 12 := .split 3 0x532152413210 2 4 (-98004267441841) box29715_14_gram39 box29715_14_gram40
private theorem box29715_14_gram38_checked : box29715_14_gram38.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram38_run box29715_14_gram38_left_eq box29715_14_gram38_right_eq box29715_14_gram39_checked box29715_14_gram40_checked

def box29715_14_gram34 : Tree 12 := .split 1 0x7182 1 2 (45722174324694) box29715_14_gram35 box29715_14_gram38
private theorem box29715_14_gram34_checked : box29715_14_gram34.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram34_run box29715_14_gram34_left_eq box29715_14_gram34_right_eq box29715_14_gram35_checked box29715_14_gram38_checked

private def box29715_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram33_right.bind (run row29715Orientation.signs 32 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265a6727642432183b952b664b5b2657684b472b8914391b4219421b32152b664b5b265b47292b19281b42152b6b26581746152714252b6a275b265718287425241))).map Grid.toRows)
private def box29715_14_gram41_run0 : Option (Grid 12) := box29715_14_gram41_run0Rows.map Grid.ofRows
private theorem box29715_14_gram41_run0_eq : (box29715_14_gram33_right.bind (run row29715Orientation.signs 32 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265a6727642432183b952b664b5b2657684b472b8914391b4219421b32152b664b5b265b47292b19281b42152b6b26581746152714252b6a275b265718287425241)) = box29715_14_gram41_run0 := by decide +kernel

private def box29715_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram41_run0.bind (run row29715Orientation.signs 15 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265))).map Grid.toRows)
private def box29715_14_gram41_run32 : Option (Grid 12) := box29715_14_gram41_run32Rows.map Grid.ofRows
private theorem box29715_14_gram41_run32_eq : (box29715_14_gram41_run0.bind (run row29715Orientation.signs 15 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265)) = box29715_14_gram41_run32 := by decide +kernel

private theorem box29715_14_gram41_run : box29715_14_gram33_right.bind (run row29715Orientation.signs 47 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265a6727642432183b952b664b5b2657684b472b8914391b4219421b32152b664b5b265b47292b19281b42152b6b26581746152714252b6a275b265718287425241) = box29715_14_gram41_run32 :=
  run_from_eq row29715Orientation.signs 32 15 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265a6727642432183b952b664b5b2657684b472b8914391b4219421b32152b664b5b265b47292b19281b42152b6b26581746152714252b6a275b265718287425241 box29715_14_gram41_run0_eq (box29715_14_gram41_run32_eq)

private def box29715_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram41_run32 0 0 1 2 (45722174324694) false).map Grid.toRows)
private def box29715_14_gram41_left : Option (Grid 12) := box29715_14_gram41_leftRows.map Grid.ofRows
private theorem box29715_14_gram41_left_eq : splitChild? row29715Orientation.signs box29715_14_gram41_run32 0 0 1 2 (45722174324694) false = box29715_14_gram41_left := by decide +kernel

private def box29715_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram41_run32 0 0 1 2 (45722174324694) true).map Grid.toRows)
private def box29715_14_gram41_right : Option (Grid 12) := box29715_14_gram41_rightRows.map Grid.ofRows
private theorem box29715_14_gram41_right_eq : splitChild? row29715Orientation.signs box29715_14_gram41_run32 0 0 1 2 (45722174324694) true = box29715_14_gram41_right := by decide +kernel

private def box29715_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram41_left.bind (run row29715Orientation.signs 27 0xb192b1529132329192813281923132b952b683969186b265817471b28672b1527642634271426142928132815241b321632143213210))).map Grid.toRows)
private def box29715_14_gram42_run0 : Option (Grid 12) := box29715_14_gram42_run0Rows.map Grid.ofRows
private theorem box29715_14_gram42_run0_eq : (box29715_14_gram41_left.bind (run row29715Orientation.signs 27 0xb192b1529132329192813281923132b952b683969186b265817471b28672b1527642634271426142928132815241b321632143213210)) = box29715_14_gram42_run0 := by decide +kernel

private theorem box29715_14_gram42_run : box29715_14_gram41_left.bind (run row29715Orientation.signs 27 0xb192b1529132329192813281923132b952b683969186b265817471b28672b1527642634271426142928132815241b321632143213210) = box29715_14_gram42_run0 :=
  box29715_14_gram42_run0_eq

def box29715_14_gram42 : Tree 12 := .close 27 0xb192b1529132329192813281923132b952b683969186b265817471b28672b1527642634271426142928132815241b321632143213210
private theorem box29715_14_gram42_checked : box29715_14_gram42.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram42_run (by decide +kernel)

private def box29715_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram41_right.bind (run row29715Orientation.signs 22 0x64323281432163ba83b964b5817471b2b392b472a6529281b821b421b321a2b5b265817471b2b15252413210))).map Grid.toRows)
private def box29715_14_gram43_run0 : Option (Grid 12) := box29715_14_gram43_run0Rows.map Grid.ofRows
private theorem box29715_14_gram43_run0_eq : (box29715_14_gram41_right.bind (run row29715Orientation.signs 22 0x64323281432163ba83b964b5817471b2b392b472a6529281b821b421b321a2b5b265817471b2b15252413210)) = box29715_14_gram43_run0 := by decide +kernel

private theorem box29715_14_gram43_run : box29715_14_gram41_right.bind (run row29715Orientation.signs 22 0x64323281432163ba83b964b5817471b2b392b472a6529281b821b421b321a2b5b265817471b2b15252413210) = box29715_14_gram43_run0 :=
  box29715_14_gram43_run0_eq

def box29715_14_gram43 : Tree 12 := .close 22 0x64323281432163ba83b964b5817471b2b392b472a6529281b821b421b321a2b5b265817471b2b15252413210
private theorem box29715_14_gram43_checked : box29715_14_gram43.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram43_run (by decide +kernel)

def box29715_14_gram41 : Tree 12 := .split 47 0x52b68396634063ba64b5817471b28672b4726042b421b32143213240b265a6727642432183b952b664b5b2657684b472b8914391b4219421b32152b664b5b265b47292b19281b42152b6b26581746152714252b6a275b265718287425241 1 2 (45722174324694) box29715_14_gram42 box29715_14_gram43
private theorem box29715_14_gram41_checked : box29715_14_gram41.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram41_run box29715_14_gram41_left_eq box29715_14_gram41_right_eq box29715_14_gram42_checked box29715_14_gram43_checked

def box29715_14_gram33 : Tree 12 := .split 1 0x3210 2 4 (-88271710943521) box29715_14_gram34 box29715_14_gram41
private theorem box29715_14_gram33_checked : box29715_14_gram33.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram33_run box29715_14_gram33_left_eq box29715_14_gram33_right_eq box29715_14_gram34_checked box29715_14_gram41_checked

private def box29715_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram32_right.bind (run row29715Orientation.signs 3 0x803263203210))).map Grid.toRows)
private def box29715_14_gram44_run0 : Option (Grid 12) := box29715_14_gram44_run0Rows.map Grid.ofRows
private theorem box29715_14_gram44_run0_eq : (box29715_14_gram32_right.bind (run row29715Orientation.signs 3 0x803263203210)) = box29715_14_gram44_run0 := by decide +kernel

private theorem box29715_14_gram44_run : box29715_14_gram32_right.bind (run row29715Orientation.signs 3 0x803263203210) = box29715_14_gram44_run0 :=
  box29715_14_gram44_run0_eq

private def box29715_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram44_run0 0 0 2 4 (-88271710943521) false).map Grid.toRows)
private def box29715_14_gram44_left : Option (Grid 12) := box29715_14_gram44_leftRows.map Grid.ofRows
private theorem box29715_14_gram44_left_eq : splitChild? row29715Orientation.signs box29715_14_gram44_run0 0 0 2 4 (-88271710943521) false = box29715_14_gram44_left := by decide +kernel

private def box29715_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram44_run0 0 0 2 4 (-88271710943521) true).map Grid.toRows)
private def box29715_14_gram44_right : Option (Grid 12) := box29715_14_gram44_rightRows.map Grid.ofRows
private theorem box29715_14_gram44_right_eq : splitChild? row29715Orientation.signs box29715_14_gram44_run0 0 0 2 4 (-88271710943521) true = box29715_14_gram44_right := by decide +kernel

private def box29715_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram44_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_14_gram45_run0 : Option (Grid 12) := box29715_14_gram45_run0Rows.map Grid.ofRows
private theorem box29715_14_gram45_run0_eq : (box29715_14_gram44_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_14_gram45_run0 := by decide +kernel

private theorem box29715_14_gram45_run : box29715_14_gram44_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_14_gram45_run0 :=
  box29715_14_gram45_run0_eq

private def box29715_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram45_run0 0 0 1 2 (77413779066878) false).map Grid.toRows)
private def box29715_14_gram45_left : Option (Grid 12) := box29715_14_gram45_leftRows.map Grid.ofRows
private theorem box29715_14_gram45_left_eq : splitChild? row29715Orientation.signs box29715_14_gram45_run0 0 0 1 2 (77413779066878) false = box29715_14_gram45_left := by decide +kernel

private def box29715_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram45_run0 0 0 1 2 (77413779066878) true).map Grid.toRows)
private def box29715_14_gram45_right : Option (Grid 12) := box29715_14_gram45_rightRows.map Grid.ofRows
private theorem box29715_14_gram45_right_eq : splitChild? row29715Orientation.signs box29715_14_gram45_run0 0 0 1 2 (77413779066878) true = box29715_14_gram45_right := by decide +kernel

private def box29715_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram45_left.bind (run row29715Orientation.signs 12 0xa47053215021402171827082814280425241403143213210))).map Grid.toRows)
private def box29715_14_gram46_run0 : Option (Grid 12) := box29715_14_gram46_run0Rows.map Grid.ofRows
private theorem box29715_14_gram46_run0_eq : (box29715_14_gram45_left.bind (run row29715Orientation.signs 12 0xa47053215021402171827082814280425241403143213210)) = box29715_14_gram46_run0 := by decide +kernel

private theorem box29715_14_gram46_run : box29715_14_gram45_left.bind (run row29715Orientation.signs 12 0xa47053215021402171827082814280425241403143213210) = box29715_14_gram46_run0 :=
  box29715_14_gram46_run0_eq

private def box29715_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram46_run0 0 0 2 4 (-98004267441841) false).map Grid.toRows)
private def box29715_14_gram46_left : Option (Grid 12) := box29715_14_gram46_leftRows.map Grid.ofRows
private theorem box29715_14_gram46_left_eq : splitChild? row29715Orientation.signs box29715_14_gram46_run0 0 0 2 4 (-98004267441841) false = box29715_14_gram46_left := by decide +kernel

private def box29715_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram46_run0 0 0 2 4 (-98004267441841) true).map Grid.toRows)
private def box29715_14_gram46_right : Option (Grid 12) := box29715_14_gram46_rightRows.map Grid.ofRows
private theorem box29715_14_gram46_right_eq : splitChild? row29715Orientation.signs box29715_14_gram46_run0 0 0 2 4 (-98004267441841) true = box29715_14_gram46_right := by decide +kernel

private def box29715_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram46_left.bind (run row29715Orientation.signs 9 0x7021715475a3738283215321874271425241))).map Grid.toRows)
private def box29715_14_gram47_run0 : Option (Grid 12) := box29715_14_gram47_run0Rows.map Grid.ofRows
private theorem box29715_14_gram47_run0_eq : (box29715_14_gram46_left.bind (run row29715Orientation.signs 9 0x7021715475a3738283215321874271425241)) = box29715_14_gram47_run0 := by decide +kernel

private theorem box29715_14_gram47_run : box29715_14_gram46_left.bind (run row29715Orientation.signs 9 0x7021715475a3738283215321874271425241) = box29715_14_gram47_run0 :=
  box29715_14_gram47_run0_eq

def box29715_14_gram47 : Tree 12 := .close 9 0x7021715475a3738283215321874271425241
private theorem box29715_14_gram47_checked : box29715_14_gram47.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram47_run (by decide +kernel)

private def box29715_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram46_right.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263a253a543a043a672a47063baa453a253a043a6727642b3215321a4707540b265b06576848174a453a253a0435043708287428642714280426042524143214021))).map Grid.toRows)
private def box29715_14_gram48_run0 : Option (Grid 12) := box29715_14_gram48_run0Rows.map Grid.ofRows
private theorem box29715_14_gram48_run0_eq : (box29715_14_gram46_right.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263a253a543a043a672a47063baa453a253a043a6727642b3215321a4707540b265b06576848174a453a253a0435043708287428642714280426042524143214021)) = box29715_14_gram48_run0 := by decide +kernel

private def box29715_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram48_run0.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263))).map Grid.toRows)
private def box29715_14_gram48_run32 : Option (Grid 12) := box29715_14_gram48_run32Rows.map Grid.ofRows
private theorem box29715_14_gram48_run32_eq : (box29715_14_gram48_run0.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263)) = box29715_14_gram48_run32 := by decide +kernel

private def box29715_14_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram48_run32.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352))).map Grid.toRows)
private def box29715_14_gram48_run64 : Option (Grid 12) := box29715_14_gram48_run64Rows.map Grid.ofRows
private theorem box29715_14_gram48_run64_eq : (box29715_14_gram48_run32.bind (run row29715Orientation.signs 32 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352)) = box29715_14_gram48_run64 := by decide +kernel

private def box29715_14_gram48_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram48_run64.bind (run row29715Orientation.signs 4 0xb1626152b2919281))).map Grid.toRows)
private def box29715_14_gram48_run96 : Option (Grid 12) := box29715_14_gram48_run96Rows.map Grid.ofRows
private theorem box29715_14_gram48_run96_eq : (box29715_14_gram48_run64.bind (run row29715Orientation.signs 4 0xb1626152b2919281)) = box29715_14_gram48_run96 := by decide +kernel

private theorem box29715_14_gram48_run : box29715_14_gram46_right.bind (run row29715Orientation.signs 100 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263a253a543a043a672a47063baa453a253a043a6727642b3215321a4707540b265b06576848174a453a253a0435043708287428642714280426042524143214021) = box29715_14_gram48_run96 :=
  run_from_eq row29715Orientation.signs 32 68 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263a253a543a043a672a47063baa453a253a043a6727642b3215321a4707540b265b06576848174a453a253a0435043708287428642714280426042524143214021 box29715_14_gram48_run0_eq (run_from_eq row29715Orientation.signs 32 36 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263 box29715_14_gram48_run32_eq (run_from_eq row29715Orientation.signs 32 4 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352 box29715_14_gram48_run64_eq (box29715_14_gram48_run96_eq)))

def box29715_14_gram48 : Tree 12 := .close 100 0xb1626152b29192815271b261754161989186b1856185b865857481742174715475a3526375437382867276428532b891532163ba83b9a6b573a543a552636453a543b872b3526352b1525321b7a0a47063ba43a5b2655263a043a672b3215321b021a47063ba43a5b2655263a453a253a543a043a672b352b152b3215321a47063ba43a5b2655263a253a543a043a672a47063baa453a253a043a6727642b3215321a4707540b265b06576848174a453a253a0435043708287428642714280426042524143214021
private theorem box29715_14_gram48_checked : box29715_14_gram48.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram48_run (by decide +kernel)

def box29715_14_gram46 : Tree 12 := .split 12 0xa47053215021402171827082814280425241403143213210 2 4 (-98004267441841) box29715_14_gram47 box29715_14_gram48
private theorem box29715_14_gram46_checked : box29715_14_gram46.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram46_run box29715_14_gram46_left_eq box29715_14_gram46_right_eq box29715_14_gram47_checked box29715_14_gram48_checked

private def box29715_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram45_right.bind (run row29715Orientation.signs 32 0x312032a773a5a274735475a3a453a253a5437543524343725321a47073a55243a0434372a470754073a575847082804285324031532152435043437273a57584853253215021738243825241832143213210))).map Grid.toRows)
private def box29715_14_gram49_run0 : Option (Grid 12) := box29715_14_gram49_run0Rows.map Grid.ofRows
private theorem box29715_14_gram49_run0_eq : (box29715_14_gram45_right.bind (run row29715Orientation.signs 32 0x312032a773a5a274735475a3a453a253a5437543524343725321a47073a55243a0434372a470754073a575847082804285324031532152435043437273a57584853253215021738243825241832143213210)) = box29715_14_gram49_run0 := by decide +kernel

private def box29715_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram49_run0.bind (run row29715Orientation.signs 9 0x312032a773a5a274735475a3a453a253a543))).map Grid.toRows)
private def box29715_14_gram49_run32 : Option (Grid 12) := box29715_14_gram49_run32Rows.map Grid.ofRows
private theorem box29715_14_gram49_run32_eq : (box29715_14_gram49_run0.bind (run row29715Orientation.signs 9 0x312032a773a5a274735475a3a453a253a543)) = box29715_14_gram49_run32 := by decide +kernel

private theorem box29715_14_gram49_run : box29715_14_gram45_right.bind (run row29715Orientation.signs 41 0x312032a773a5a274735475a3a453a253a5437543524343725321a47073a55243a0434372a470754073a575847082804285324031532152435043437273a57584853253215021738243825241832143213210) = box29715_14_gram49_run32 :=
  run_from_eq row29715Orientation.signs 32 9 0x312032a773a5a274735475a3a453a253a5437543524343725321a47073a55243a0434372a470754073a575847082804285324031532152435043437273a57584853253215021738243825241832143213210 box29715_14_gram49_run0_eq (box29715_14_gram49_run32_eq)

def box29715_14_gram49 : Tree 12 := .close 41 0x312032a773a5a274735475a3a453a253a5437543524343725321a47073a55243a0434372a470754073a575847082804285324031532152435043437273a57584853253215021738243825241832143213210
private theorem box29715_14_gram49_checked : box29715_14_gram49.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram49_run (by decide +kernel)

def box29715_14_gram45 : Tree 12 := .split 1 0x8742 1 2 (77413779066878) box29715_14_gram46 box29715_14_gram49
private theorem box29715_14_gram45_checked : box29715_14_gram45.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram45_run box29715_14_gram45_left_eq box29715_14_gram45_right_eq box29715_14_gram46_checked box29715_14_gram49_checked

private def box29715_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram44_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241))).map Grid.toRows)
private def box29715_14_gram50_run0 : Option (Grid 12) := box29715_14_gram50_run0Rows.map Grid.ofRows
private theorem box29715_14_gram50_run0_eq : (box29715_14_gram44_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241)) = box29715_14_gram50_run0 := by decide +kernel

private theorem box29715_14_gram50_run : box29715_14_gram44_right.bind (run row29715Orientation.signs 6 0x52b6b26552b6b26587425241) = box29715_14_gram50_run0 :=
  box29715_14_gram50_run0_eq

private def box29715_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram50_run0 0 0 1 2 (77413779066878) false).map Grid.toRows)
private def box29715_14_gram50_left : Option (Grid 12) := box29715_14_gram50_leftRows.map Grid.ofRows
private theorem box29715_14_gram50_left_eq : splitChild? row29715Orientation.signs box29715_14_gram50_run0 0 0 1 2 (77413779066878) false = box29715_14_gram50_left := by decide +kernel

private def box29715_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram50_run0 0 0 1 2 (77413779066878) true).map Grid.toRows)
private def box29715_14_gram50_right : Option (Grid 12) := box29715_14_gram50_rightRows.map Grid.ofRows
private theorem box29715_14_gram50_right_eq : splitChild? row29715Orientation.signs box29715_14_gram50_run0 0 0 1 2 (77413779066878) true = box29715_14_gram50_right := by decide +kernel

private def box29715_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram50_left.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174a653a64371b26352b152b32183215321b02163ba52b6b265a6b27142b321a470a27052b6b265b065a25371827082634280426042524153214321502140213210))).map Grid.toRows)
private def box29715_14_gram51_run0 : Option (Grid 12) := box29715_14_gram51_run0Rows.map Grid.ofRows
private theorem box29715_14_gram51_run0_eq : (box29715_14_gram50_left.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174a653a64371b26352b152b32183215321b02163ba52b6b265a6b27142b321a470a27052b6b265b065a25371827082634280426042524153214321502140213210)) = box29715_14_gram51_run0 := by decide +kernel

private def box29715_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram51_run0.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174))).map Grid.toRows)
private def box29715_14_gram51_run32 : Option (Grid 12) := box29715_14_gram51_run32Rows.map Grid.ofRows
private theorem box29715_14_gram51_run32_eq : (box29715_14_gram51_run0.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174)) = box29715_14_gram51_run32 := by decide +kernel

private def box29715_14_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram51_run32.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352))).map Grid.toRows)
private def box29715_14_gram51_run64 : Option (Grid 12) := box29715_14_gram51_run64Rows.map Grid.ofRows
private theorem box29715_14_gram51_run64_eq : (box29715_14_gram51_run32.bind (run row29715Orientation.signs 32 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352)) = box29715_14_gram51_run64 := by decide +kernel

private def box29715_14_gram51_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram51_run64.bind (run row29715Orientation.signs 19 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2))).map Grid.toRows)
private def box29715_14_gram51_run96 : Option (Grid 12) := box29715_14_gram51_run96Rows.map Grid.ofRows
private theorem box29715_14_gram51_run96_eq : (box29715_14_gram51_run64.bind (run row29715Orientation.signs 19 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2)) = box29715_14_gram51_run96 := by decide +kernel

private theorem box29715_14_gram51_run : box29715_14_gram50_left.bind (run row29715Orientation.signs 115 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174a653a64371b26352b152b32183215321b02163ba52b6b265a6b27142b321a470a27052b6b265b065a25371827082634280426042524153214321502140213210) = box29715_14_gram51_run96 :=
  run_from_eq row29715Orientation.signs 32 83 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174a653a64371b26352b152b32183215321b02163ba52b6b265a6b27142b321a470a27052b6b265b065a25371827082634280426042524153214321502140213210 box29715_14_gram51_run0_eq (run_from_eq row29715Orientation.signs 32 51 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174 box29715_14_gram51_run32_eq (run_from_eq row29715Orientation.signs 32 19 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352 box29715_14_gram51_run64_eq (box29715_14_gram51_run96_eq)))

def box29715_14_gram51 : Tree 12 := .close 115 0x863286b1b891638132818371b82163ba83b973a5b1856185b365758485748174715475a371b2b3927382a67286726352b15287427642834276328532613292b1b89192814251b821532163ba83b964b573a5b365b265758481745263a25371b2a672b4726352b15276428532b821b421b321532163ba83b964b5b365b26581745263a6537653a25371b273826352b1527541b821b421b3215321b47063ba52b673a5b2658174a653a64371b26352b152b32183215321b02163ba52b6b265a6b27142b321a470a27052b6b265b065a25371827082634280426042524153214321502140213210
private theorem box29715_14_gram51_checked : box29715_14_gram51.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram51_run (by decide +kernel)

private def box29715_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram50_right.bind (run row29715Orientation.signs 32 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab2655263a65363baa653b321532163bab265a65363ba52b6b265b3215321a64052b6b265a47052b6b265b06573827082634280426042524183214321502140213210))).map Grid.toRows)
private def box29715_14_gram52_run0 : Option (Grid 12) := box29715_14_gram52_run0Rows.map Grid.ofRows
private theorem box29715_14_gram52_run0_eq : (box29715_14_gram50_right.bind (run row29715Orientation.signs 32 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab2655263a65363baa653b321532163bab265a65363ba52b6b265b3215321a64052b6b265a47052b6b265b06573827082634280426042524183214321502140213210)) = box29715_14_gram52_run0 := by decide +kernel

private def box29715_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram52_run0.bind (run row29715Orientation.signs 27 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab265))).map Grid.toRows)
private def box29715_14_gram52_run32 : Option (Grid 12) := box29715_14_gram52_run32Rows.map Grid.ofRows
private theorem box29715_14_gram52_run32_eq : (box29715_14_gram52_run0.bind (run row29715Orientation.signs 27 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab265)) = box29715_14_gram52_run32 := by decide +kernel

private theorem box29715_14_gram52_run : box29715_14_gram50_right.bind (run row29715Orientation.signs 59 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab2655263a65363baa653b321532163bab265a65363ba52b6b265b3215321a64052b6b265a47052b6b265b06573827082634280426042524183214321502140213210) = box29715_14_gram52_run32 :=
  run_from_eq row29715Orientation.signs 32 27 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab2655263a65363baa653b321532163bab265a65363ba52b6b265b3215321a64052b6b265a47052b6b265b06573827082634280426042524183214321502140213210 box29715_14_gram52_run0_eq (box29715_14_gram52_run32_eq)

private def box29715_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram52_run32 0 0 2 4 (-78539154445201) false).map Grid.toRows)
private def box29715_14_gram52_left : Option (Grid 12) := box29715_14_gram52_leftRows.map Grid.ofRows
private theorem box29715_14_gram52_left_eq : splitChild? row29715Orientation.signs box29715_14_gram52_run32 0 0 2 4 (-78539154445201) false = box29715_14_gram52_left := by decide +kernel

private def box29715_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram52_run32 0 0 2 4 (-78539154445201) true).map Grid.toRows)
private def box29715_14_gram52_right : Option (Grid 12) := box29715_14_gram52_rightRows.map Grid.ofRows
private theorem box29715_14_gram52_right_eq : splitChild? row29715Orientation.signs box29715_14_gram52_run32 0 0 2 4 (-78539154445201) true = box29715_14_gram52_right := by decide +kernel

private def box29715_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram52_left.bind (run row29715Orientation.signs 32 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321532163bab2655263a253b352b321532163bab2655263a672b352b321532163bab2655263a253a672b321532163bab265a253a672874276425241b3214321a270))).map Grid.toRows)
private def box29715_14_gram53_run0 : Option (Grid 12) := box29715_14_gram53_run0Rows.map Grid.ofRows
private theorem box29715_14_gram53_run0_eq : (box29715_14_gram52_left.bind (run row29715Orientation.signs 32 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321532163bab2655263a253b352b321532163bab2655263a672b352b321532163bab2655263a253a672b321532163bab265a253a672874276425241b3214321a270)) = box29715_14_gram53_run0 := by decide +kernel

private def box29715_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram53_run0.bind (run row29715Orientation.signs 25 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321))).map Grid.toRows)
private def box29715_14_gram53_run32 : Option (Grid 12) := box29715_14_gram53_run32Rows.map Grid.ofRows
private theorem box29715_14_gram53_run32_eq : (box29715_14_gram53_run0.bind (run row29715Orientation.signs 25 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321)) = box29715_14_gram53_run32 := by decide +kernel

private theorem box29715_14_gram53_run : box29715_14_gram52_left.bind (run row29715Orientation.signs 57 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321532163bab2655263a253b352b321532163bab2655263a672b352b321532163bab2655263a253a672b321532163bab265a253a672874276425241b3214321a270) = box29715_14_gram53_run32 :=
  run_from_eq row29715Orientation.signs 32 25 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321532163bab2655263a253b352b321532163bab2655263a672b352b321532163bab2655263a253a672b321532163bab265a253a672874276425241b3214321a270 box29715_14_gram53_run0_eq (box29715_14_gram53_run32_eq)

def box29715_14_gram53 : Tree 12 := .close 57 0x705475a37053754350437082437240315321502173a55263754352434372532163ba73a575845263a672b35280428532b321532163bab2655263a253b352b321532163bab2655263a672b352b321532163bab2655263a253a672b321532163bab265a253a672874276425241b3214321a270
private theorem box29715_14_gram53_checked : box29715_14_gram53.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram53_run (by decide +kernel)

private def box29715_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram52_right.bind (run row29715Orientation.signs 32 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b09352636453a043a672b3526352903292817541b3215321b021a47063ba52b6b2655263a453a253a0437082a672874276427142804271325241b321532143214021a270))).map Grid.toRows)
private def box29715_14_gram54_run0 : Option (Grid 12) := box29715_14_gram54_run0Rows.map Grid.ofRows
private theorem box29715_14_gram54_run0_eq : (box29715_14_gram52_right.bind (run row29715Orientation.signs 32 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b09352636453a043a672b3526352903292817541b3215321b021a47063ba52b6b2655263a453a253a0437082a672874276427142804271325241b321532143214021a270)) = box29715_14_gram54_run0 := by decide +kernel

private def box29715_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram54_run0.bind (run row29715Orientation.signs 32 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b0935263))).map Grid.toRows)
private def box29715_14_gram54_run32 : Option (Grid 12) := box29715_14_gram54_run32Rows.map Grid.ofRows
private theorem box29715_14_gram54_run32_eq : (box29715_14_gram54_run0.bind (run row29715Orientation.signs 32 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b0935263)) = box29715_14_gram54_run32 := by decide +kernel

private def box29715_14_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram54_run32.bind (run row29715Orientation.signs 3 0xb2939283b382))).map Grid.toRows)
private def box29715_14_gram54_run64 : Option (Grid 12) := box29715_14_gram54_run64Rows.map Grid.ofRows
private theorem box29715_14_gram54_run64_eq : (box29715_14_gram54_run32.bind (run row29715Orientation.signs 3 0xb2939283b382)) = box29715_14_gram54_run64 := by decide +kernel

private theorem box29715_14_gram54_run : box29715_14_gram52_right.bind (run row29715Orientation.signs 67 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b09352636453a043a672b3526352903292817541b3215321b021a47063ba52b6b2655263a453a253a0437082a672874276427142804271325241b321532143214021a270) = box29715_14_gram54_run64 :=
  run_from_eq row29715Orientation.signs 32 35 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b09352636453a043a672b3526352903292817541b3215321b021a47063ba52b6b2655263a453a253a0437082a672874276427142804271325241b321532143214021a270 box29715_14_gram54_run0_eq (run_from_eq row29715Orientation.signs 32 3 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b0935263 box29715_14_gram54_run32_eq (box29715_14_gram54_run64_eq))

def box29715_14_gram54 : Tree 12 := .close 67 0xb2939283b382b8728372b732b891b32183b973a5b365b265b165758481748563526371b2b87286726352b152615276427632853261325321b7a063ba73a5b365b265b09352636453a043a672b3526352903292817541b3215321b021a47063ba52b6b2655263a453a253a0437082a672874276427142804271325241b321532143214021a270
private theorem box29715_14_gram54_checked : box29715_14_gram54.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram54_run (by decide +kernel)

def box29715_14_gram52 : Tree 12 := .split 59 0x63ba73a5b26576845263a653a2538632b321532163bab2655263a653b321532163bab2655263a653532163ba5263a653b32163bab2655263a65363baa653b321532163bab265a65363ba52b6b265b3215321a64052b6b265a47052b6b265b06573827082634280426042524183214321502140213210 2 4 (-78539154445201) box29715_14_gram53 box29715_14_gram54
private theorem box29715_14_gram52_checked : box29715_14_gram52.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram52_run box29715_14_gram52_left_eq box29715_14_gram52_right_eq box29715_14_gram53_checked box29715_14_gram54_checked

def box29715_14_gram50 : Tree 12 := .split 6 0x52b6b26552b6b26587425241 1 2 (77413779066878) box29715_14_gram51 box29715_14_gram52
private theorem box29715_14_gram50_checked : box29715_14_gram50.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram50_run box29715_14_gram50_left_eq box29715_14_gram50_right_eq box29715_14_gram51_checked box29715_14_gram52_checked

def box29715_14_gram44 : Tree 12 := .split 3 0x803263203210 2 4 (-88271710943521) box29715_14_gram45 box29715_14_gram50
private theorem box29715_14_gram44_checked : box29715_14_gram44.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram44_run box29715_14_gram44_left_eq box29715_14_gram44_right_eq box29715_14_gram45_checked box29715_14_gram50_checked

def box29715_14_gram32 : Tree 12 := .split 0 0x0 1 2 (61567976695786) box29715_14_gram33 box29715_14_gram44
private theorem box29715_14_gram32_checked : box29715_14_gram32.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram32_run box29715_14_gram32_left_eq box29715_14_gram32_right_eq box29715_14_gram33_checked box29715_14_gram44_checked

private def box29715_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram31_right.bind (run row29715Orientation.signs 2 0x42878742))).map Grid.toRows)
private def box29715_14_gram55_run0 : Option (Grid 12) := box29715_14_gram55_run0Rows.map Grid.ofRows
private theorem box29715_14_gram55_run0_eq : (box29715_14_gram31_right.bind (run row29715Orientation.signs 2 0x42878742)) = box29715_14_gram55_run0 := by decide +kernel

private theorem box29715_14_gram55_run : box29715_14_gram31_right.bind (run row29715Orientation.signs 2 0x42878742) = box29715_14_gram55_run0 :=
  box29715_14_gram55_run0_eq

def box29715_14_gram55 : Tree 12 := .close 2 0x42878742
private theorem box29715_14_gram55_checked : box29715_14_gram55.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram31_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram55_run (by decide +kernel)

def box29715_14_gram31 : Tree 12 := .split 0 0x0 2 4 (-68806597946881) box29715_14_gram32 box29715_14_gram55
private theorem box29715_14_gram31_checked : box29715_14_gram31.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box29715_14_gram31_run box29715_14_gram31_left_eq box29715_14_gram31_right_eq box29715_14_gram32_checked box29715_14_gram55_checked

private def box29715_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram30_right.bind (run row29715Orientation.signs 19 0x7382708280318321213032108132803283212130321021303210213032102130321021303210))).map Grid.toRows)
private def box29715_14_gram56_run0 : Option (Grid 12) := box29715_14_gram56_run0Rows.map Grid.ofRows
private theorem box29715_14_gram56_run0_eq : (box29715_14_gram30_right.bind (run row29715Orientation.signs 19 0x7382708280318321213032108132803283212130321021303210213032102130321021303210)) = box29715_14_gram56_run0 := by decide +kernel

private theorem box29715_14_gram56_run : box29715_14_gram30_right.bind (run row29715Orientation.signs 19 0x7382708280318321213032108132803283212130321021303210213032102130321021303210) = box29715_14_gram56_run0 :=
  box29715_14_gram56_run0_eq

private def box29715_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram56_run0 0 0 2 4 (-71081562217308) false).map Grid.toRows)
private def box29715_14_gram56_left : Option (Grid 12) := box29715_14_gram56_leftRows.map Grid.ofRows
private theorem box29715_14_gram56_left_eq : splitChild? row29715Orientation.signs box29715_14_gram56_run0 0 0 2 4 (-71081562217308) false = box29715_14_gram56_left := by decide +kernel

private def box29715_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_14_gram56_run0 0 0 2 4 (-71081562217308) true).map Grid.toRows)
private def box29715_14_gram56_right : Option (Grid 12) := box29715_14_gram56_rightRows.map Grid.ofRows
private theorem box29715_14_gram56_right_eq : splitChild? row29715Orientation.signs box29715_14_gram56_run0 0 0 2 4 (-71081562217308) true = box29715_14_gram56_right := by decide +kernel

private def box29715_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram56_left.bind (run row29715Orientation.signs 16 0x7532537175415231713053a773a575848571715475a371828532532171845241))).map Grid.toRows)
private def box29715_14_gram57_run0 : Option (Grid 12) := box29715_14_gram57_run0Rows.map Grid.ofRows
private theorem box29715_14_gram57_run0_eq : (box29715_14_gram56_left.bind (run row29715Orientation.signs 16 0x7532537175415231713053a773a575848571715475a371828532532171845241)) = box29715_14_gram57_run0 := by decide +kernel

private theorem box29715_14_gram57_run : box29715_14_gram56_left.bind (run row29715Orientation.signs 16 0x7532537175415231713053a773a575848571715475a371828532532171845241) = box29715_14_gram57_run0 :=
  box29715_14_gram57_run0_eq

def box29715_14_gram57 : Tree 12 := .close 16 0x7532537175415231713053a773a575848571715475a371828532532171845241
private theorem box29715_14_gram57_checked : box29715_14_gram57.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram56_left = true :=
  Tree.checkToFrom_close_eq box29715_14_gram57_run (by decide +kernel)

private def box29715_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_14_gram56_right.bind (run row29715Orientation.signs 3 0x874242878742))).map Grid.toRows)
private def box29715_14_gram58_run0 : Option (Grid 12) := box29715_14_gram58_run0Rows.map Grid.ofRows
private theorem box29715_14_gram58_run0_eq : (box29715_14_gram56_right.bind (run row29715Orientation.signs 3 0x874242878742)) = box29715_14_gram58_run0 := by decide +kernel

private theorem box29715_14_gram58_run : box29715_14_gram56_right.bind (run row29715Orientation.signs 3 0x874242878742) = box29715_14_gram58_run0 :=
  box29715_14_gram58_run0_eq

def box29715_14_gram58 : Tree 12 := .close 3 0x874242878742
private theorem box29715_14_gram58_checked : box29715_14_gram58.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box29715_14_gram58_run (by decide +kernel)

def box29715_14_gram56 : Tree 12 := .split 19 0x7382708280318321213032108132803283212130321021303210213032102130321021303210 2 4 (-71081562217308) box29715_14_gram57 box29715_14_gram58
private theorem box29715_14_gram56_checked : box29715_14_gram56.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram56_run box29715_14_gram56_left_eq box29715_14_gram56_right_eq box29715_14_gram57_checked box29715_14_gram58_checked

def box29715_14_gram30 : Tree 12 := .split 1 0x8742 1 2 (93259581437970) box29715_14_gram31 box29715_14_gram56
theorem box29715_14_gram30_checked : box29715_14_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_14_gram30_run box29715_14_gram30_left_eq box29715_14_gram30_right_eq box29715_14_gram31_checked box29715_14_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
