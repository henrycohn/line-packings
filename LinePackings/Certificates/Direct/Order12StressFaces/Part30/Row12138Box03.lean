module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12138 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12138_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12138Pattern row12138Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12138_3_start : Option (Grid 12) := box12138_3_startRows.map Grid.ofRows
private theorem box12138_3_start_eq : (some (angleStart row12138Pattern row12138Cuts (206373934487043, 206743370393976))) = box12138_3_start := by decide +kernel

private def box12138_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_start.bind (run row12138Orientation.signs 32 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b276603292714031213043103210219772b6b2769271403121303210219772b642a6b276439192712130321096a764a761a772b6b27686b592b5b194a9749174b17365b2))).map Grid.toRows)
private def box12138_3_gram0_run0 : Option (Grid 12) := box12138_3_gram0_run0Rows.map Grid.ofRows
private theorem box12138_3_gram0_run0_eq : (box12138_3_start.bind (run row12138Orientation.signs 32 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b276603292714031213043103210219772b6b2769271403121303210219772b642a6b276439192712130321096a764a761a772b6b27686b592b5b194a9749174b17365b2)) = box12138_3_gram0_run0 := by decide +kernel

private def box12138_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram0_run0.bind (run row12138Orientation.signs 21 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b2766032))).map Grid.toRows)
private def box12138_3_gram0_run32 : Option (Grid 12) := box12138_3_gram0_run32Rows.map Grid.ofRows
private theorem box12138_3_gram0_run32_eq : (box12138_3_gram0_run0.bind (run row12138Orientation.signs 21 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b2766032)) = box12138_3_gram0_run32 := by decide +kernel

private theorem box12138_3_gram0_run : box12138_3_start.bind (run row12138Orientation.signs 53 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b276603292714031213043103210219772b6b2769271403121303210219772b642a6b276439192712130321096a764a761a772b6b27686b592b5b194a9749174b17365b2) = box12138_3_gram0_run32 :=
  run_from_eq row12138Orientation.signs 32 21 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b276603292714031213043103210219772b6b2769271403121303210219772b642a6b276439192712130321096a764a761a772b6b27686b592b5b194a9749174b17365b2 box12138_3_gram0_run0_eq (box12138_3_gram0_run32_eq)

private def box12138_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram0_run32 0 0 8 10 (-111771808489332) false).map Grid.toRows)
private def box12138_3_gram0_left : Option (Grid 12) := box12138_3_gram0_leftRows.map Grid.ofRows
private theorem box12138_3_gram0_left_eq : splitChild? row12138Orientation.signs box12138_3_gram0_run32 0 0 8 10 (-111771808489332) false = box12138_3_gram0_left := by decide +kernel

private def box12138_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram0_run32 0 0 8 10 (-111771808489332) true).map Grid.toRows)
private def box12138_3_gram0_right : Option (Grid 12) := box12138_3_gram0_rightRows.map Grid.ofRows
private theorem box12138_3_gram0_right_eq : splitChild? row12138Orientation.signs box12138_3_gram0_run32 0 0 8 10 (-111771808489332) true = box12138_3_gram0_right := by decide +kernel

private def box12138_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram0_left.bind (run row12138Orientation.signs 32 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9b4a981a961a995b8a197a9b684a686a4603296714031849086404310321086ba64bab4a861a7a197a9b684a6a985967190414031849095802130612043103210))).map Grid.toRows)
private def box12138_3_gram1_run0 : Option (Grid 12) := box12138_3_gram1_run0Rows.map Grid.ofRows
private theorem box12138_3_gram1_run0_eq : (box12138_3_gram0_left.bind (run row12138Orientation.signs 32 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9b4a981a961a995b8a197a9b684a686a4603296714031849086404310321086ba64bab4a861a7a197a9b684a6a985967190414031849095802130612043103210)) = box12138_3_gram1_run0 := by decide +kernel

private def box12138_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram1_run0.bind (run row12138Orientation.signs 18 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9))).map Grid.toRows)
private def box12138_3_gram1_run32 : Option (Grid 12) := box12138_3_gram1_run32Rows.map Grid.ofRows
private theorem box12138_3_gram1_run32_eq : (box12138_3_gram1_run0.bind (run row12138Orientation.signs 18 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9)) = box12138_3_gram1_run32 := by decide +kernel

private theorem box12138_3_gram1_run : box12138_3_gram0_left.bind (run row12138Orientation.signs 50 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9b4a981a961a995b8a197a9b684a686a4603296714031849086404310321086ba64bab4a861a7a197a9b684a6a985967190414031849095802130612043103210) = box12138_3_gram1_run32 :=
  run_from_eq row12138Orientation.signs 32 18 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9b4a981a961a995b8a197a9b684a686a4603296714031849086404310321086ba64bab4a861a7a197a9b684a6a985967190414031849095802130612043103210 box12138_3_gram1_run0_eq (box12138_3_gram1_run32_eq)

def box12138_3_gram1 : Tree 12 := .close 50 0xa685a8658674a8646592956284919671867192719761726187418640612096ba74ba64b9b4a981a961a995b8a197a9b684a686a4603296714031849086404310321086ba64bab4a861a7a197a9b684a6a985967190414031849095802130612043103210
private theorem box12138_3_gram1_checked : box12138_3_gram1.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12138_3_gram1_run (by decide +kernel)

private def box12138_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram0_right.bind (run row12138Orientation.signs 14 0xb4328490958061a74297a074927190414031213043103210a1b7b132))).map Grid.toRows)
private def box12138_3_gram2_run0 : Option (Grid 12) := box12138_3_gram2_run0Rows.map Grid.ofRows
private theorem box12138_3_gram2_run0_eq : (box12138_3_gram0_right.bind (run row12138Orientation.signs 14 0xb4328490958061a74297a074927190414031213043103210a1b7b132)) = box12138_3_gram2_run0 := by decide +kernel

private theorem box12138_3_gram2_run : box12138_3_gram0_right.bind (run row12138Orientation.signs 14 0xb4328490958061a74297a074927190414031213043103210a1b7b132) = box12138_3_gram2_run0 :=
  box12138_3_gram2_run0_eq

private def box12138_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram2_run0 0 0 8 11 (-110137180635803) false).map Grid.toRows)
private def box12138_3_gram2_left : Option (Grid 12) := box12138_3_gram2_leftRows.map Grid.ofRows
private theorem box12138_3_gram2_left_eq : splitChild? row12138Orientation.signs box12138_3_gram2_run0 0 0 8 11 (-110137180635803) false = box12138_3_gram2_left := by decide +kernel

private def box12138_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram2_run0 0 0 8 11 (-110137180635803) true).map Grid.toRows)
private def box12138_3_gram2_right : Option (Grid 12) := box12138_3_gram2_rightRows.map Grid.ofRows
private theorem box12138_3_gram2_right_eq : splitChild? row12138Orientation.signs box12138_3_gram2_run0 0 0 8 11 (-110137180635803) true = box12138_3_gram2_right := by decide +kernel

private def box12138_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram2_left.bind (run row12138Orientation.signs 1 0xb598))).map Grid.toRows)
private def box12138_3_gram3_run0 : Option (Grid 12) := box12138_3_gram3_run0Rows.map Grid.ofRows
private theorem box12138_3_gram3_run0_eq : (box12138_3_gram2_left.bind (run row12138Orientation.signs 1 0xb598)) = box12138_3_gram3_run0 := by decide +kernel

private theorem box12138_3_gram3_run : box12138_3_gram2_left.bind (run row12138Orientation.signs 1 0xb598) = box12138_3_gram3_run0 :=
  box12138_3_gram3_run0_eq

def box12138_3_gram3 : Tree 12 := .close 1 0xb598
private theorem box12138_3_gram3_checked : box12138_3_gram3.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12138_3_gram3_run (by decide +kernel)

private theorem box12138_3_gram4_run : box12138_3_gram2_right.bind (run row12138Orientation.signs 0 0x0) = box12138_3_gram2_right :=
  run_from_zero row12138Orientation.signs 0 box12138_3_gram2_right

private def box12138_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram2_right 0 0 8 10 (-66459204981056) false).map Grid.toRows)
private def box12138_3_gram4_left : Option (Grid 12) := box12138_3_gram4_leftRows.map Grid.ofRows
private theorem box12138_3_gram4_left_eq : splitChild? row12138Orientation.signs box12138_3_gram2_right 0 0 8 10 (-66459204981056) false = box12138_3_gram4_left := by decide +kernel

private def box12138_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram2_right 0 0 8 10 (-66459204981056) true).map Grid.toRows)
private def box12138_3_gram4_right : Option (Grid 12) := box12138_3_gram4_rightRows.map Grid.ofRows
private theorem box12138_3_gram4_right_eq : splitChild? row12138Orientation.signs box12138_3_gram2_right 0 0 8 10 (-66459204981056) true = box12138_3_gram4_right := by decide +kernel

private def box12138_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba))).map Grid.toRows)
private def box12138_3_gram5_run0 : Option (Grid 12) := box12138_3_gram5_run0Rows.map Grid.ofRows
private theorem box12138_3_gram5_run0_eq : (box12138_3_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba)) = box12138_3_gram5_run0 := by decide +kernel

private theorem box12138_3_gram5_run : box12138_3_gram4_left.bind (run row12138Orientation.signs 3 0x819484a686ba) = box12138_3_gram5_run0 :=
  box12138_3_gram5_run0_eq

private def box12138_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram5_run0 0 0 8 11 (-65641891054292) false).map Grid.toRows)
private def box12138_3_gram5_left : Option (Grid 12) := box12138_3_gram5_leftRows.map Grid.ofRows
private theorem box12138_3_gram5_left_eq : splitChild? row12138Orientation.signs box12138_3_gram5_run0 0 0 8 11 (-65641891054292) false = box12138_3_gram5_left := by decide +kernel

private def box12138_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram5_run0 0 0 8 11 (-65641891054292) true).map Grid.toRows)
private def box12138_3_gram5_right : Option (Grid 12) := box12138_3_gram5_rightRows.map Grid.ofRows
private theorem box12138_3_gram5_right_eq : splitChild? row12138Orientation.signs box12138_3_gram5_run0 0 0 8 11 (-65641891054292) true = box12138_3_gram5_right := by decide +kernel

private def box12138_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198))).map Grid.toRows)
private def box12138_3_gram6_run0 : Option (Grid 12) := box12138_3_gram6_run0Rows.map Grid.ofRows
private theorem box12138_3_gram6_run0_eq : (box12138_3_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198)) = box12138_3_gram6_run0 := by decide +kernel

private theorem box12138_3_gram6_run : box12138_3_gram5_left.bind (run row12138Orientation.signs 8 0x91848174849187ba84b981b9b4a8b198) = box12138_3_gram6_run0 :=
  box12138_3_gram6_run0_eq

def box12138_3_gram6 : Tree 12 := .close 8 0x91848174849187ba84b981b9b4a8b198
private theorem box12138_3_gram6_checked : box12138_3_gram6.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12138_3_gram6_run (by decide +kernel)

private def box12138_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram5_right.bind (run row12138Orientation.signs 8 0x649796716120603263a7a38587ba53b8))).map Grid.toRows)
private def box12138_3_gram7_run0 : Option (Grid 12) := box12138_3_gram7_run0Rows.map Grid.ofRows
private theorem box12138_3_gram7_run0_eq : (box12138_3_gram5_right.bind (run row12138Orientation.signs 8 0x649796716120603263a7a38587ba53b8)) = box12138_3_gram7_run0 := by decide +kernel

private theorem box12138_3_gram7_run : box12138_3_gram5_right.bind (run row12138Orientation.signs 8 0x649796716120603263a7a38587ba53b8) = box12138_3_gram7_run0 :=
  box12138_3_gram7_run0_eq

private def box12138_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram7_run0 0 0 8 10 (-89115506735194) false).map Grid.toRows)
private def box12138_3_gram7_left : Option (Grid 12) := box12138_3_gram7_leftRows.map Grid.ofRows
private theorem box12138_3_gram7_left_eq : splitChild? row12138Orientation.signs box12138_3_gram7_run0 0 0 8 10 (-89115506735194) false = box12138_3_gram7_left := by decide +kernel

private def box12138_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram7_run0 0 0 8 10 (-89115506735194) true).map Grid.toRows)
private def box12138_3_gram7_right : Option (Grid 12) := box12138_3_gram7_rightRows.map Grid.ofRows
private theorem box12138_3_gram7_right_eq : splitChild? row12138Orientation.signs box12138_3_gram7_run0 0 0 8 10 (-89115506735194) true = box12138_3_gram7_right := by decide +kernel

private def box12138_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram7_left.bind (run row12138Orientation.signs 11 0x642042b9b4a642a660846480864086bab4a886a784a6))).map Grid.toRows)
private def box12138_3_gram8_run0 : Option (Grid 12) := box12138_3_gram8_run0Rows.map Grid.ofRows
private theorem box12138_3_gram8_run0_eq : (box12138_3_gram7_left.bind (run row12138Orientation.signs 11 0x642042b9b4a642a660846480864086bab4a886a784a6)) = box12138_3_gram8_run0 := by decide +kernel

private theorem box12138_3_gram8_run : box12138_3_gram7_left.bind (run row12138Orientation.signs 11 0x642042b9b4a642a660846480864086bab4a886a784a6) = box12138_3_gram8_run0 :=
  box12138_3_gram8_run0_eq

def box12138_3_gram8 : Tree 12 := .close 11 0x642042b9b4a642a660846480864086bab4a886a784a6
private theorem box12138_3_gram8_checked : box12138_3_gram8.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12138_3_gram8_run (by decide +kernel)

private def box12138_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram7_right.bind (run row12138Orientation.signs 9 0x431040868064642060a884a686ba86a7a085))).map Grid.toRows)
private def box12138_3_gram9_run0 : Option (Grid 12) := box12138_3_gram9_run0Rows.map Grid.ofRows
private theorem box12138_3_gram9_run0_eq : (box12138_3_gram7_right.bind (run row12138Orientation.signs 9 0x431040868064642060a884a686ba86a7a085)) = box12138_3_gram9_run0 := by decide +kernel

private theorem box12138_3_gram9_run : box12138_3_gram7_right.bind (run row12138Orientation.signs 9 0x431040868064642060a884a686ba86a7a085) = box12138_3_gram9_run0 :=
  box12138_3_gram9_run0_eq

def box12138_3_gram9 : Tree 12 := .close 9 0x431040868064642060a884a686ba86a7a085
private theorem box12138_3_gram9_checked : box12138_3_gram9.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram7_right = true :=
  Tree.checkToFrom_close_eq box12138_3_gram9_run (by decide +kernel)

def box12138_3_gram7 : Tree 12 := .split 8 0x649796716120603263a7a38587ba53b8 8 10 (-89115506735194) box12138_3_gram8 box12138_3_gram9
private theorem box12138_3_gram7_checked : box12138_3_gram7.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12138_3_gram7_run box12138_3_gram7_left_eq box12138_3_gram7_right_eq box12138_3_gram8_checked box12138_3_gram9_checked

def box12138_3_gram5 : Tree 12 := .split 3 0x819484a686ba 8 11 (-65641891054292) box12138_3_gram6 box12138_3_gram7
private theorem box12138_3_gram5_checked : box12138_3_gram5.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box12138_3_gram5_run box12138_3_gram5_left_eq box12138_3_gram5_right_eq box12138_3_gram6_checked box12138_3_gram7_checked

private def box12138_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram4_right.bind (run row12138Orientation.signs 2 0x6120a085))).map Grid.toRows)
private def box12138_3_gram10_run0 : Option (Grid 12) := box12138_3_gram10_run0Rows.map Grid.ofRows
private theorem box12138_3_gram10_run0_eq : (box12138_3_gram4_right.bind (run row12138Orientation.signs 2 0x6120a085)) = box12138_3_gram10_run0 := by decide +kernel

private theorem box12138_3_gram10_run : box12138_3_gram4_right.bind (run row12138Orientation.signs 2 0x6120a085) = box12138_3_gram10_run0 :=
  box12138_3_gram10_run0_eq

private def box12138_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram10_run0 0 0 8 11 (-65641891054292) false).map Grid.toRows)
private def box12138_3_gram10_left : Option (Grid 12) := box12138_3_gram10_leftRows.map Grid.ofRows
private theorem box12138_3_gram10_left_eq : splitChild? row12138Orientation.signs box12138_3_gram10_run0 0 0 8 11 (-65641891054292) false = box12138_3_gram10_left := by decide +kernel

private def box12138_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12138Orientation.signs box12138_3_gram10_run0 0 0 8 11 (-65641891054292) true).map Grid.toRows)
private def box12138_3_gram10_right : Option (Grid 12) := box12138_3_gram10_rightRows.map Grid.ofRows
private theorem box12138_3_gram10_right_eq : splitChild? row12138Orientation.signs box12138_3_gram10_run0 0 0 8 11 (-65641891054292) true = box12138_3_gram10_right := by decide +kernel

private def box12138_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram10_left.bind (run row12138Orientation.signs 7 0x61b9b1988194965284b981b995b8))).map Grid.toRows)
private def box12138_3_gram11_run0 : Option (Grid 12) := box12138_3_gram11_run0Rows.map Grid.ofRows
private theorem box12138_3_gram11_run0_eq : (box12138_3_gram10_left.bind (run row12138Orientation.signs 7 0x61b9b1988194965284b981b995b8)) = box12138_3_gram11_run0 := by decide +kernel

private theorem box12138_3_gram11_run : box12138_3_gram10_left.bind (run row12138Orientation.signs 7 0x61b9b1988194965284b981b995b8) = box12138_3_gram11_run0 :=
  box12138_3_gram11_run0_eq

def box12138_3_gram11 : Tree 12 := .close 7 0x61b9b1988194965284b981b995b8
private theorem box12138_3_gram11_checked : box12138_3_gram11.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram10_left = true :=
  Tree.checkToFrom_close_eq box12138_3_gram11_run (by decide +kernel)

private def box12138_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12138_3_gram10_right.bind (run row12138Orientation.signs 13 0x431043ba4086b47686a3642086baa3b860a886a7a38587ba53b8))).map Grid.toRows)
private def box12138_3_gram12_run0 : Option (Grid 12) := box12138_3_gram12_run0Rows.map Grid.ofRows
private theorem box12138_3_gram12_run0_eq : (box12138_3_gram10_right.bind (run row12138Orientation.signs 13 0x431043ba4086b47686a3642086baa3b860a886a7a38587ba53b8)) = box12138_3_gram12_run0 := by decide +kernel

private theorem box12138_3_gram12_run : box12138_3_gram10_right.bind (run row12138Orientation.signs 13 0x431043ba4086b47686a3642086baa3b860a886a7a38587ba53b8) = box12138_3_gram12_run0 :=
  box12138_3_gram12_run0_eq

def box12138_3_gram12 : Tree 12 := .close 13 0x431043ba4086b47686a3642086baa3b860a886a7a38587ba53b8
private theorem box12138_3_gram12_checked : box12138_3_gram12.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box12138_3_gram12_run (by decide +kernel)

def box12138_3_gram10 : Tree 12 := .split 2 0x6120a085 8 11 (-65641891054292) box12138_3_gram11 box12138_3_gram12
private theorem box12138_3_gram10_checked : box12138_3_gram10.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box12138_3_gram10_run box12138_3_gram10_left_eq box12138_3_gram10_right_eq box12138_3_gram11_checked box12138_3_gram12_checked

def box12138_3_gram4 : Tree 12 := .split 0 0x0 8 10 (-66459204981056) box12138_3_gram5 box12138_3_gram10
private theorem box12138_3_gram4_checked : box12138_3_gram4.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12138_3_gram4_run box12138_3_gram4_left_eq box12138_3_gram4_right_eq box12138_3_gram5_checked box12138_3_gram10_checked

def box12138_3_gram2 : Tree 12 := .split 14 0xb4328490958061a74297a074927190414031213043103210a1b7b132 8 11 (-110137180635803) box12138_3_gram3 box12138_3_gram4
private theorem box12138_3_gram2_checked : box12138_3_gram2.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12138_3_gram2_run box12138_3_gram2_left_eq box12138_3_gram2_right_eq box12138_3_gram3_checked box12138_3_gram4_checked

def box12138_3_gram0 : Tree 12 := .split 53 0x9041603240312130431032106497219772b6b2769671927140312130612043103210219772b6b276603292714031213043103210219772b6b2769271403121303210219772b642a6b276439192712130321096a764a761a772b6b27686b592b5b194a9749174b17365b2 8 10 (-111771808489332) box12138_3_gram1 box12138_3_gram2
private theorem box12138_3_gram0_checked : box12138_3_gram0.checkToFrom row12138Orientation.signs (fun _ => false) box12138_3_start = true :=
  Tree.checkToFrom_split_eq box12138_3_gram0_run box12138_3_gram0_left_eq box12138_3_gram0_right_eq box12138_3_gram1_checked box12138_3_gram2_checked

def box12138_3 : CoherenceTree 12 := .box box12138_3_gram0

theorem box12138_3_checked : box12138_3.withAngles row12138Pattern row12138Orientation.signs row12138Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12138Pattern) (s := row12138Orientation.signs) (cuts := row12138Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12138_3_gram0)
    box12138_3_start_eq box12138_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
