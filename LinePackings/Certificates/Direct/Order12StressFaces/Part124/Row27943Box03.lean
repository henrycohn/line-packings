module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27943 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27943_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27943Pattern row27943Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box27943_3_start : Option (Grid 12) := box27943_3_startRows.map Grid.ofRows
private theorem box27943_3_start_eq : (some (angleStart row27943Pattern row27943Cuts (204896190859312, 205265626766245))) = box27943_3_start := by decide +kernel

private def box27943_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_start.bind (run row27943Orientation.signs 12 0xa253321021303210213032102130321091a3213063a9a395))).map Grid.toRows)
private def box27943_3_gram0_run0 : Option (Grid 12) := box27943_3_gram0_run0Rows.map Grid.ofRows
private theorem box27943_3_gram0_run0_eq : (box27943_3_start.bind (run row27943Orientation.signs 12 0xa253321021303210213032102130321091a3213063a9a395)) = box27943_3_gram0_run0 := by decide +kernel

private theorem box27943_3_gram0_run : box27943_3_start.bind (run row27943Orientation.signs 12 0xa253321021303210213032102130321091a3213063a9a395) = box27943_3_gram0_run0 :=
  box27943_3_gram0_run0_eq

private def box27943_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram0_run0 0 0 3 11 (-111046945961444) false).map Grid.toRows)
private def box27943_3_gram0_left : Option (Grid 12) := box27943_3_gram0_leftRows.map Grid.ofRows
private theorem box27943_3_gram0_left_eq : splitChild? row27943Orientation.signs box27943_3_gram0_run0 0 0 3 11 (-111046945961444) false = box27943_3_gram0_left := by decide +kernel

private def box27943_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram0_run0 0 0 3 11 (-111046945961444) true).map Grid.toRows)
private def box27943_3_gram0_right : Option (Grid 12) := box27943_3_gram0_rightRows.map Grid.ofRows
private theorem box27943_3_gram0_right_eq : splitChild? row27943Orientation.signs box27943_3_gram0_run0 0 0 3 11 (-111046945961444) true = box27943_3_gram0_right := by decide +kernel

private def box27943_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3))).map Grid.toRows)
private def box27943_3_gram1_run0 : Option (Grid 12) := box27943_3_gram1_run0Rows.map Grid.ofRows
private theorem box27943_3_gram1_run0_eq : (box27943_3_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3)) = box27943_3_gram1_run0 := by decide +kernel

private theorem box27943_3_gram1_run : box27943_3_gram0_left.bind (run row27943Orientation.signs 1 0xb1a3) = box27943_3_gram1_run0 :=
  box27943_3_gram1_run0_eq

private def box27943_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram1_run0 0 0 1 11 (73304263295671) false).map Grid.toRows)
private def box27943_3_gram1_left : Option (Grid 12) := box27943_3_gram1_leftRows.map Grid.ofRows
private theorem box27943_3_gram1_left_eq : splitChild? row27943Orientation.signs box27943_3_gram1_run0 0 0 1 11 (73304263295671) false = box27943_3_gram1_left := by decide +kernel

private def box27943_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram1_run0 0 0 1 11 (73304263295671) true).map Grid.toRows)
private def box27943_3_gram1_right : Option (Grid 12) := box27943_3_gram1_rightRows.map Grid.ofRows
private theorem box27943_3_gram1_right_eq : splitChild? row27943Orientation.signs box27943_3_gram1_run0 0 0 1 11 (73304263295671) true = box27943_3_gram1_right := by decide +kernel

private theorem box27943_3_gram2_run : box27943_3_gram1_left.bind (run row27943Orientation.signs 0 0x0) = box27943_3_gram1_left :=
  run_from_zero row27943Orientation.signs 0 box27943_3_gram1_left

private def box27943_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram1_left 0 0 3 11 (-158156286363845) false).map Grid.toRows)
private def box27943_3_gram2_left : Option (Grid 12) := box27943_3_gram2_leftRows.map Grid.ofRows
private theorem box27943_3_gram2_left_eq : splitChild? row27943Orientation.signs box27943_3_gram1_left 0 0 3 11 (-158156286363845) false = box27943_3_gram2_left := by decide +kernel

private def box27943_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram1_left 0 0 3 11 (-158156286363845) true).map Grid.toRows)
private def box27943_3_gram2_right : Option (Grid 12) := box27943_3_gram2_rightRows.map Grid.ofRows
private theorem box27943_3_gram2_right_eq : splitChild? row27943Orientation.signs box27943_3_gram1_left 0 0 3 11 (-158156286363845) true = box27943_3_gram2_right := by decide +kernel

private def box27943_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3))).map Grid.toRows)
private def box27943_3_gram3_run0 : Option (Grid 12) := box27943_3_gram3_run0Rows.map Grid.ofRows
private theorem box27943_3_gram3_run0_eq : (box27943_3_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3)) = box27943_3_gram3_run0 := by decide +kernel

private theorem box27943_3_gram3_run : box27943_3_gram2_left.bind (run row27943Orientation.signs 2 0x809398b3) = box27943_3_gram3_run0 :=
  box27943_3_gram3_run0_eq

private def box27943_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram3_run0 0 0 1 11 (45066264226156) false).map Grid.toRows)
private def box27943_3_gram3_left : Option (Grid 12) := box27943_3_gram3_leftRows.map Grid.ofRows
private theorem box27943_3_gram3_left_eq : splitChild? row27943Orientation.signs box27943_3_gram3_run0 0 0 1 11 (45066264226156) false = box27943_3_gram3_left := by decide +kernel

private def box27943_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram3_run0 0 0 1 11 (45066264226156) true).map Grid.toRows)
private def box27943_3_gram3_right : Option (Grid 12) := box27943_3_gram3_rightRows.map Grid.ofRows
private theorem box27943_3_gram3_right_eq : splitChild? row27943Orientation.signs box27943_3_gram3_run0 0 0 1 11 (45066264226156) true = box27943_3_gram3_right := by decide +kernel

private def box27943_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1))).map Grid.toRows)
private def box27943_3_gram4_run0 : Option (Grid 12) := box27943_3_gram4_run0Rows.map Grid.ofRows
private theorem box27943_3_gram4_run0_eq : (box27943_3_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1)) = box27943_3_gram4_run0 := by decide +kernel

private theorem box27943_3_gram4_run : box27943_3_gram3_left.bind (run row27943Orientation.signs 3 0x63b161b585b1) = box27943_3_gram4_run0 :=
  box27943_3_gram4_run0_eq

private def box27943_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram4_run0 0 0 3 11 (-181710956565045) false).map Grid.toRows)
private def box27943_3_gram4_left : Option (Grid 12) := box27943_3_gram4_leftRows.map Grid.ofRows
private theorem box27943_3_gram4_left_eq : splitChild? row27943Orientation.signs box27943_3_gram4_run0 0 0 3 11 (-181710956565045) false = box27943_3_gram4_left := by decide +kernel

private def box27943_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram4_run0 0 0 3 11 (-181710956565045) true).map Grid.toRows)
private def box27943_3_gram4_right : Option (Grid 12) := box27943_3_gram4_rightRows.map Grid.ofRows
private theorem box27943_3_gram4_right_eq : splitChild? row27943Orientation.signs box27943_3_gram4_run0 0 0 3 11 (-181710956565045) true = box27943_3_gram4_right := by decide +kernel

private def box27943_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram4_left.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_3_gram5_run0 : Option (Grid 12) := box27943_3_gram5_run0Rows.map Grid.ofRows
private theorem box27943_3_gram5_run0_eq : (box27943_3_gram4_left.bind (run row27943Orientation.signs 1 0xb031)) = box27943_3_gram5_run0 := by decide +kernel

private theorem box27943_3_gram5_run : box27943_3_gram4_left.bind (run row27943Orientation.signs 1 0xb031) = box27943_3_gram5_run0 :=
  box27943_3_gram5_run0_eq

def box27943_3_gram5 : Tree 12 := .close 1 0xb031
private theorem box27943_3_gram5_checked : box27943_3_gram5.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box27943_3_gram5_run (by decide +kernel)

private def box27943_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram4_right.bind (run row27943Orientation.signs 28 0xa532523153212130321032b992a692b352a332b12130321032a69283a25382b152b12130321063b932a6968121b063b9968598b391b3b083))).map Grid.toRows)
private def box27943_3_gram6_run0 : Option (Grid 12) := box27943_3_gram6_run0Rows.map Grid.ofRows
private theorem box27943_3_gram6_run0_eq : (box27943_3_gram4_right.bind (run row27943Orientation.signs 28 0xa532523153212130321032b992a692b352a332b12130321032a69283a25382b152b12130321063b932a6968121b063b9968598b391b3b083)) = box27943_3_gram6_run0 := by decide +kernel

private theorem box27943_3_gram6_run : box27943_3_gram4_right.bind (run row27943Orientation.signs 28 0xa532523153212130321032b992a692b352a332b12130321032a69283a25382b152b12130321063b932a6968121b063b9968598b391b3b083) = box27943_3_gram6_run0 :=
  box27943_3_gram6_run0_eq

def box27943_3_gram6 : Tree 12 := .close 28 0xa532523153212130321032b992a692b352a332b12130321032a69283a25382b152b12130321063b932a6968121b063b9968598b391b3b083
private theorem box27943_3_gram6_checked : box27943_3_gram6.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram6_run (by decide +kernel)

def box27943_3_gram4 : Tree 12 := .split 3 0x63b161b585b1 3 11 (-181710956565045) box27943_3_gram5 box27943_3_gram6
private theorem box27943_3_gram4_checked : box27943_3_gram4.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram4_run box27943_3_gram4_left_eq box27943_3_gram4_right_eq box27943_3_gram5_checked box27943_3_gram6_checked

private def box27943_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram3_right.bind (run row27943Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27943_3_gram7_run0 : Option (Grid 12) := box27943_3_gram7_run0Rows.map Grid.ofRows
private theorem box27943_3_gram7_run0_eq : (box27943_3_gram3_right.bind (run row27943Orientation.signs 1 0xb031)) = box27943_3_gram7_run0 := by decide +kernel

private theorem box27943_3_gram7_run : box27943_3_gram3_right.bind (run row27943Orientation.signs 1 0xb031) = box27943_3_gram7_run0 :=
  box27943_3_gram7_run0_eq

def box27943_3_gram7 : Tree 12 := .close 1 0xb031
private theorem box27943_3_gram7_checked : box27943_3_gram7.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram7_run (by decide +kernel)

def box27943_3_gram3 : Tree 12 := .split 2 0x809398b3 1 11 (45066264226156) box27943_3_gram4 box27943_3_gram7
private theorem box27943_3_gram3_checked : box27943_3_gram3.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram3_run box27943_3_gram3_left_eq box27943_3_gram3_right_eq box27943_3_gram4_checked box27943_3_gram7_checked

private theorem box27943_3_gram8_run : box27943_3_gram2_right.bind (run row27943Orientation.signs 0 0x0) = box27943_3_gram2_right :=
  run_from_zero row27943Orientation.signs 0 box27943_3_gram2_right

private def box27943_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram2_right 0 0 1 11 (45066264226156) false).map Grid.toRows)
private def box27943_3_gram8_left : Option (Grid 12) := box27943_3_gram8_leftRows.map Grid.ofRows
private theorem box27943_3_gram8_left_eq : splitChild? row27943Orientation.signs box27943_3_gram2_right 0 0 1 11 (45066264226156) false = box27943_3_gram8_left := by decide +kernel

private def box27943_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram2_right 0 0 1 11 (45066264226156) true).map Grid.toRows)
private def box27943_3_gram8_right : Option (Grid 12) := box27943_3_gram8_rightRows.map Grid.ofRows
private theorem box27943_3_gram8_right_eq : splitChild? row27943Orientation.signs box27943_3_gram2_right 0 0 1 11 (45066264226156) true = box27943_3_gram8_right := by decide +kernel

private def box27943_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1))).map Grid.toRows)
private def box27943_3_gram9_run0 : Option (Grid 12) := box27943_3_gram9_run0Rows.map Grid.ofRows
private theorem box27943_3_gram9_run0_eq : (box27943_3_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1)) = box27943_3_gram9_run0 := by decide +kernel

private theorem box27943_3_gram9_run : box27943_3_gram8_left.bind (run row27943Orientation.signs 2 0x61b585b1) = box27943_3_gram9_run0 :=
  box27943_3_gram9_run0_eq

private def box27943_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram9_run0 0 0 3 11 (-134601616162645) false).map Grid.toRows)
private def box27943_3_gram9_left : Option (Grid 12) := box27943_3_gram9_leftRows.map Grid.ofRows
private theorem box27943_3_gram9_left_eq : splitChild? row27943Orientation.signs box27943_3_gram9_run0 0 0 3 11 (-134601616162645) false = box27943_3_gram9_left := by decide +kernel

private def box27943_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram9_run0 0 0 3 11 (-134601616162645) true).map Grid.toRows)
private def box27943_3_gram9_right : Option (Grid 12) := box27943_3_gram9_rightRows.map Grid.ofRows
private theorem box27943_3_gram9_right_eq : splitChild? row27943Orientation.signs box27943_3_gram9_run0 0 0 3 11 (-134601616162645) true = box27943_3_gram9_right := by decide +kernel

private def box27943_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram9_left.bind (run row27943Orientation.signs 32 0xa532523153212130321032b992a592b3a2635263a253523121306320321032b992a692b39283a25352b12130321032b9928382b16031213063b992a632a6968585b963b9968598b363b1))).map Grid.toRows)
private def box27943_3_gram10_run0 : Option (Grid 12) := box27943_3_gram10_run0Rows.map Grid.ofRows
private theorem box27943_3_gram10_run0_eq : (box27943_3_gram9_left.bind (run row27943Orientation.signs 32 0xa532523153212130321032b992a592b3a2635263a253523121306320321032b992a692b39283a25352b12130321032b9928382b16031213063b992a632a6968585b963b9968598b363b1)) = box27943_3_gram10_run0 := by decide +kernel

private def box27943_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram10_run0.bind (run row27943Orientation.signs 5 0xa5325231532121303210))).map Grid.toRows)
private def box27943_3_gram10_run32 : Option (Grid 12) := box27943_3_gram10_run32Rows.map Grid.ofRows
private theorem box27943_3_gram10_run32_eq : (box27943_3_gram10_run0.bind (run row27943Orientation.signs 5 0xa5325231532121303210)) = box27943_3_gram10_run32 := by decide +kernel

private theorem box27943_3_gram10_run : box27943_3_gram9_left.bind (run row27943Orientation.signs 37 0xa532523153212130321032b992a592b3a2635263a253523121306320321032b992a692b39283a25352b12130321032b9928382b16031213063b992a632a6968585b963b9968598b363b1) = box27943_3_gram10_run32 :=
  run_from_eq row27943Orientation.signs 32 5 0xa532523153212130321032b992a592b3a2635263a253523121306320321032b992a692b39283a25352b12130321032b9928382b16031213063b992a632a6968585b963b9968598b363b1 box27943_3_gram10_run0_eq (box27943_3_gram10_run32_eq)

def box27943_3_gram10 : Tree 12 := .close 37 0xa532523153212130321032b992a592b3a2635263a253523121306320321032b992a692b39283a25352b12130321032b9928382b16031213063b992a632a6968585b963b9968598b363b1
private theorem box27943_3_gram10_checked : box27943_3_gram10.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box27943_3_gram10_run (by decide +kernel)

private def box27943_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram9_right.bind (run row27943Orientation.signs 31 0x321032b992a5b26552a3a2635263a2539231523121306320321063b532b121b063b9968585b1b0318193b083603163b9968591b385938093928391b898b3))).map Grid.toRows)
private def box27943_3_gram11_run0 : Option (Grid 12) := box27943_3_gram11_run0Rows.map Grid.ofRows
private theorem box27943_3_gram11_run0_eq : (box27943_3_gram9_right.bind (run row27943Orientation.signs 31 0x321032b992a5b26552a3a2635263a2539231523121306320321063b532b121b063b9968585b1b0318193b083603163b9968591b385938093928391b898b3)) = box27943_3_gram11_run0 := by decide +kernel

private theorem box27943_3_gram11_run : box27943_3_gram9_right.bind (run row27943Orientation.signs 31 0x321032b992a5b26552a3a2635263a2539231523121306320321063b532b121b063b9968585b1b0318193b083603163b9968591b385938093928391b898b3) = box27943_3_gram11_run0 :=
  box27943_3_gram11_run0_eq

def box27943_3_gram11 : Tree 12 := .close 31 0x321032b992a5b26552a3a2635263a2539231523121306320321063b532b121b063b9968585b1b0318193b083603163b9968591b385938093928391b898b3
private theorem box27943_3_gram11_checked : box27943_3_gram11.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram11_run (by decide +kernel)

def box27943_3_gram9 : Tree 12 := .split 2 0x61b585b1 3 11 (-134601616162645) box27943_3_gram10 box27943_3_gram11
private theorem box27943_3_gram9_checked : box27943_3_gram9.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram9_run box27943_3_gram9_left_eq box27943_3_gram9_right_eq box27943_3_gram10_checked box27943_3_gram11_checked

private def box27943_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram8_right.bind (run row27943Orientation.signs 11 0x312032a6a25353615261635163b961b59685985385b1))).map Grid.toRows)
private def box27943_3_gram12_run0 : Option (Grid 12) := box27943_3_gram12_run0Rows.map Grid.ofRows
private theorem box27943_3_gram12_run0_eq : (box27943_3_gram8_right.bind (run row27943Orientation.signs 11 0x312032a6a25353615261635163b961b59685985385b1)) = box27943_3_gram12_run0 := by decide +kernel

private theorem box27943_3_gram12_run : box27943_3_gram8_right.bind (run row27943Orientation.signs 11 0x312032a6a25353615261635163b961b59685985385b1) = box27943_3_gram12_run0 :=
  box27943_3_gram12_run0_eq

def box27943_3_gram12 : Tree 12 := .close 11 0x312032a6a25353615261635163b961b59685985385b1
private theorem box27943_3_gram12_checked : box27943_3_gram12.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram12_run (by decide +kernel)

def box27943_3_gram8 : Tree 12 := .split 0 0x0 1 11 (45066264226156) box27943_3_gram9 box27943_3_gram12
private theorem box27943_3_gram8_checked : box27943_3_gram8.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box27943_3_gram8_run box27943_3_gram8_left_eq box27943_3_gram8_right_eq box27943_3_gram9_checked box27943_3_gram12_checked

def box27943_3_gram2 : Tree 12 := .split 0 0x0 3 11 (-158156286363845) box27943_3_gram3 box27943_3_gram8
private theorem box27943_3_gram2_checked : box27943_3_gram2.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram2_run box27943_3_gram2_left_eq box27943_3_gram2_right_eq box27943_3_gram3_checked box27943_3_gram8_checked

private def box27943_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram1_right.bind (run row27943Orientation.signs 24 0x81b991b88196918661b5b16598b396b391b38163985386b185b1b3615361635163b961b5b1659683b361635161b598b1))).map Grid.toRows)
private def box27943_3_gram13_run0 : Option (Grid 12) := box27943_3_gram13_run0Rows.map Grid.ofRows
private theorem box27943_3_gram13_run0_eq : (box27943_3_gram1_right.bind (run row27943Orientation.signs 24 0x81b991b88196918661b5b16598b396b391b38163985386b185b1b3615361635163b961b5b1659683b361635161b598b1)) = box27943_3_gram13_run0 := by decide +kernel

private theorem box27943_3_gram13_run : box27943_3_gram1_right.bind (run row27943Orientation.signs 24 0x81b991b88196918661b5b16598b396b391b38163985386b185b1b3615361635163b961b5b1659683b361635161b598b1) = box27943_3_gram13_run0 :=
  box27943_3_gram13_run0_eq

def box27943_3_gram13 : Tree 12 := .close 24 0x81b991b88196918661b5b16598b396b391b38163985386b185b1b3615361635163b961b5b1659683b361635161b598b1
private theorem box27943_3_gram13_checked : box27943_3_gram13.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram13_run (by decide +kernel)

def box27943_3_gram1 : Tree 12 := .split 1 0xb1a3 1 11 (73304263295671) box27943_3_gram2 box27943_3_gram13
private theorem box27943_3_gram1_checked : box27943_3_gram1.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram1_run box27943_3_gram1_left_eq box27943_3_gram1_right_eq box27943_3_gram2_checked box27943_3_gram13_checked

private def box27943_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3))).map Grid.toRows)
private def box27943_3_gram14_run0 : Option (Grid 12) := box27943_3_gram14_run0Rows.map Grid.ofRows
private theorem box27943_3_gram14_run0_eq : (box27943_3_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3)) = box27943_3_gram14_run0 := by decide +kernel

private theorem box27943_3_gram14_run : box27943_3_gram0_right.bind (run row27943Orientation.signs 3 0x859363b898b3) = box27943_3_gram14_run0 :=
  box27943_3_gram14_run0_eq

private def box27943_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram14_run0 0 0 1 11 (76027755593212) false).map Grid.toRows)
private def box27943_3_gram14_left : Option (Grid 12) := box27943_3_gram14_leftRows.map Grid.ofRows
private theorem box27943_3_gram14_left_eq : splitChild? row27943Orientation.signs box27943_3_gram14_run0 0 0 1 11 (76027755593212) false = box27943_3_gram14_left := by decide +kernel

private def box27943_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram14_run0 0 0 1 11 (76027755593212) true).map Grid.toRows)
private def box27943_3_gram14_right : Option (Grid 12) := box27943_3_gram14_rightRows.map Grid.ofRows
private theorem box27943_3_gram14_right_eq : splitChild? row27943Orientation.signs box27943_3_gram14_run0 0 0 1 11 (76027755593212) true = box27943_3_gram14_right := by decide +kernel

private def box27943_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5))).map Grid.toRows)
private def box27943_3_gram15_run0 : Option (Grid 12) := box27943_3_gram15_run0Rows.map Grid.ofRows
private theorem box27943_3_gram15_run0_eq : (box27943_3_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5)) = box27943_3_gram15_run0 := by decide +kernel

private theorem box27943_3_gram15_run : box27943_3_gram14_left.bind (run row27943Orientation.signs 2 0x635161b5) = box27943_3_gram15_run0 :=
  box27943_3_gram15_run0_eq

private def box27943_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram15_run0 0 0 3 11 (-63937605559043) false).map Grid.toRows)
private def box27943_3_gram15_left : Option (Grid 12) := box27943_3_gram15_leftRows.map Grid.ofRows
private theorem box27943_3_gram15_left_eq : splitChild? row27943Orientation.signs box27943_3_gram15_run0 0 0 3 11 (-63937605559043) false = box27943_3_gram15_left := by decide +kernel

private def box27943_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram15_run0 0 0 3 11 (-63937605559043) true).map Grid.toRows)
private def box27943_3_gram15_right : Option (Grid 12) := box27943_3_gram15_rightRows.map Grid.ofRows
private theorem box27943_3_gram15_right_eq : splitChild? row27943Orientation.signs box27943_3_gram15_run0 0 0 3 11 (-63937605559043) true = box27943_3_gram15_right := by decide +kernel

private theorem box27943_3_gram16_run : box27943_3_gram15_left.bind (run row27943Orientation.signs 0 0x0) = box27943_3_gram15_left :=
  run_from_zero row27943Orientation.signs 0 box27943_3_gram15_left

private def box27943_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram15_left 0 0 1 11 (46428010374927) false).map Grid.toRows)
private def box27943_3_gram16_left : Option (Grid 12) := box27943_3_gram16_leftRows.map Grid.ofRows
private theorem box27943_3_gram16_left_eq : splitChild? row27943Orientation.signs box27943_3_gram15_left 0 0 1 11 (46428010374927) false = box27943_3_gram16_left := by decide +kernel

private def box27943_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_3_gram15_left 0 0 1 11 (46428010374927) true).map Grid.toRows)
private def box27943_3_gram16_right : Option (Grid 12) := box27943_3_gram16_rightRows.map Grid.ofRows
private theorem box27943_3_gram16_right_eq : splitChild? row27943Orientation.signs box27943_3_gram15_left 0 0 1 11 (46428010374927) true = box27943_3_gram16_right := by decide +kernel

private def box27943_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram16_left.bind (run row27943Orientation.signs 4 0x312032b1213032b1))).map Grid.toRows)
private def box27943_3_gram17_run0 : Option (Grid 12) := box27943_3_gram17_run0Rows.map Grid.ofRows
private theorem box27943_3_gram17_run0_eq : (box27943_3_gram16_left.bind (run row27943Orientation.signs 4 0x312032b1213032b1)) = box27943_3_gram17_run0 := by decide +kernel

private theorem box27943_3_gram17_run : box27943_3_gram16_left.bind (run row27943Orientation.signs 4 0x312032b1213032b1) = box27943_3_gram17_run0 :=
  box27943_3_gram17_run0_eq

def box27943_3_gram17 : Tree 12 := .close 4 0x312032b1213032b1
private theorem box27943_3_gram17_checked : box27943_3_gram17.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box27943_3_gram17_run (by decide +kernel)

private def box27943_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram16_right.bind (run row27943Orientation.signs 3 0xb983985385b1))).map Grid.toRows)
private def box27943_3_gram18_run0 : Option (Grid 12) := box27943_3_gram18_run0Rows.map Grid.ofRows
private theorem box27943_3_gram18_run0_eq : (box27943_3_gram16_right.bind (run row27943Orientation.signs 3 0xb983985385b1)) = box27943_3_gram18_run0 := by decide +kernel

private theorem box27943_3_gram18_run : box27943_3_gram16_right.bind (run row27943Orientation.signs 3 0xb983985385b1) = box27943_3_gram18_run0 :=
  box27943_3_gram18_run0_eq

def box27943_3_gram18 : Tree 12 := .close 3 0xb983985385b1
private theorem box27943_3_gram18_checked : box27943_3_gram18.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram18_run (by decide +kernel)

def box27943_3_gram16 : Tree 12 := .split 0 0x0 1 11 (46428010374927) box27943_3_gram17 box27943_3_gram18
private theorem box27943_3_gram16_checked : box27943_3_gram16.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram16_run box27943_3_gram16_left_eq box27943_3_gram16_right_eq box27943_3_gram17_checked box27943_3_gram18_checked

private def box27943_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5))).map Grid.toRows)
private def box27943_3_gram19_run0 : Option (Grid 12) := box27943_3_gram19_run0Rows.map Grid.ofRows
private theorem box27943_3_gram19_run0_eq : (box27943_3_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5)) = box27943_3_gram19_run0 := by decide +kernel

private theorem box27943_3_gram19_run : box27943_3_gram15_right.bind (run row27943Orientation.signs 2 0x53b663b5) = box27943_3_gram19_run0 :=
  box27943_3_gram19_run0_eq

def box27943_3_gram19 : Tree 12 := .close 2 0x53b663b5
private theorem box27943_3_gram19_checked : box27943_3_gram19.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram19_run (by decide +kernel)

def box27943_3_gram15 : Tree 12 := .split 2 0x635161b5 3 11 (-63937605559043) box27943_3_gram16 box27943_3_gram19
private theorem box27943_3_gram15_checked : box27943_3_gram15.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box27943_3_gram15_run box27943_3_gram15_left_eq box27943_3_gram15_right_eq box27943_3_gram16_checked box27943_3_gram19_checked

private def box27943_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_3_gram14_right.bind (run row27943Orientation.signs 1 0x81b5))).map Grid.toRows)
private def box27943_3_gram20_run0 : Option (Grid 12) := box27943_3_gram20_run0Rows.map Grid.ofRows
private theorem box27943_3_gram20_run0_eq : (box27943_3_gram14_right.bind (run row27943Orientation.signs 1 0x81b5)) = box27943_3_gram20_run0 := by decide +kernel

private theorem box27943_3_gram20_run : box27943_3_gram14_right.bind (run row27943Orientation.signs 1 0x81b5) = box27943_3_gram20_run0 :=
  box27943_3_gram20_run0_eq

def box27943_3_gram20 : Tree 12 := .close 1 0x81b5
private theorem box27943_3_gram20_checked : box27943_3_gram20.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram14_right = true :=
  Tree.checkToFrom_close_eq box27943_3_gram20_run (by decide +kernel)

def box27943_3_gram14 : Tree 12 := .split 3 0x859363b898b3 1 11 (76027755593212) box27943_3_gram15 box27943_3_gram20
private theorem box27943_3_gram14_checked : box27943_3_gram14.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_3_gram14_run box27943_3_gram14_left_eq box27943_3_gram14_right_eq box27943_3_gram15_checked box27943_3_gram20_checked

def box27943_3_gram0 : Tree 12 := .split 12 0xa253321021303210213032102130321091a3213063a9a395 3 11 (-111046945961444) box27943_3_gram1 box27943_3_gram14
private theorem box27943_3_gram0_checked : box27943_3_gram0.checkToFrom row27943Orientation.signs (fun _ => false) box27943_3_start = true :=
  Tree.checkToFrom_split_eq box27943_3_gram0_run box27943_3_gram0_left_eq box27943_3_gram0_right_eq box27943_3_gram1_checked box27943_3_gram14_checked

def box27943_3 : CoherenceTree 12 := .box box27943_3_gram0

theorem box27943_3_checked : box27943_3.withAngles row27943Pattern row27943Orientation.signs row27943Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27943Pattern) (s := row27943Orientation.signs) (cuts := row27943Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box27943_3_gram0)
    box27943_3_start_eq box27943_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
