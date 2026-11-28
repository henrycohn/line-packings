module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box14.Bounds

/-! # Gram checks for row 30327 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_14_gram29_run : box30327_14_gram28_left.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram28_left :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram28_left

private def box30327_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram28_left 0 0 0 8 (164191656871557) false).map Grid.toRows)
private def box30327_14_gram29_left : Option (Grid 12) := box30327_14_gram29_leftRows.map Grid.ofRows
private theorem box30327_14_gram29_left_eq : splitChild? row30327Orientation.signs box30327_14_gram28_left 0 0 0 8 (164191656871557) false = box30327_14_gram29_left := by decide +kernel

private def box30327_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram28_left 0 0 0 8 (164191656871557) true).map Grid.toRows)
private def box30327_14_gram29_right : Option (Grid 12) := box30327_14_gram29_rightRows.map Grid.ofRows
private theorem box30327_14_gram29_right_eq : splitChild? row30327Orientation.signs box30327_14_gram28_left 0 0 0 8 (164191656871557) true = box30327_14_gram29_right := by decide +kernel

private theorem box30327_14_gram30_run : box30327_14_gram29_left.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram29_left :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram29_left

private def box30327_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram29_left 0 0 0 5 (141622774436082) false).map Grid.toRows)
private def box30327_14_gram30_left : Option (Grid 12) := box30327_14_gram30_leftRows.map Grid.ofRows
private theorem box30327_14_gram30_left_eq : splitChild? row30327Orientation.signs box30327_14_gram29_left 0 0 0 5 (141622774436082) false = box30327_14_gram30_left := by decide +kernel

private def box30327_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram29_left 0 0 0 5 (141622774436082) true).map Grid.toRows)
private def box30327_14_gram30_right : Option (Grid 12) := box30327_14_gram30_rightRows.map Grid.ofRows
private theorem box30327_14_gram30_right_eq : splitChild? row30327Orientation.signs box30327_14_gram29_left 0 0 0 5 (141622774436082) true = box30327_14_gram30_right := by decide +kernel

private def box30327_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram30_left.bind (run row30327Orientation.signs 15 0x508380535380532032a8a3b1318081528052825082103210a18581502150))).map Grid.toRows)
private def box30327_14_gram31_run0 : Option (Grid 12) := box30327_14_gram31_run0Rows.map Grid.ofRows
private theorem box30327_14_gram31_run0_eq : (box30327_14_gram30_left.bind (run row30327Orientation.signs 15 0x508380535380532032a8a3b1318081528052825082103210a18581502150)) = box30327_14_gram31_run0 := by decide +kernel

private theorem box30327_14_gram31_run : box30327_14_gram30_left.bind (run row30327Orientation.signs 15 0x508380535380532032a8a3b1318081528052825082103210a18581502150) = box30327_14_gram31_run0 :=
  box30327_14_gram31_run0_eq

def box30327_14_gram31 : Tree 12 := .close 15 0x508380535380532032a8a3b1318081528052825082103210a18581502150
private theorem box30327_14_gram31_checked : box30327_14_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram31_run (by decide +kernel)

private def box30327_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram30_right.bind (run row30327Orientation.signs 6 0xb2a831808210405181502150))).map Grid.toRows)
private def box30327_14_gram32_run0 : Option (Grid 12) := box30327_14_gram32_run0Rows.map Grid.ofRows
private theorem box30327_14_gram32_run0_eq : (box30327_14_gram30_right.bind (run row30327Orientation.signs 6 0xb2a831808210405181502150)) = box30327_14_gram32_run0 := by decide +kernel

private theorem box30327_14_gram32_run : box30327_14_gram30_right.bind (run row30327Orientation.signs 6 0xb2a831808210405181502150) = box30327_14_gram32_run0 :=
  box30327_14_gram32_run0_eq

private def box30327_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram32_run0 0 0 0 8 (141622774436082) false).map Grid.toRows)
private def box30327_14_gram32_left : Option (Grid 12) := box30327_14_gram32_leftRows.map Grid.ofRows
private theorem box30327_14_gram32_left_eq : splitChild? row30327Orientation.signs box30327_14_gram32_run0 0 0 0 8 (141622774436082) false = box30327_14_gram32_left := by decide +kernel

private def box30327_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram32_run0 0 0 0 8 (141622774436082) true).map Grid.toRows)
private def box30327_14_gram32_right : Option (Grid 12) := box30327_14_gram32_rightRows.map Grid.ofRows
private theorem box30327_14_gram32_right_eq : splitChild? row30327Orientation.signs box30327_14_gram32_run0 0 0 0 8 (141622774436082) true = box30327_14_gram32_right := by decide +kernel

private def box30327_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram32_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_14_gram33_run0 : Option (Grid 12) := box30327_14_gram33_run0Rows.map Grid.ofRows
private theorem box30327_14_gram33_run0_eq : (box30327_14_gram32_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_14_gram33_run0 := by decide +kernel

private theorem box30327_14_gram33_run : box30327_14_gram32_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_14_gram33_run0 :=
  box30327_14_gram33_run0_eq

def box30327_14_gram33 : Tree 12 := .close 2 0x80528250
private theorem box30327_14_gram33_checked : box30327_14_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram33_run (by decide +kernel)

private def box30327_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram32_right.bind (run row30327Orientation.signs 32 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b842a6b48540a25431b4a064a042a04380531042a640a6a08364a26052a3b131b065b286a265a2b052a05242a6a2b582b5b285a082825082104210a18540858150))).map Grid.toRows)
private def box30327_14_gram34_run0 : Option (Grid 12) := box30327_14_gram34_run0Rows.map Grid.ofRows
private theorem box30327_14_gram34_run0_eq : (box30327_14_gram32_right.bind (run row30327Orientation.signs 32 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b842a6b48540a25431b4a064a042a04380531042a640a6a08364a26052a3b131b065b286a265a2b052a05242a6a2b582b5b285a082825082104210a18540858150)) = box30327_14_gram34_run0 := by decide +kernel

private def box30327_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram34_run0.bind (run row30327Orientation.signs 30 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b8))).map Grid.toRows)
private def box30327_14_gram34_run32 : Option (Grid 12) := box30327_14_gram34_run32Rows.map Grid.ofRows
private theorem box30327_14_gram34_run32_eq : (box30327_14_gram34_run0.bind (run row30327Orientation.signs 30 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b8)) = box30327_14_gram34_run32 := by decide +kernel

private theorem box30327_14_gram34_run : box30327_14_gram32_right.bind (run row30327Orientation.signs 62 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b842a6b48540a25431b4a064a042a04380531042a640a6a08364a26052a3b131b065b286a265a2b052a05242a6a2b582b5b285a082825082104210a18540858150) = box30327_14_gram34_run32 :=
  run_from_eq row30327Orientation.signs 32 30 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b842a6b48540a25431b4a064a042a04380531042a640a6a08364a26052a3b131b065b286a265a2b052a05242a6a2b582b5b285a082825082104210a18540858150 box30327_14_gram34_run0_eq (box30327_14_gram34_run32_eq)

private def box30327_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram34_run32 0 0 0 5 (152907215653819) false).map Grid.toRows)
private def box30327_14_gram34_left : Option (Grid 12) := box30327_14_gram34_leftRows.map Grid.ofRows
private theorem box30327_14_gram34_left_eq : splitChild? row30327Orientation.signs box30327_14_gram34_run32 0 0 0 5 (152907215653819) false = box30327_14_gram34_left := by decide +kernel

private def box30327_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram34_run32 0 0 0 5 (152907215653819) true).map Grid.toRows)
private def box30327_14_gram34_right : Option (Grid 12) := box30327_14_gram34_rightRows.map Grid.ofRows
private theorem box30327_14_gram34_right_eq : splitChild? row30327Orientation.signs box30327_14_gram34_run32 0 0 0 5 (152907215653819) true = box30327_14_gram34_right := by decide +kernel

private def box30327_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram34_left.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a04210a4b842a6a2b5b485b285b085a08570b340a2b05280525431538082502150))).map Grid.toRows)
private def box30327_14_gram35_run0 : Option (Grid 12) := box30327_14_gram35_run0Rows.map Grid.ofRows
private theorem box30327_14_gram35_run0_eq : (box30327_14_gram34_left.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a04210a4b842a6a2b5b485b285b085a08570b340a2b05280525431538082502150)) = box30327_14_gram35_run0 := by decide +kernel

private theorem box30327_14_gram35_run : box30327_14_gram34_left.bind (run row30327Orientation.signs 24 0x64977496769464a2a6b076b0b7a074a04210a4b842a6a2b5b485b285b085a08570b340a2b05280525431538082502150) = box30327_14_gram35_run0 :=
  box30327_14_gram35_run0_eq

def box30327_14_gram35 : Tree 12 := .close 24 0x64977496769464a2a6b076b0b7a074a04210a4b842a6a2b5b485b285b085a08570b340a2b05280525431538082502150
private theorem box30327_14_gram35_checked : box30327_14_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram34_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram35_run (by decide +kernel)

private def box30327_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram34_right.bind (run row30327Orientation.signs 32 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b0525431a6b076b031b0b7a074a0a38053804380b15053404210a4b842a640a6a2b5b4854385b285b085a08570b364a2b05260524051543142a04380825021505340))).map Grid.toRows)
private def box30327_14_gram36_run0 : Option (Grid 12) := box30327_14_gram36_run0Rows.map Grid.ofRows
private theorem box30327_14_gram36_run0_eq : (box30327_14_gram34_right.bind (run row30327Orientation.signs 32 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b0525431a6b076b031b0b7a074a0a38053804380b15053404210a4b842a640a6a2b5b4854385b285b085a08570b364a2b05260524051543142a04380825021505340)) = box30327_14_gram36_run0 := by decide +kernel

private def box30327_14_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram36_run0.bind (run row30327Orientation.signs 22 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b052))).map Grid.toRows)
private def box30327_14_gram36_run32 : Option (Grid 12) := box30327_14_gram36_run32Rows.map Grid.ofRows
private theorem box30327_14_gram36_run32_eq : (box30327_14_gram36_run0.bind (run row30327Orientation.signs 22 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b052)) = box30327_14_gram36_run32 := by decide +kernel

private theorem box30327_14_gram36_run : box30327_14_gram34_right.bind (run row30327Orientation.signs 54 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b0525431a6b076b031b0b7a074a0a38053804380b15053404210a4b842a640a6a2b5b4854385b285b085a08570b364a2b05260524051543142a04380825021505340) = box30327_14_gram36_run32 :=
  run_from_eq row30327Orientation.signs 32 22 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b0525431a6b076b031b0b7a074a0a38053804380b15053404210a4b842a640a6a2b5b4854385b285b085a08570b364a2b05260524051543142a04380825021505340 box30327_14_gram36_run0_eq (box30327_14_gram36_run32_eq)

def box30327_14_gram36 : Tree 12 := .close 54 0x70a67694a08364a260a2a6b074a04210a4b8649742a640a67496b485a485a385769470b3a08364a260a2b0525431a6b076b031b0b7a074a0a38053804380b15053404210a4b842a640a6a2b5b4854385b285b085a08570b364a2b05260524051543142a04380825021505340
private theorem box30327_14_gram36_checked : box30327_14_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram36_run (by decide +kernel)

def box30327_14_gram34 : Tree 12 := .split 62 0x74a9a4b842a6b485438540a2a982543143805340a4b842a6b48564a240a2543142a043805340a4b842a6b4854385986464a240a2543142a04380a4b842a6b48540a25431b4a064a042a04380531042a640a6a08364a26052a3b131b065b286a265a2b052a05242a6a2b582b5b285a082825082104210a18540858150 0 5 (152907215653819) box30327_14_gram35 box30327_14_gram36
private theorem box30327_14_gram34_checked : box30327_14_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram34_run box30327_14_gram34_left_eq box30327_14_gram34_right_eq box30327_14_gram35_checked box30327_14_gram36_checked

def box30327_14_gram32 : Tree 12 := .split 6 0xb2a831808210405181502150 0 8 (141622774436082) box30327_14_gram33 box30327_14_gram34
private theorem box30327_14_gram32_checked : box30327_14_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram32_run box30327_14_gram32_left_eq box30327_14_gram32_right_eq box30327_14_gram33_checked box30327_14_gram34_checked

def box30327_14_gram30 : Tree 12 := .split 0 0x0 0 5 (141622774436082) box30327_14_gram31 box30327_14_gram32
private theorem box30327_14_gram30_checked : box30327_14_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram30_run box30327_14_gram30_left_eq box30327_14_gram30_right_eq box30327_14_gram31_checked box30327_14_gram32_checked

private def box30327_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram29_right.bind (run row30327Orientation.signs 1 0x8130))).map Grid.toRows)
private def box30327_14_gram37_run0 : Option (Grid 12) := box30327_14_gram37_run0Rows.map Grid.ofRows
private theorem box30327_14_gram37_run0_eq : (box30327_14_gram29_right.bind (run row30327Orientation.signs 1 0x8130)) = box30327_14_gram37_run0 := by decide +kernel

private theorem box30327_14_gram37_run : box30327_14_gram29_right.bind (run row30327Orientation.signs 1 0x8130) = box30327_14_gram37_run0 :=
  box30327_14_gram37_run0_eq

private def box30327_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram37_run0 0 0 0 5 (141622774436082) false).map Grid.toRows)
private def box30327_14_gram37_left : Option (Grid 12) := box30327_14_gram37_leftRows.map Grid.ofRows
private theorem box30327_14_gram37_left_eq : splitChild? row30327Orientation.signs box30327_14_gram37_run0 0 0 0 5 (141622774436082) false = box30327_14_gram37_left := by decide +kernel

private def box30327_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram37_run0 0 0 0 5 (141622774436082) true).map Grid.toRows)
private def box30327_14_gram37_right : Option (Grid 12) := box30327_14_gram37_rightRows.map Grid.ofRows
private theorem box30327_14_gram37_right_eq : splitChild? row30327Orientation.signs box30327_14_gram37_run0 0 0 0 5 (141622774436082) true = box30327_14_gram37_right := by decide +kernel

private def box30327_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram37_left.bind (run row30327Orientation.signs 2 0x32102150))).map Grid.toRows)
private def box30327_14_gram38_run0 : Option (Grid 12) := box30327_14_gram38_run0Rows.map Grid.ofRows
private theorem box30327_14_gram38_run0_eq : (box30327_14_gram37_left.bind (run row30327Orientation.signs 2 0x32102150)) = box30327_14_gram38_run0 := by decide +kernel

private theorem box30327_14_gram38_run : box30327_14_gram37_left.bind (run row30327Orientation.signs 2 0x32102150) = box30327_14_gram38_run0 :=
  box30327_14_gram38_run0_eq

private def box30327_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram38_run0 0 0 0 8 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram38_left : Option (Grid 12) := box30327_14_gram38_leftRows.map Grid.ofRows
private theorem box30327_14_gram38_left_eq : splitChild? row30327Orientation.signs box30327_14_gram38_run0 0 0 0 8 (186760539307031) false = box30327_14_gram38_left := by decide +kernel

private def box30327_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram38_run0 0 0 0 8 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram38_right : Option (Grid 12) := box30327_14_gram38_rightRows.map Grid.ofRows
private theorem box30327_14_gram38_right_eq : splitChild? row30327Orientation.signs box30327_14_gram38_run0 0 0 0 8 (186760539307031) true = box30327_14_gram38_right := by decide +kernel

private theorem box30327_14_gram39_run : box30327_14_gram38_left.bind (run row30327Orientation.signs 0 0x0) = box30327_14_gram38_left :=
  run_from_zero row30327Orientation.signs 0 box30327_14_gram38_left

private def box30327_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram38_left 0 0 0 5 (130338333218345) false).map Grid.toRows)
private def box30327_14_gram39_left : Option (Grid 12) := box30327_14_gram39_leftRows.map Grid.ofRows
private theorem box30327_14_gram39_left_eq : splitChild? row30327Orientation.signs box30327_14_gram38_left 0 0 0 5 (130338333218345) false = box30327_14_gram39_left := by decide +kernel

private def box30327_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram38_left 0 0 0 5 (130338333218345) true).map Grid.toRows)
private def box30327_14_gram39_right : Option (Grid 12) := box30327_14_gram39_rightRows.map Grid.ofRows
private theorem box30327_14_gram39_right_eq : splitChild? row30327Orientation.signs box30327_14_gram38_left 0 0 0 5 (130338333218345) true = box30327_14_gram39_right := by decide +kernel

private def box30327_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram39_left.bind (run row30327Orientation.signs 5 0x83505380531031808150))).map Grid.toRows)
private def box30327_14_gram40_run0 : Option (Grid 12) := box30327_14_gram40_run0Rows.map Grid.ofRows
private theorem box30327_14_gram40_run0_eq : (box30327_14_gram39_left.bind (run row30327Orientation.signs 5 0x83505380531031808150)) = box30327_14_gram40_run0 := by decide +kernel

private theorem box30327_14_gram40_run : box30327_14_gram39_left.bind (run row30327Orientation.signs 5 0x83505380531031808150) = box30327_14_gram40_run0 :=
  box30327_14_gram40_run0_eq

def box30327_14_gram40 : Tree 12 := .close 5 0x83505380531031808150
private theorem box30327_14_gram40_checked : box30327_14_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram40_run (by decide +kernel)

private def box30327_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram39_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a853a8a3854385b085a085a08365b2b052a052a3b1543153805320312074a9a2b5b2853285a982b2a132514380825053108210a185a08540854051318081502150))).map Grid.toRows)
private def box30327_14_gram41_run0 : Option (Grid 12) := box30327_14_gram41_run0Rows.map Grid.ofRows
private theorem box30327_14_gram41_run0_eq : (box30327_14_gram39_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a853a8a3854385b085a085a08365b2b052a052a3b1543153805320312074a9a2b5b2853285a982b2a132514380825053108210a185a08540854051318081502150)) = box30327_14_gram41_run0 := by decide +kernel

private def box30327_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram41_run0.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a8))).map Grid.toRows)
private def box30327_14_gram41_run32 : Option (Grid 12) := box30327_14_gram41_run32Rows.map Grid.ofRows
private theorem box30327_14_gram41_run32_eq : (box30327_14_gram41_run0.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a8)) = box30327_14_gram41_run32 := by decide +kernel

private def box30327_14_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram41_run32.bind (run row30327Orientation.signs 14 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5))).map Grid.toRows)
private def box30327_14_gram41_run64 : Option (Grid 12) := box30327_14_gram41_run64Rows.map Grid.ofRows
private theorem box30327_14_gram41_run64_eq : (box30327_14_gram41_run32.bind (run row30327Orientation.signs 14 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5)) = box30327_14_gram41_run64 := by decide +kernel

private theorem box30327_14_gram41_run : box30327_14_gram39_right.bind (run row30327Orientation.signs 78 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a853a8a3854385b085a085a08365b2b052a052a3b1543153805320312074a9a2b5b2853285a982b2a132514380825053108210a185a08540854051318081502150) = box30327_14_gram41_run64 :=
  run_from_eq row30327Orientation.signs 32 46 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a853a8a3854385b085a085a08365b2b052a052a3b1543153805320312074a9a2b5b2853285a982b2a132514380825053108210a185a08540854051318081502150 box30327_14_gram41_run0_eq (run_from_eq row30327Orientation.signs 32 14 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a8 box30327_14_gram41_run32_eq (box30327_14_gram41_run64_eq))

def box30327_14_gram41 : Tree 12 := .close 78 0x64977496769464a2a6b076b0b7a074a04210a4b8649742a67496a2b5b485b285769470b3405364a260a260525431a6b076b065b0b7a074a0823031204210a4b842a6b485a485438570b3a083b453405360a26052543131b03250b3a853a8a3854385b085a085a08365b2b052a052a3b1543153805320312074a9a2b5b2853285a982b2a132514380825053108210a185a08540854051318081502150
private theorem box30327_14_gram41_checked : box30327_14_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram41_run (by decide +kernel)

def box30327_14_gram39 : Tree 12 := .split 0 0x0 0 5 (130338333218345) box30327_14_gram40 box30327_14_gram41
private theorem box30327_14_gram39_checked : box30327_14_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram39_run box30327_14_gram39_left_eq box30327_14_gram39_right_eq box30327_14_gram40_checked box30327_14_gram41_checked

private def box30327_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram38_right.bind (run row30327Orientation.signs 4 0xa185408581508130))).map Grid.toRows)
private def box30327_14_gram42_run0 : Option (Grid 12) := box30327_14_gram42_run0Rows.map Grid.ofRows
private theorem box30327_14_gram42_run0_eq : (box30327_14_gram38_right.bind (run row30327Orientation.signs 4 0xa185408581508130)) = box30327_14_gram42_run0 := by decide +kernel

private theorem box30327_14_gram42_run : box30327_14_gram38_right.bind (run row30327Orientation.signs 4 0xa185408581508130) = box30327_14_gram42_run0 :=
  box30327_14_gram42_run0_eq

private def box30327_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram42_run0 0 0 0 8 (198044980524768) false).map Grid.toRows)
private def box30327_14_gram42_left : Option (Grid 12) := box30327_14_gram42_leftRows.map Grid.ofRows
private theorem box30327_14_gram42_left_eq : splitChild? row30327Orientation.signs box30327_14_gram42_run0 0 0 0 8 (198044980524768) false = box30327_14_gram42_left := by decide +kernel

private def box30327_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram42_run0 0 0 0 8 (198044980524768) true).map Grid.toRows)
private def box30327_14_gram42_right : Option (Grid 12) := box30327_14_gram42_rightRows.map Grid.ofRows
private theorem box30327_14_gram42_right_eq : splitChild? row30327Orientation.signs box30327_14_gram42_run0 0 0 0 8 (198044980524768) true = box30327_14_gram42_right := by decide +kernel

private def box30327_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram42_left.bind (run row30327Orientation.signs 12 0xa385438532853251b431531053a8a3b14380318081508210))).map Grid.toRows)
private def box30327_14_gram43_run0 : Option (Grid 12) := box30327_14_gram43_run0Rows.map Grid.ofRows
private theorem box30327_14_gram43_run0_eq : (box30327_14_gram42_left.bind (run row30327Orientation.signs 12 0xa385438532853251b431531053a8a3b14380318081508210)) = box30327_14_gram43_run0 := by decide +kernel

private theorem box30327_14_gram43_run : box30327_14_gram42_left.bind (run row30327Orientation.signs 12 0xa385438532853251b431531053a8a3b14380318081508210) = box30327_14_gram43_run0 :=
  box30327_14_gram43_run0_eq

private def box30327_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram43_run0 0 0 0 5 (130338333218345) false).map Grid.toRows)
private def box30327_14_gram43_left : Option (Grid 12) := box30327_14_gram43_leftRows.map Grid.ofRows
private theorem box30327_14_gram43_left_eq : splitChild? row30327Orientation.signs box30327_14_gram43_run0 0 0 0 5 (130338333218345) false = box30327_14_gram43_left := by decide +kernel

private def box30327_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram43_run0 0 0 0 5 (130338333218345) true).map Grid.toRows)
private def box30327_14_gram43_right : Option (Grid 12) := box30327_14_gram43_rightRows.map Grid.ofRows
private theorem box30327_14_gram43_right_eq : splitChild? row30327Orientation.signs box30327_14_gram43_run0 0 0 0 5 (130338333218345) true = box30327_14_gram43_right := by decide +kernel

private def box30327_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram43_left.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8a2b5b485b285b085a085408570b3a083405360a2a982b0525431823031203210b3a8a2b5a3854385b285b085a083b2a154315380318082503250815021505310))).map Grid.toRows)
private def box30327_14_gram44_run0 : Option (Grid 12) := box30327_14_gram44_run0Rows.map Grid.ofRows
private theorem box30327_14_gram44_run0_eq : (box30327_14_gram43_left.bind (run row30327Orientation.signs 32 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8a2b5b485b285b085a085408570b3a083405360a2a982b0525431823031203210b3a8a2b5a3854385b285b085a083b2a154315380318082503250815021505310)) = box30327_14_gram44_run0 := by decide +kernel

private def box30327_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram44_run0.bind (run row30327Orientation.signs 11 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8))).map Grid.toRows)
private def box30327_14_gram44_run32 : Option (Grid 12) := box30327_14_gram44_run32Rows.map Grid.ofRows
private theorem box30327_14_gram44_run32_eq : (box30327_14_gram44_run0.bind (run row30327Orientation.signs 11 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8)) = box30327_14_gram44_run32 := by decide +kernel

private theorem box30327_14_gram44_run : box30327_14_gram43_left.bind (run row30327Orientation.signs 43 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8a2b5b485b285b085a085408570b3a083405360a2a982b0525431823031203210b3a8a2b5a3854385b285b085a083b2a154315380318082503250815021505310) = box30327_14_gram44_run32 :=
  run_from_eq row30327Orientation.signs 32 11 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8a2b5b485b285b085a085408570b3a083405360a2a982b0525431823031203210b3a8a2b5a3854385b285b085a083b2a154315380318082503250815021505310 box30327_14_gram44_run0_eq (box30327_14_gram44_run32_eq)

def box30327_14_gram44 : Tree 12 := .close 43 0xb076769464a260a2a6b076b0b7a074a0421074a9a4b8a2b5b485b285b085a085408570b3a083405360a2a982b0525431823031203210b3a8a2b5a3854385b285b085a083b2a154315380318082503250815021505310
private theorem box30327_14_gram44_checked : box30327_14_gram44.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram44_run (by decide +kernel)

private def box30327_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram43_right.bind (run row30327Orientation.signs 32 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0823053203120a4b8b3a892b6a2b5b485a3854385b285825470b3a083b0524380325053205410821042103210b2853285b085a0854085b2a14051815021505320))).map Grid.toRows)
private def box30327_14_gram45_run0 : Option (Grid 12) := box30327_14_gram45_run0Rows.map Grid.ofRows
private theorem box30327_14_gram45_run0_eq : (box30327_14_gram43_right.bind (run row30327Orientation.signs 32 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0823053203120a4b8b3a892b6a2b5b485a3854385b285825470b3a083b0524380325053205410821042103210b2853285b085a0854085b2a14051815021505320)) = box30327_14_gram45_run0 := by decide +kernel

private def box30327_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram45_run0.bind (run row30327Orientation.signs 32 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0))).map Grid.toRows)
private def box30327_14_gram45_run32 : Option (Grid 12) := box30327_14_gram45_run32Rows.map Grid.ofRows
private theorem box30327_14_gram45_run32_eq : (box30327_14_gram45_run0.bind (run row30327Orientation.signs 32 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0)) = box30327_14_gram45_run32 := by decide +kernel

private def box30327_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram45_run32.bind (run row30327Orientation.signs 8 0xb076769464a26052a6b076b0b7a074a0))).map Grid.toRows)
private def box30327_14_gram45_run64 : Option (Grid 12) := box30327_14_gram45_run64Rows.map Grid.ofRows
private theorem box30327_14_gram45_run64_eq : (box30327_14_gram45_run32.bind (run row30327Orientation.signs 8 0xb076769464a26052a6b076b0b7a074a0)) = box30327_14_gram45_run64 := by decide +kernel

private theorem box30327_14_gram45_run : box30327_14_gram43_right.bind (run row30327Orientation.signs 72 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0823053203120a4b8b3a892b6a2b5b485a3854385b285825470b3a083b0524380325053205410821042103210b2853285b085a0854085b2a14051815021505320) = box30327_14_gram45_run64 :=
  run_from_eq row30327Orientation.signs 32 40 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0823053203120a4b8b3a892b6a2b5b485a3854385b285825470b3a083b0524380325053205410821042103210b2853285b085a0854085b2a14051815021505320 box30327_14_gram45_run0_eq (run_from_eq row30327Orientation.signs 32 8 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0 box30327_14_gram45_run32_eq (box30327_14_gram45_run64_eq))

def box30327_14_gram45 : Tree 12 := .close 72 0xb076769464a26052a6b076b0b7a074a0649774967694a05470b365a264a2b05260525431a6b076b0b7a074a074a9a4b8b3a8a2b5b485a3854385b28542858254a05470b365a260a2a982b0525431b7a0823053203120a4b8b3a892b6a2b5b485a3854385b285825470b3a083b0524380325053205410821042103210b2853285b085a0854085b2a14051815021505320
private theorem box30327_14_gram45_checked : box30327_14_gram45.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram45_run (by decide +kernel)

def box30327_14_gram43 : Tree 12 := .split 12 0xa385438532853251b431531053a8a3b14380318081508210 0 5 (130338333218345) box30327_14_gram44 box30327_14_gram45
private theorem box30327_14_gram43_checked : box30327_14_gram43.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram43_run box30327_14_gram43_left_eq box30327_14_gram43_right_eq box30327_14_gram44_checked box30327_14_gram45_checked

private def box30327_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram42_right.bind (run row30327Orientation.signs 32 0x95a470b3a08365a2b052a4b8b3a8b485a3854385b285908498a25381543182307230532031203250a2b532b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130))).map Grid.toRows)
private def box30327_14_gram46_run0 : Option (Grid 12) := box30327_14_gram46_run0Rows.map Grid.ofRows
private theorem box30327_14_gram46_run0_eq : (box30327_14_gram42_right.bind (run row30327Orientation.signs 32 0x95a470b3a08365a2b052a4b8b3a8b485a3854385b285908498a25381543182307230532031203250a2b532b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130)) = box30327_14_gram46_run0 := by decide +kernel

private def box30327_14_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram46_run0.bind (run row30327Orientation.signs 5 0x95a470b3a08365a2b052))).map Grid.toRows)
private def box30327_14_gram46_run32 : Option (Grid 12) := box30327_14_gram46_run32Rows.map Grid.ofRows
private theorem box30327_14_gram46_run32_eq : (box30327_14_gram46_run0.bind (run row30327Orientation.signs 5 0x95a470b3a08365a2b052)) = box30327_14_gram46_run32 := by decide +kernel

private theorem box30327_14_gram46_run : box30327_14_gram42_right.bind (run row30327Orientation.signs 37 0x95a470b3a08365a2b052a4b8b3a8b485a3854385b285908498a25381543182307230532031203250a2b532b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130) = box30327_14_gram46_run32 :=
  run_from_eq row30327Orientation.signs 32 5 0x95a470b3a08365a2b052a4b8b3a8b485a3854385b285908498a25381543182307230532031203250a2b532b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130 box30327_14_gram46_run0_eq (box30327_14_gram46_run32_eq)

private def box30327_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram46_run32 0 0 0 5 (130338333218345) false).map Grid.toRows)
private def box30327_14_gram46_left : Option (Grid 12) := box30327_14_gram46_leftRows.map Grid.ofRows
private theorem box30327_14_gram46_left_eq : splitChild? row30327Orientation.signs box30327_14_gram46_run32 0 0 0 5 (130338333218345) false = box30327_14_gram46_left := by decide +kernel

private def box30327_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram46_run32 0 0 0 5 (130338333218345) true).map Grid.toRows)
private def box30327_14_gram46_right : Option (Grid 12) := box30327_14_gram46_rightRows.map Grid.ofRows
private theorem box30327_14_gram46_right_eq : splitChild? row30327Orientation.signs box30327_14_gram46_run32 0 0 0 5 (130338333218345) true = box30327_14_gram46_right := by decide +kernel

private def box30327_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram46_left.bind (run row30327Orientation.signs 32 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a970531074a9a4b8b3a8a2b5b485a3854385b2854285905470b3a083a98295825431b7a082305320312042103210b3a8a3854385b085a085a054b0525431325021505310))).map Grid.toRows)
private def box30327_14_gram47_run0 : Option (Grid 12) := box30327_14_gram47_run0Rows.map Grid.ofRows
private theorem box30327_14_gram47_run0_eq : (box30327_14_gram46_left.bind (run row30327Orientation.signs 32 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a970531074a9a4b8b3a8a2b5b485a3854385b2854285905470b3a083a98295825431b7a082305320312042103210b3a8a3854385b085a085a054b0525431325021505310)) = box30327_14_gram47_run0 := by decide +kernel

private def box30327_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram47_run0.bind (run row30327Orientation.signs 31 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a9705310))).map Grid.toRows)
private def box30327_14_gram47_run32 : Option (Grid 12) := box30327_14_gram47_run32Rows.map Grid.ofRows
private theorem box30327_14_gram47_run32_eq : (box30327_14_gram47_run0.bind (run row30327Orientation.signs 31 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a9705310)) = box30327_14_gram47_run32 := by decide +kernel

private theorem box30327_14_gram47_run : box30327_14_gram46_left.bind (run row30327Orientation.signs 63 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a970531074a9a4b8b3a8a2b5b485a3854385b2854285905470b3a083a98295825431b7a082305320312042103210b3a8a3854385b085a085a054b0525431325021505310) = box30327_14_gram47_run32 :=
  run_from_eq row30327Orientation.signs 32 31 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a970531074a9a4b8b3a8a2b5b485a3854385b2854285905470b3a083a98295825431b7a082305320312042103210b3a8a3854385b085a085a054b0525431325021505310 box30327_14_gram47_run0_eq (box30327_14_gram47_run32_eq)

def box30327_14_gram47 : Tree 12 := .close 63 0x74a5749595a475a47594a974957474b3749295425431b7a072a07250a4b8b3a892b6b485a385438595a475a492a475b370b3a083b0525431b970a970531074a9a4b8b3a8a2b5b485a3854385b2854285905470b3a083a98295825431b7a082305320312042103210b3a8a3854385b085a085a054b0525431325021505310
private theorem box30327_14_gram47_checked : box30327_14_gram47.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram47_run (by decide +kernel)

private def box30327_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram46_right.bind (run row30327Orientation.signs 19 0x64977496769464a276b0b7a074a0421074a9a2b5b2854285b085a085b0526052405182502150))).map Grid.toRows)
private def box30327_14_gram48_run0 : Option (Grid 12) := box30327_14_gram48_run0Rows.map Grid.ofRows
private theorem box30327_14_gram48_run0_eq : (box30327_14_gram46_right.bind (run row30327Orientation.signs 19 0x64977496769464a276b0b7a074a0421074a9a2b5b2854285b085a085b0526052405182502150)) = box30327_14_gram48_run0 := by decide +kernel

private theorem box30327_14_gram48_run : box30327_14_gram46_right.bind (run row30327Orientation.signs 19 0x64977496769464a276b0b7a074a0421074a9a2b5b2854285b085a085b0526052405182502150) = box30327_14_gram48_run0 :=
  box30327_14_gram48_run0_eq

def box30327_14_gram48 : Tree 12 := .close 19 0x64977496769464a276b0b7a074a0421074a9a2b5b2854285b085a085b0526052405182502150
private theorem box30327_14_gram48_checked : box30327_14_gram48.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram48_run (by decide +kernel)

def box30327_14_gram46 : Tree 12 := .split 37 0x95a470b3a08365a2b052a4b8b3a8b485a3854385b285908498a25381543182307230532031203250a2b532b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130 0 5 (130338333218345) box30327_14_gram47 box30327_14_gram48
private theorem box30327_14_gram46_checked : box30327_14_gram46.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram46_run box30327_14_gram46_left_eq box30327_14_gram46_right_eq box30327_14_gram47_checked box30327_14_gram48_checked

def box30327_14_gram42 : Tree 12 := .split 4 0xa185408581508130 0 8 (198044980524768) box30327_14_gram43 box30327_14_gram46
private theorem box30327_14_gram42_checked : box30327_14_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram42_run box30327_14_gram42_left_eq box30327_14_gram42_right_eq box30327_14_gram43_checked box30327_14_gram46_checked

def box30327_14_gram38 : Tree 12 := .split 2 0x32102150 0 8 (186760539307031) box30327_14_gram39 box30327_14_gram42
private theorem box30327_14_gram38_checked : box30327_14_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram38_run box30327_14_gram38_left_eq box30327_14_gram38_right_eq box30327_14_gram39_checked box30327_14_gram42_checked

private def box30327_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram37_right.bind (run row30327Orientation.signs 9 0xb2a843858254541042104085405181502150))).map Grid.toRows)
private def box30327_14_gram49_run0 : Option (Grid 12) := box30327_14_gram49_run0Rows.map Grid.ofRows
private theorem box30327_14_gram49_run0_eq : (box30327_14_gram37_right.bind (run row30327Orientation.signs 9 0xb2a843858254541042104085405181502150)) = box30327_14_gram49_run0 := by decide +kernel

private theorem box30327_14_gram49_run : box30327_14_gram37_right.bind (run row30327Orientation.signs 9 0xb2a843858254541042104085405181502150) = box30327_14_gram49_run0 :=
  box30327_14_gram49_run0_eq

private def box30327_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram49_run0 0 0 0 8 (186760539307031) false).map Grid.toRows)
private def box30327_14_gram49_left : Option (Grid 12) := box30327_14_gram49_leftRows.map Grid.ofRows
private theorem box30327_14_gram49_left_eq : splitChild? row30327Orientation.signs box30327_14_gram49_run0 0 0 0 8 (186760539307031) false = box30327_14_gram49_left := by decide +kernel

private def box30327_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram49_run0 0 0 0 8 (186760539307031) true).map Grid.toRows)
private def box30327_14_gram49_right : Option (Grid 12) := box30327_14_gram49_rightRows.map Grid.ofRows
private theorem box30327_14_gram49_right_eq : splitChild? row30327Orientation.signs box30327_14_gram49_run0 0 0 0 8 (186760539307031) true = box30327_14_gram49_right := by decide +kernel

private def box30327_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram49_left.bind (run row30327Orientation.signs 4 0x637070b3b0854380))).map Grid.toRows)
private def box30327_14_gram50_run0 : Option (Grid 12) := box30327_14_gram50_run0Rows.map Grid.ofRows
private theorem box30327_14_gram50_run0_eq : (box30327_14_gram49_left.bind (run row30327Orientation.signs 4 0x637070b3b0854380)) = box30327_14_gram50_run0 := by decide +kernel

private theorem box30327_14_gram50_run : box30327_14_gram49_left.bind (run row30327Orientation.signs 4 0x637070b3b0854380) = box30327_14_gram50_run0 :=
  box30327_14_gram50_run0_eq

private def box30327_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram50_run0 0 0 0 5 (152907215653819) false).map Grid.toRows)
private def box30327_14_gram50_left : Option (Grid 12) := box30327_14_gram50_leftRows.map Grid.ofRows
private theorem box30327_14_gram50_left_eq : splitChild? row30327Orientation.signs box30327_14_gram50_run0 0 0 0 5 (152907215653819) false = box30327_14_gram50_left := by decide +kernel

private def box30327_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram50_run0 0 0 0 5 (152907215653819) true).map Grid.toRows)
private def box30327_14_gram50_right : Option (Grid 12) := box30327_14_gram50_rightRows.map Grid.ofRows
private theorem box30327_14_gram50_right_eq : splitChild? row30327Orientation.signs box30327_14_gram50_run0 0 0 0 5 (152907215653819) true = box30327_14_gram50_right := by decide +kernel

private def box30327_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram50_left.bind (run row30327Orientation.signs 21 0x31b060a2b0523120a385b285b2a4a254825470b3421042a6a3b5b4a5b485a485b085a085215053405410))).map Grid.toRows)
private def box30327_14_gram51_run0 : Option (Grid 12) := box30327_14_gram51_run0Rows.map Grid.ofRows
private theorem box30327_14_gram51_run0_eq : (box30327_14_gram50_left.bind (run row30327Orientation.signs 21 0x31b060a2b0523120a385b285b2a4a254825470b3421042a6a3b5b4a5b485a485b085a085215053405410)) = box30327_14_gram51_run0 := by decide +kernel

private theorem box30327_14_gram51_run : box30327_14_gram50_left.bind (run row30327Orientation.signs 21 0x31b060a2b0523120a385b285b2a4a254825470b3421042a6a3b5b4a5b485a485b085a085215053405410) = box30327_14_gram51_run0 :=
  box30327_14_gram51_run0_eq

private def box30327_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram51_run0 0 0 0 8 (175476098089294) false).map Grid.toRows)
private def box30327_14_gram51_left : Option (Grid 12) := box30327_14_gram51_leftRows.map Grid.ofRows
private theorem box30327_14_gram51_left_eq : splitChild? row30327Orientation.signs box30327_14_gram51_run0 0 0 0 8 (175476098089294) false = box30327_14_gram51_left := by decide +kernel

private def box30327_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_14_gram51_run0 0 0 0 8 (175476098089294) true).map Grid.toRows)
private def box30327_14_gram51_right : Option (Grid 12) := box30327_14_gram51_rightRows.map Grid.ofRows
private theorem box30327_14_gram51_right_eq : splitChild? row30327Orientation.signs box30327_14_gram51_run0 0 0 0 8 (175476098089294) true = box30327_14_gram51_right := by decide +kernel

private def box30327_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram51_left.bind (run row30327Orientation.signs 30 0x769476b0b7a074a064977496a085769470b3a08364a260a2a6b076b0b7a074a074a9a4b8b3a8a2b5a0b5b485a385b285b085a0835431538043808250))).map Grid.toRows)
private def box30327_14_gram52_run0 : Option (Grid 12) := box30327_14_gram52_run0Rows.map Grid.ofRows
private theorem box30327_14_gram52_run0_eq : (box30327_14_gram51_left.bind (run row30327Orientation.signs 30 0x769476b0b7a074a064977496a085769470b3a08364a260a2a6b076b0b7a074a074a9a4b8b3a8a2b5a0b5b485a385b285b085a0835431538043808250)) = box30327_14_gram52_run0 := by decide +kernel

private theorem box30327_14_gram52_run : box30327_14_gram51_left.bind (run row30327Orientation.signs 30 0x769476b0b7a074a064977496a085769470b3a08364a260a2a6b076b0b7a074a074a9a4b8b3a8a2b5a0b5b485a385b285b085a0835431538043808250) = box30327_14_gram52_run0 :=
  box30327_14_gram52_run0_eq

def box30327_14_gram52 : Tree 12 := .close 30 0x769476b0b7a074a064977496a085769470b3a08364a260a2a6b076b0b7a074a074a9a4b8b3a8a2b5a0b5b485a385b285b085a0835431538043808250
private theorem box30327_14_gram52_checked : box30327_14_gram52.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box30327_14_gram52_run (by decide +kernel)

private def box30327_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram51_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a243805340541082104210a4b8b4854385b085a0854085a982543143808150))).map Grid.toRows)
private def box30327_14_gram53_run0 : Option (Grid 12) := box30327_14_gram53_run0Rows.map Grid.ofRows
private theorem box30327_14_gram53_run0_eq : (box30327_14_gram51_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a243805340541082104210a4b8b4854385b085a0854085a982543143808150)) = box30327_14_gram53_run0 := by decide +kernel

private def box30327_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram53_run0.bind (run row30327Orientation.signs 21 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0))).map Grid.toRows)
private def box30327_14_gram53_run32 : Option (Grid 12) := box30327_14_gram53_run32Rows.map Grid.ofRows
private theorem box30327_14_gram53_run32_eq : (box30327_14_gram53_run0.bind (run row30327Orientation.signs 21 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0)) = box30327_14_gram53_run32 := by decide +kernel

private theorem box30327_14_gram53_run : box30327_14_gram51_right.bind (run row30327Orientation.signs 53 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a243805340541082104210a4b8b4854385b085a0854085a982543143808150) = box30327_14_gram53_run32 :=
  run_from_eq row30327Orientation.signs 32 21 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a243805340541082104210a4b8b4854385b085a0854085a982543143808150 box30327_14_gram53_run0_eq (box30327_14_gram53_run32_eq)

def box30327_14_gram53 : Tree 12 := .close 53 0x64977496769464a2a6b076b0b7a074a0a4b842a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a243805340541082104210a4b8b4854385b085a0854085a982543143808150
private theorem box30327_14_gram53_checked : box30327_14_gram53.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram53_run (by decide +kernel)

def box30327_14_gram51 : Tree 12 := .split 21 0x31b060a2b0523120a385b285b2a4a254825470b3421042a6a3b5b4a5b485a485b085a085215053405410 0 8 (175476098089294) box30327_14_gram52 box30327_14_gram53
private theorem box30327_14_gram51_checked : box30327_14_gram51.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram51_run box30327_14_gram51_left_eq box30327_14_gram51_right_eq box30327_14_gram52_checked box30327_14_gram53_checked

private def box30327_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram50_right.bind (run row30327Orientation.signs 32 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a05470b365b265a264a260a2b052a4b8b3a842a6a2b5b485a3854385b285b2a4a354825453408140b43054104210b485a4854385b085a08540854051815021505410))).map Grid.toRows)
private def box30327_14_gram54_run0 : Option (Grid 12) := box30327_14_gram54_run0Rows.map Grid.ofRows
private theorem box30327_14_gram54_run0_eq : (box30327_14_gram50_right.bind (run row30327Orientation.signs 32 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a05470b365b265a264a260a2b052a4b8b3a842a6a2b5b485a3854385b285b2a4a354825453408140b43054104210b485a4854385b085a08540854051815021505410)) = box30327_14_gram54_run0 := by decide +kernel

private def box30327_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram54_run0.bind (run row30327Orientation.signs 32 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a054))).map Grid.toRows)
private def box30327_14_gram54_run32 : Option (Grid 12) := box30327_14_gram54_run32Rows.map Grid.ofRows
private theorem box30327_14_gram54_run32_eq : (box30327_14_gram54_run0.bind (run row30327Orientation.signs 32 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a054)) = box30327_14_gram54_run32 := by decide +kernel

private def box30327_14_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram54_run32.bind (run row30327Orientation.signs 12 0xa69464a2a462a642a970649774969076769490b3906364a2))).map Grid.toRows)
private def box30327_14_gram54_run64 : Option (Grid 12) := box30327_14_gram54_run64Rows.map Grid.ofRows
private theorem box30327_14_gram54_run64_eq : (box30327_14_gram54_run32.bind (run row30327Orientation.signs 12 0xa69464a2a462a642a970649774969076769490b3906364a2)) = box30327_14_gram54_run64 := by decide +kernel

private theorem box30327_14_gram54_run : box30327_14_gram50_right.bind (run row30327Orientation.signs 76 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a05470b365b265a264a260a2b052a4b8b3a842a6a2b5b485a3854385b285b2a4a354825453408140b43054104210b485a4854385b085a08540854051815021505410) = box30327_14_gram54_run64 :=
  run_from_eq row30327Orientation.signs 32 44 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a05470b365b265a264a260a2b052a4b8b3a842a6a2b5b485a3854385b285b2a4a354825453408140b43054104210b485a4854385b085a08540854051815021505410 box30327_14_gram54_run0_eq (run_from_eq row30327Orientation.signs 32 12 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a054 box30327_14_gram54_run32_eq (box30327_14_gram54_run64_eq))

def box30327_14_gram54 : Tree 12 := .close 76 0xa69464a2a462a642a970649774969076769490b3906364a29041a6b076b063b0b7a074a093a764977496a3857694a974b964a96470b364a2918260529842a6b076b0b7a074a0534074a9a9b892b642a698b463a4b964a05470b365b265a264a260a2b052a4b8b3a842a6a2b5b485a3854385b285b2a4a354825453408140b43054104210b485a4854385b085a08540854051815021505410
private theorem box30327_14_gram54_checked : box30327_14_gram54.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram54_run (by decide +kernel)

def box30327_14_gram50 : Tree 12 := .split 4 0x637070b3b0854380 0 5 (152907215653819) box30327_14_gram51 box30327_14_gram54
private theorem box30327_14_gram50_checked : box30327_14_gram50.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram50_run box30327_14_gram50_left_eq box30327_14_gram50_right_eq box30327_14_gram51_checked box30327_14_gram54_checked

private def box30327_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram49_right.bind (run row30327Orientation.signs 32 0xa642421064977496769464a276b0b7a074a042502150541074a9a4b8a2b5b485b285b085a0858254a054805470b3a982b0526052504165b0b430541082104210a485b285b085a08540858254548081508210))).map Grid.toRows)
private def box30327_14_gram55_run0 : Option (Grid 12) := box30327_14_gram55_run0Rows.map Grid.ofRows
private theorem box30327_14_gram55_run0_eq : (box30327_14_gram49_right.bind (run row30327Orientation.signs 32 0xa642421064977496769464a276b0b7a074a042502150541074a9a4b8a2b5b485b285b085a0858254a054805470b3a982b0526052504165b0b430541082104210a485b285b085a08540858254548081508210)) = box30327_14_gram55_run0 := by decide +kernel

private def box30327_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_14_gram55_run0.bind (run row30327Orientation.signs 9 0xa642421064977496769464a276b0b7a074a0))).map Grid.toRows)
private def box30327_14_gram55_run32 : Option (Grid 12) := box30327_14_gram55_run32Rows.map Grid.ofRows
private theorem box30327_14_gram55_run32_eq : (box30327_14_gram55_run0.bind (run row30327Orientation.signs 9 0xa642421064977496769464a276b0b7a074a0)) = box30327_14_gram55_run32 := by decide +kernel

private theorem box30327_14_gram55_run : box30327_14_gram49_right.bind (run row30327Orientation.signs 41 0xa642421064977496769464a276b0b7a074a042502150541074a9a4b8a2b5b485b285b085a0858254a054805470b3a982b0526052504165b0b430541082104210a485b285b085a08540858254548081508210) = box30327_14_gram55_run32 :=
  run_from_eq row30327Orientation.signs 32 9 0xa642421064977496769464a276b0b7a074a042502150541074a9a4b8a2b5b485b285b085a0858254a054805470b3a982b0526052504165b0b430541082104210a485b285b085a08540858254548081508210 box30327_14_gram55_run0_eq (box30327_14_gram55_run32_eq)

def box30327_14_gram55 : Tree 12 := .close 41 0xa642421064977496769464a276b0b7a074a042502150541074a9a4b8a2b5b485b285b085a0858254a054805470b3a982b0526052504165b0b430541082104210a485b285b085a08540858254548081508210
private theorem box30327_14_gram55_checked : box30327_14_gram55.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box30327_14_gram55_run (by decide +kernel)

def box30327_14_gram49 : Tree 12 := .split 9 0xb2a843858254541042104085405181502150 0 8 (186760539307031) box30327_14_gram50 box30327_14_gram55
private theorem box30327_14_gram49_checked : box30327_14_gram49.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram49_run box30327_14_gram49_left_eq box30327_14_gram49_right_eq box30327_14_gram50_checked box30327_14_gram55_checked

def box30327_14_gram37 : Tree 12 := .split 1 0x8130 0 5 (141622774436082) box30327_14_gram38 box30327_14_gram49
private theorem box30327_14_gram37_checked : box30327_14_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box30327_14_gram37_run box30327_14_gram37_left_eq box30327_14_gram37_right_eq box30327_14_gram38_checked box30327_14_gram49_checked

def box30327_14_gram29 : Tree 12 := .split 0 0x0 0 8 (164191656871557) box30327_14_gram30 box30327_14_gram37
theorem box30327_14_gram29_checked : box30327_14_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box30327_14_gram29_run box30327_14_gram29_left_eq box30327_14_gram29_right_eq box30327_14_gram30_checked box30327_14_gram37_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
