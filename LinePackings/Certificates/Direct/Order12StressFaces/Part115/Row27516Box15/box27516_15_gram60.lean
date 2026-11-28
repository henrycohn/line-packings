module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27516Box15.Bounds

/-! # Gram checks for row 27516 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27516_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram18_right.bind (run row27516Orientation.signs 1 0x96b1))).map Grid.toRows)
private def box27516_15_gram60_run0 : Option (Grid 12) := box27516_15_gram60_run0Rows.map Grid.ofRows
private theorem box27516_15_gram60_run0_eq : (box27516_15_gram18_right.bind (run row27516Orientation.signs 1 0x96b1)) = box27516_15_gram60_run0 := by decide +kernel

private theorem box27516_15_gram60_run : box27516_15_gram18_right.bind (run row27516Orientation.signs 1 0x96b1) = box27516_15_gram60_run0 :=
  box27516_15_gram60_run0_eq

private def box27516_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram60_run0 0 0 5 9 (-67409182540458) false).map Grid.toRows)
private def box27516_15_gram60_left : Option (Grid 12) := box27516_15_gram60_leftRows.map Grid.ofRows
private theorem box27516_15_gram60_left_eq : splitChild? row27516Orientation.signs box27516_15_gram60_run0 0 0 5 9 (-67409182540458) false = box27516_15_gram60_left := by decide +kernel

private def box27516_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram60_run0 0 0 5 9 (-67409182540458) true).map Grid.toRows)
private def box27516_15_gram60_right : Option (Grid 12) := box27516_15_gram60_rightRows.map Grid.ofRows
private theorem box27516_15_gram60_right_eq : splitChild? row27516Orientation.signs box27516_15_gram60_run0 0 0 5 9 (-67409182540458) true = box27516_15_gram60_right := by decide +kernel

private def box27516_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram60_left.bind (run row27516Orientation.signs 1 0xb195))).map Grid.toRows)
private def box27516_15_gram61_run0 : Option (Grid 12) := box27516_15_gram61_run0Rows.map Grid.ofRows
private theorem box27516_15_gram61_run0_eq : (box27516_15_gram60_left.bind (run row27516Orientation.signs 1 0xb195)) = box27516_15_gram61_run0 := by decide +kernel

private theorem box27516_15_gram61_run : box27516_15_gram60_left.bind (run row27516Orientation.signs 1 0xb195) = box27516_15_gram61_run0 :=
  box27516_15_gram61_run0_eq

private def box27516_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram61_run0 0 0 1 9 (150916232975632) false).map Grid.toRows)
private def box27516_15_gram61_left : Option (Grid 12) := box27516_15_gram61_leftRows.map Grid.ofRows
private theorem box27516_15_gram61_left_eq : splitChild? row27516Orientation.signs box27516_15_gram61_run0 0 0 1 9 (150916232975632) false = box27516_15_gram61_left := by decide +kernel

private def box27516_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram61_run0 0 0 1 9 (150916232975632) true).map Grid.toRows)
private def box27516_15_gram61_right : Option (Grid 12) := box27516_15_gram61_rightRows.map Grid.ofRows
private theorem box27516_15_gram61_right_eq : splitChild? row27516Orientation.signs box27516_15_gram61_run0 0 0 1 9 (150916232975632) true = box27516_15_gram61_right := by decide +kernel

private def box27516_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram61_left.bind (run row27516Orientation.signs 32 0x52b992b552b3b261526192312130321065b332612190631092b632b1b261923160212190321092b6b26192312190321092b665b1b261923121609230321060944031602121606120639460944381403152108193439150919031))).map Grid.toRows)
private def box27516_15_gram62_run0 : Option (Grid 12) := box27516_15_gram62_run0Rows.map Grid.ofRows
private theorem box27516_15_gram62_run0_eq : (box27516_15_gram61_left.bind (run row27516Orientation.signs 32 0x52b992b552b3b261526192312130321065b332612190631092b632b1b261923160212190321092b6b26192312190321092b665b1b261923121609230321060944031602121606120639460944381403152108193439150919031)) = box27516_15_gram62_run0 := by decide +kernel

private def box27516_15_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram62_run0.bind (run row27516Orientation.signs 13 0x52b992b552b3b261526192312130321065b332612190631092b6))).map Grid.toRows)
private def box27516_15_gram62_run32 : Option (Grid 12) := box27516_15_gram62_run32Rows.map Grid.ofRows
private theorem box27516_15_gram62_run32_eq : (box27516_15_gram62_run0.bind (run row27516Orientation.signs 13 0x52b992b552b3b261526192312130321065b332612190631092b6)) = box27516_15_gram62_run32 := by decide +kernel

private theorem box27516_15_gram62_run : box27516_15_gram61_left.bind (run row27516Orientation.signs 45 0x52b992b552b3b261526192312130321065b332612190631092b632b1b261923160212190321092b6b26192312190321092b665b1b261923121609230321060944031602121606120639460944381403152108193439150919031) = box27516_15_gram62_run32 :=
  run_from_eq row27516Orientation.signs 32 13 0x52b992b552b3b261526192312130321065b332612190631092b632b1b261923160212190321092b6b26192312190321092b665b1b261923121609230321060944031602121606120639460944381403152108193439150919031 box27516_15_gram62_run0_eq (box27516_15_gram62_run32_eq)

def box27516_15_gram62 : Tree 12 := .close 45 0x52b992b552b3b261526192312130321065b332612190631092b632b1b261923160212190321092b6b26192312190321092b665b1b261923121609230321060944031602121606120639460944381403152108193439150919031
private theorem box27516_15_gram62_checked : box27516_15_gram62.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram62_run (by decide +kernel)

private def box27516_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram61_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_15_gram63_run0 : Option (Grid 12) := box27516_15_gram63_run0Rows.map Grid.ofRows
private theorem box27516_15_gram63_run0_eq : (box27516_15_gram61_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_15_gram63_run0 := by decide +kernel

private theorem box27516_15_gram63_run : box27516_15_gram61_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_15_gram63_run0 :=
  box27516_15_gram63_run0_eq

def box27516_15_gram63 : Tree 12 := .close 1 0x9051
private theorem box27516_15_gram63_checked : box27516_15_gram63.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram63_run (by decide +kernel)

def box27516_15_gram61 : Tree 12 := .split 1 0xb195 1 9 (150916232975632) box27516_15_gram62 box27516_15_gram63
private theorem box27516_15_gram61_checked : box27516_15_gram61.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram61_run box27516_15_gram61_left_eq box27516_15_gram61_right_eq box27516_15_gram62_checked box27516_15_gram63_checked

private theorem box27516_15_gram64_run : box27516_15_gram60_right.bind (run row27516Orientation.signs 0 0x0) = box27516_15_gram60_right :=
  run_from_zero row27516Orientation.signs 0 box27516_15_gram60_right

private def box27516_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram60_right 0 0 1 9 (165106428632195) false).map Grid.toRows)
private def box27516_15_gram64_left : Option (Grid 12) := box27516_15_gram64_leftRows.map Grid.ofRows
private theorem box27516_15_gram64_left_eq : splitChild? row27516Orientation.signs box27516_15_gram60_right 0 0 1 9 (165106428632195) false = box27516_15_gram64_left := by decide +kernel

private def box27516_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram60_right 0 0 1 9 (165106428632195) true).map Grid.toRows)
private def box27516_15_gram64_right : Option (Grid 12) := box27516_15_gram64_rightRows.map Grid.ofRows
private theorem box27516_15_gram64_right_eq : splitChild? row27516Orientation.signs box27516_15_gram60_right 0 0 1 9 (165106428632195) true = box27516_15_gram64_right := by decide +kernel

private def box27516_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram64_left.bind (run row27516Orientation.signs 5 0x60944031438181934391))).map Grid.toRows)
private def box27516_15_gram65_run0 : Option (Grid 12) := box27516_15_gram65_run0Rows.map Grid.ofRows
private theorem box27516_15_gram65_run0_eq : (box27516_15_gram64_left.bind (run row27516Orientation.signs 5 0x60944031438181934391)) = box27516_15_gram65_run0 := by decide +kernel

private theorem box27516_15_gram65_run : box27516_15_gram64_left.bind (run row27516Orientation.signs 5 0x60944031438181934391) = box27516_15_gram65_run0 :=
  box27516_15_gram65_run0_eq

private def box27516_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram65_run0 0 0 5 9 (-48642777247030) false).map Grid.toRows)
private def box27516_15_gram65_left : Option (Grid 12) := box27516_15_gram65_leftRows.map Grid.ofRows
private theorem box27516_15_gram65_left_eq : splitChild? row27516Orientation.signs box27516_15_gram65_run0 0 0 5 9 (-48642777247030) false = box27516_15_gram65_left := by decide +kernel

private def box27516_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram65_run0 0 0 5 9 (-48642777247030) true).map Grid.toRows)
private def box27516_15_gram65_right : Option (Grid 12) := box27516_15_gram65_rightRows.map Grid.ofRows
private theorem box27516_15_gram65_right_eq : splitChild? row27516Orientation.signs box27516_15_gram65_run0 0 0 5 9 (-48642777247030) true = box27516_15_gram65_right := by decide +kernel

private def box27516_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram65_left.bind (run row27516Orientation.signs 3 0x32102160b195))).map Grid.toRows)
private def box27516_15_gram66_run0 : Option (Grid 12) := box27516_15_gram66_run0Rows.map Grid.ofRows
private theorem box27516_15_gram66_run0_eq : (box27516_15_gram65_left.bind (run row27516Orientation.signs 3 0x32102160b195)) = box27516_15_gram66_run0 := by decide +kernel

private theorem box27516_15_gram66_run : box27516_15_gram65_left.bind (run row27516Orientation.signs 3 0x32102160b195) = box27516_15_gram66_run0 :=
  box27516_15_gram66_run0_eq

private def box27516_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram66_run0 0 0 1 9 (147253687338521) false).map Grid.toRows)
private def box27516_15_gram66_left : Option (Grid 12) := box27516_15_gram66_leftRows.map Grid.ofRows
private theorem box27516_15_gram66_left_eq : splitChild? row27516Orientation.signs box27516_15_gram66_run0 0 0 1 9 (147253687338521) false = box27516_15_gram66_left := by decide +kernel

private def box27516_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram66_run0 0 0 1 9 (147253687338521) true).map Grid.toRows)
private def box27516_15_gram66_right : Option (Grid 12) := box27516_15_gram66_rightRows.map Grid.ofRows
private theorem box27516_15_gram66_right_eq : splitChild? row27516Orientation.signs box27516_15_gram66_run0 0 0 1 9 (147253687338521) true = box27516_15_gram66_right := by decide +kernel

private def box27516_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram66_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031))).map Grid.toRows)
private def box27516_15_gram67_run0 : Option (Grid 12) := box27516_15_gram67_run0Rows.map Grid.ofRows
private theorem box27516_15_gram67_run0_eq : (box27516_15_gram66_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031)) = box27516_15_gram67_run0 := by decide +kernel

private theorem box27516_15_gram67_run : box27516_15_gram66_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031) = box27516_15_gram67_run0 :=
  box27516_15_gram67_run0_eq

def box27516_15_gram67 : Tree 12 := .close 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031
private theorem box27516_15_gram67_checked : box27516_15_gram67.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram67_run (by decide +kernel)

private def box27516_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram66_right.bind (run row27516Orientation.signs 32 0x10b3b361b06163416321602121808270874082306320612032106094706232b160814081b261b03180312160764086b9b195b0956194609484938193804396b1b891439150919031))).map Grid.toRows)
private def box27516_15_gram68_run0 : Option (Grid 12) := box27516_15_gram68_run0Rows.map Grid.ofRows
private theorem box27516_15_gram68_run0_eq : (box27516_15_gram66_right.bind (run row27516Orientation.signs 32 0x10b3b361b06163416321602121808270874082306320612032106094706232b160814081b261b03180312160764086b9b195b0956194609484938193804396b1b891439150919031)) = box27516_15_gram68_run0 := by decide +kernel

private def box27516_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram68_run0.bind (run row27516Orientation.signs 4 0x10b3b361b0616341))).map Grid.toRows)
private def box27516_15_gram68_run32 : Option (Grid 12) := box27516_15_gram68_run32Rows.map Grid.ofRows
private theorem box27516_15_gram68_run32_eq : (box27516_15_gram68_run0.bind (run row27516Orientation.signs 4 0x10b3b361b0616341)) = box27516_15_gram68_run32 := by decide +kernel

private theorem box27516_15_gram68_run : box27516_15_gram66_right.bind (run row27516Orientation.signs 36 0x10b3b361b06163416321602121808270874082306320612032106094706232b160814081b261b03180312160764086b9b195b0956194609484938193804396b1b891439150919031) = box27516_15_gram68_run32 :=
  run_from_eq row27516Orientation.signs 32 4 0x10b3b361b06163416321602121808270874082306320612032106094706232b160814081b261b03180312160764086b9b195b0956194609484938193804396b1b891439150919031 box27516_15_gram68_run0_eq (box27516_15_gram68_run32_eq)

def box27516_15_gram68 : Tree 12 := .close 36 0x10b3b361b06163416321602121808270874082306320612032106094706232b160814081b261b03180312160764086b9b195b0956194609484938193804396b1b891439150919031
private theorem box27516_15_gram68_checked : box27516_15_gram68.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram68_run (by decide +kernel)

def box27516_15_gram66 : Tree 12 := .split 3 0x32102160b195 1 9 (147253687338521) box27516_15_gram67 box27516_15_gram68
private theorem box27516_15_gram66_checked : box27516_15_gram66.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram66_run box27516_15_gram66_left_eq box27516_15_gram66_right_eq box27516_15_gram67_checked box27516_15_gram68_checked

private def box27516_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram65_right.bind (run row27516Orientation.signs 4 0x3210b895b1952160))).map Grid.toRows)
private def box27516_15_gram69_run0 : Option (Grid 12) := box27516_15_gram69_run0Rows.map Grid.ofRows
private theorem box27516_15_gram69_run0_eq : (box27516_15_gram65_right.bind (run row27516Orientation.signs 4 0x3210b895b1952160)) = box27516_15_gram69_run0 := by decide +kernel

private theorem box27516_15_gram69_run : box27516_15_gram65_right.bind (run row27516Orientation.signs 4 0x3210b895b1952160) = box27516_15_gram69_run0 :=
  box27516_15_gram69_run0_eq

private def box27516_15_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram69_run0 0 0 1 9 (147253687338521) false).map Grid.toRows)
private def box27516_15_gram69_left : Option (Grid 12) := box27516_15_gram69_leftRows.map Grid.ofRows
private theorem box27516_15_gram69_left_eq : splitChild? row27516Orientation.signs box27516_15_gram69_run0 0 0 1 9 (147253687338521) false = box27516_15_gram69_left := by decide +kernel

private def box27516_15_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27516Orientation.signs box27516_15_gram69_run0 0 0 1 9 (147253687338521) true).map Grid.toRows)
private def box27516_15_gram69_right : Option (Grid 12) := box27516_15_gram69_rightRows.map Grid.ofRows
private theorem box27516_15_gram69_right_eq : splitChild? row27516Orientation.signs box27516_15_gram69_run0 0 0 1 9 (147253687338521) true = box27516_15_gram69_right := by decide +kernel

private def box27516_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram69_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031))).map Grid.toRows)
private def box27516_15_gram70_run0 : Option (Grid 12) := box27516_15_gram70_run0Rows.map Grid.ofRows
private theorem box27516_15_gram70_run0_eq : (box27516_15_gram69_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031)) = box27516_15_gram70_run0 := by decide +kernel

private theorem box27516_15_gram70_run : box27516_15_gram69_left.bind (run row27516Orientation.signs 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031) = box27516_15_gram70_run0 :=
  box27516_15_gram70_run0_eq

def box27516_15_gram70 : Tree 12 := .close 32 0x10939061963163216021213061203210326160316321216063106021219092b66391b26192312160612032106094403160212160923061206394609443919031
private theorem box27516_15_gram70_checked : box27516_15_gram70.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram69_left = true :=
  Tree.checkToFrom_close_eq box27516_15_gram70_run (by decide +kernel)

private def box27516_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram69_right.bind (run row27516Orientation.signs 32 0x6031632160212130612060944081326163418490218082708740823061206094706263b132b160814081b26180312160764086b9b1956194609484938193804396b143919031))).map Grid.toRows)
private def box27516_15_gram71_run0 : Option (Grid 12) := box27516_15_gram71_run0Rows.map Grid.ofRows
private theorem box27516_15_gram71_run0_eq : (box27516_15_gram69_right.bind (run row27516Orientation.signs 32 0x6031632160212130612060944081326163418490218082708740823061206094706263b132b160814081b26180312160764086b9b1956194609484938193804396b143919031)) = box27516_15_gram71_run0 := by decide +kernel

private def box27516_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram71_run0.bind (run row27516Orientation.signs 3 0x603163216021))).map Grid.toRows)
private def box27516_15_gram71_run32 : Option (Grid 12) := box27516_15_gram71_run32Rows.map Grid.ofRows
private theorem box27516_15_gram71_run32_eq : (box27516_15_gram71_run0.bind (run row27516Orientation.signs 3 0x603163216021)) = box27516_15_gram71_run32 := by decide +kernel

private theorem box27516_15_gram71_run : box27516_15_gram69_right.bind (run row27516Orientation.signs 35 0x6031632160212130612060944081326163418490218082708740823061206094706263b132b160814081b26180312160764086b9b1956194609484938193804396b143919031) = box27516_15_gram71_run32 :=
  run_from_eq row27516Orientation.signs 32 3 0x6031632160212130612060944081326163418490218082708740823061206094706263b132b160814081b26180312160764086b9b1956194609484938193804396b143919031 box27516_15_gram71_run0_eq (box27516_15_gram71_run32_eq)

def box27516_15_gram71 : Tree 12 := .close 35 0x6031632160212130612060944081326163418490218082708740823061206094706263b132b160814081b26180312160764086b9b1956194609484938193804396b143919031
private theorem box27516_15_gram71_checked : box27516_15_gram71.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram69_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram71_run (by decide +kernel)

def box27516_15_gram69 : Tree 12 := .split 4 0x3210b895b1952160 1 9 (147253687338521) box27516_15_gram70 box27516_15_gram71
private theorem box27516_15_gram69_checked : box27516_15_gram69.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram69_run box27516_15_gram69_left_eq box27516_15_gram69_right_eq box27516_15_gram70_checked box27516_15_gram71_checked

def box27516_15_gram65 : Tree 12 := .split 5 0x60944031438181934391 5 9 (-48642777247030) box27516_15_gram66 box27516_15_gram69
private theorem box27516_15_gram65_checked : box27516_15_gram65.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram64_left = true :=
  Tree.checkToFrom_split_eq box27516_15_gram65_run box27516_15_gram65_left_eq box27516_15_gram65_right_eq box27516_15_gram66_checked box27516_15_gram69_checked

private def box27516_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27516_15_gram64_right.bind (run row27516Orientation.signs 1 0x9051))).map Grid.toRows)
private def box27516_15_gram72_run0 : Option (Grid 12) := box27516_15_gram72_run0Rows.map Grid.ofRows
private theorem box27516_15_gram72_run0_eq : (box27516_15_gram64_right.bind (run row27516Orientation.signs 1 0x9051)) = box27516_15_gram72_run0 := by decide +kernel

private theorem box27516_15_gram72_run : box27516_15_gram64_right.bind (run row27516Orientation.signs 1 0x9051) = box27516_15_gram72_run0 :=
  box27516_15_gram72_run0_eq

def box27516_15_gram72 : Tree 12 := .close 1 0x9051
private theorem box27516_15_gram72_checked : box27516_15_gram72.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box27516_15_gram72_run (by decide +kernel)

def box27516_15_gram64 : Tree 12 := .split 0 0x0 1 9 (165106428632195) box27516_15_gram65 box27516_15_gram72
private theorem box27516_15_gram64_checked : box27516_15_gram64.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram64_run box27516_15_gram64_left_eq box27516_15_gram64_right_eq box27516_15_gram65_checked box27516_15_gram72_checked

def box27516_15_gram60 : Tree 12 := .split 1 0x96b1 5 9 (-67409182540458) box27516_15_gram61 box27516_15_gram64
theorem box27516_15_gram60_checked : box27516_15_gram60.checkToFrom row27516Orientation.signs (fun _ => false) box27516_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box27516_15_gram60_run box27516_15_gram60_left_eq box27516_15_gram60_right_eq box27516_15_gram61_checked box27516_15_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
