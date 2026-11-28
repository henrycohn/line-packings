module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box11.Bounds

/-! # Gram checks for row 12112 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_11_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram228_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_11_gram229_run0 : Option (Grid 12) := box12112_11_gram229_run0Rows.map Grid.ofRows
private theorem box12112_11_gram229_run0_eq : (box12112_11_gram228_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_11_gram229_run0 := by decide +kernel

private theorem box12112_11_gram229_run : box12112_11_gram228_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_11_gram229_run0 :=
  box12112_11_gram229_run0_eq

private def box12112_11_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram229_run0 0 0 2 8 (-66143816184665) false).map Grid.toRows)
private def box12112_11_gram229_left : Option (Grid 12) := box12112_11_gram229_leftRows.map Grid.ofRows
private theorem box12112_11_gram229_left_eq : splitChild? row12112Orientation.signs box12112_11_gram229_run0 0 0 2 8 (-66143816184665) false = box12112_11_gram229_left := by decide +kernel

private def box12112_11_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram229_run0 0 0 2 8 (-66143816184665) true).map Grid.toRows)
private def box12112_11_gram229_right : Option (Grid 12) := box12112_11_gram229_rightRows.map Grid.ofRows
private theorem box12112_11_gram229_right_eq : splitChild? row12112Orientation.signs box12112_11_gram229_run0 0 0 2 8 (-66143816184665) true = box12112_11_gram229_right := by decide +kernel

private theorem box12112_11_gram230_run : box12112_11_gram229_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram229_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram229_left

private def box12112_11_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram229_left 0 0 2 3 (52301262097530) false).map Grid.toRows)
private def box12112_11_gram230_left : Option (Grid 12) := box12112_11_gram230_leftRows.map Grid.ofRows
private theorem box12112_11_gram230_left_eq : splitChild? row12112Orientation.signs box12112_11_gram229_left 0 0 2 3 (52301262097530) false = box12112_11_gram230_left := by decide +kernel

private def box12112_11_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram229_left 0 0 2 3 (52301262097530) true).map Grid.toRows)
private def box12112_11_gram230_right : Option (Grid 12) := box12112_11_gram230_rightRows.map Grid.ofRows
private theorem box12112_11_gram230_right_eq : splitChild? row12112Orientation.signs box12112_11_gram229_left 0 0 2 3 (52301262097530) true = box12112_11_gram230_right := by decide +kernel

private def box12112_11_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram230_left.bind (run row12112Orientation.signs 3 0x865265326032))).map Grid.toRows)
private def box12112_11_gram231_run0 : Option (Grid 12) := box12112_11_gram231_run0Rows.map Grid.ofRows
private theorem box12112_11_gram231_run0_eq : (box12112_11_gram230_left.bind (run row12112Orientation.signs 3 0x865265326032)) = box12112_11_gram231_run0 := by decide +kernel

private theorem box12112_11_gram231_run : box12112_11_gram230_left.bind (run row12112Orientation.signs 3 0x865265326032) = box12112_11_gram231_run0 :=
  box12112_11_gram231_run0_eq

private def box12112_11_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram231_run0 0 0 3 6 (-58167268498299) false).map Grid.toRows)
private def box12112_11_gram231_left : Option (Grid 12) := box12112_11_gram231_leftRows.map Grid.ofRows
private theorem box12112_11_gram231_left_eq : splitChild? row12112Orientation.signs box12112_11_gram231_run0 0 0 3 6 (-58167268498299) false = box12112_11_gram231_left := by decide +kernel

private def box12112_11_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram231_run0 0 0 3 6 (-58167268498299) true).map Grid.toRows)
private def box12112_11_gram231_right : Option (Grid 12) := box12112_11_gram231_rightRows.map Grid.ofRows
private theorem box12112_11_gram231_right_eq : splitChild? row12112Orientation.signs box12112_11_gram231_run0 0 0 3 6 (-58167268498299) true = box12112_11_gram231_right := by decide +kernel

private def box12112_11_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram231_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
private def box12112_11_gram232_run0 : Option (Grid 12) := box12112_11_gram232_run0Rows.map Grid.ofRows
private theorem box12112_11_gram232_run0_eq : (box12112_11_gram231_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_11_gram232_run0 := by decide +kernel

private theorem box12112_11_gram232_run : box12112_11_gram231_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_11_gram232_run0 :=
  box12112_11_gram232_run0_eq

private def box12112_11_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram232_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram232_left : Option (Grid 12) := box12112_11_gram232_leftRows.map Grid.ofRows
private theorem box12112_11_gram232_left_eq : splitChild? row12112Orientation.signs box12112_11_gram232_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram232_left := by decide +kernel

private def box12112_11_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram232_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram232_right : Option (Grid 12) := box12112_11_gram232_rightRows.map Grid.ofRows
private theorem box12112_11_gram232_right_eq : splitChild? row12112Orientation.signs box12112_11_gram232_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram232_right := by decide +kernel

private def box12112_11_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram232_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_11_gram233_run0 : Option (Grid 12) := box12112_11_gram233_run0Rows.map Grid.ofRows
private theorem box12112_11_gram233_run0_eq : (box12112_11_gram232_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_11_gram233_run0 := by decide +kernel

private theorem box12112_11_gram233_run : box12112_11_gram232_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_11_gram233_run0 :=
  box12112_11_gram233_run0_eq

private def box12112_11_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram233_run0 0 0 2 3 (35912425408523) false).map Grid.toRows)
private def box12112_11_gram233_left : Option (Grid 12) := box12112_11_gram233_leftRows.map Grid.ofRows
private theorem box12112_11_gram233_left_eq : splitChild? row12112Orientation.signs box12112_11_gram233_run0 0 0 2 3 (35912425408523) false = box12112_11_gram233_left := by decide +kernel

private def box12112_11_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram233_run0 0 0 2 3 (35912425408523) true).map Grid.toRows)
private def box12112_11_gram233_right : Option (Grid 12) := box12112_11_gram233_rightRows.map Grid.ofRows
private theorem box12112_11_gram233_right_eq : splitChild? row12112Orientation.signs box12112_11_gram233_run0 0 0 2 3 (35912425408523) true = box12112_11_gram233_right := by decide +kernel

private def box12112_11_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram233_left.bind (run row12112Orientation.signs 22 0x8641843143966194648043108431403143104031918393624381928393628132928681638632613260322130))).map Grid.toRows)
private def box12112_11_gram234_run0 : Option (Grid 12) := box12112_11_gram234_run0Rows.map Grid.ofRows
private theorem box12112_11_gram234_run0_eq : (box12112_11_gram233_left.bind (run row12112Orientation.signs 22 0x8641843143966194648043108431403143104031918393624381928393628132928681638632613260322130)) = box12112_11_gram234_run0 := by decide +kernel

private theorem box12112_11_gram234_run : box12112_11_gram233_left.bind (run row12112Orientation.signs 22 0x8641843143966194648043108431403143104031918393624381928393628132928681638632613260322130) = box12112_11_gram234_run0 :=
  box12112_11_gram234_run0_eq

def box12112_11_gram234 : Tree 12 := .close 22 0x8641843143966194648043108431403143104031918393624381928393628132928681638632613260322130
private theorem box12112_11_gram234_checked : box12112_11_gram234.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram233_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram234_run (by decide +kernel)

private def box12112_11_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram233_right.bind (run row12112Orientation.signs 22 0x8641843186214321431042966194403164804310403143819283918293628632813261328032603292712130))).map Grid.toRows)
private def box12112_11_gram235_run0 : Option (Grid 12) := box12112_11_gram235_run0Rows.map Grid.ofRows
private theorem box12112_11_gram235_run0_eq : (box12112_11_gram233_right.bind (run row12112Orientation.signs 22 0x8641843186214321431042966194403164804310403143819283918293628632813261328032603292712130)) = box12112_11_gram235_run0 := by decide +kernel

private theorem box12112_11_gram235_run : box12112_11_gram233_right.bind (run row12112Orientation.signs 22 0x8641843186214321431042966194403164804310403143819283918293628632813261328032603292712130) = box12112_11_gram235_run0 :=
  box12112_11_gram235_run0_eq

def box12112_11_gram235 : Tree 12 := .close 22 0x8641843186214321431042966194403164804310403143819283918293628632813261328032603292712130
private theorem box12112_11_gram235_checked : box12112_11_gram235.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram233_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram235_run (by decide +kernel)

def box12112_11_gram233 : Tree 12 := .split 1 0x7283 2 3 (35912425408523) box12112_11_gram234 box12112_11_gram235
private theorem box12112_11_gram233_checked : box12112_11_gram233.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram232_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram233_run box12112_11_gram233_left_eq box12112_11_gram233_right_eq box12112_11_gram234_checked box12112_11_gram235_checked

private def box12112_11_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram232_right.bind (run row12112Orientation.signs 2 0x42858632))).map Grid.toRows)
private def box12112_11_gram236_run0 : Option (Grid 12) := box12112_11_gram236_run0Rows.map Grid.ofRows
private theorem box12112_11_gram236_run0_eq : (box12112_11_gram232_right.bind (run row12112Orientation.signs 2 0x42858632)) = box12112_11_gram236_run0 := by decide +kernel

private theorem box12112_11_gram236_run : box12112_11_gram232_right.bind (run row12112Orientation.signs 2 0x42858632) = box12112_11_gram236_run0 :=
  box12112_11_gram236_run0_eq

private def box12112_11_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram236_run0 0 0 2 3 (35912425408523) false).map Grid.toRows)
private def box12112_11_gram236_left : Option (Grid 12) := box12112_11_gram236_leftRows.map Grid.ofRows
private theorem box12112_11_gram236_left_eq : splitChild? row12112Orientation.signs box12112_11_gram236_run0 0 0 2 3 (35912425408523) false = box12112_11_gram236_left := by decide +kernel

private def box12112_11_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram236_run0 0 0 2 3 (35912425408523) true).map Grid.toRows)
private def box12112_11_gram236_right : Option (Grid 12) := box12112_11_gram236_rightRows.map Grid.ofRows
private theorem box12112_11_gram236_right_eq : splitChild? row12112Orientation.signs box12112_11_gram236_run0 0 0 2 3 (35912425408523) true = box12112_11_gram236_right := by decide +kernel

private def box12112_11_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram236_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632))).map Grid.toRows)
private def box12112_11_gram237_run0 : Option (Grid 12) := box12112_11_gram237_run0Rows.map Grid.ofRows
private theorem box12112_11_gram237_run0_eq : (box12112_11_gram236_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632)) = box12112_11_gram237_run0 := by decide +kernel

private theorem box12112_11_gram237_run : box12112_11_gram236_left.bind (run row12112Orientation.signs 5 0x63b7768363b776838632) = box12112_11_gram237_run0 :=
  box12112_11_gram237_run0_eq

def box12112_11_gram237 : Tree 12 := .close 5 0x63b7768363b776838632
private theorem box12112_11_gram237_checked : box12112_11_gram237.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram236_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram237_run (by decide +kernel)

private def box12112_11_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram236_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130))).map Grid.toRows)
private def box12112_11_gram238_run0 : Option (Grid 12) := box12112_11_gram238_run0Rows.map Grid.ofRows
private theorem box12112_11_gram238_run0_eq : (box12112_11_gram236_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130)) = box12112_11_gram238_run0 := by decide +kernel

private theorem box12112_11_gram238_run : box12112_11_gram236_right.bind (run row12112Orientation.signs 10 0x8431432184604310421040314381813260322130) = box12112_11_gram238_run0 :=
  box12112_11_gram238_run0_eq

def box12112_11_gram238 : Tree 12 := .close 10 0x8431432184604310421040314381813260322130
private theorem box12112_11_gram238_checked : box12112_11_gram238.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram236_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram238_run (by decide +kernel)

def box12112_11_gram236 : Tree 12 := .split 2 0x42858632 2 3 (35912425408523) box12112_11_gram237 box12112_11_gram238
private theorem box12112_11_gram236_checked : box12112_11_gram236.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram232_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram236_run box12112_11_gram236_left_eq box12112_11_gram236_right_eq box12112_11_gram237_checked box12112_11_gram238_checked

def box12112_11_gram232 : Tree 12 := .split 2 0x61306032 2 8 (-89453929917239) box12112_11_gram233 box12112_11_gram236
private theorem box12112_11_gram232_checked : box12112_11_gram232.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram231_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram232_run box12112_11_gram232_left_eq box12112_11_gram232_right_eq box12112_11_gram233_checked box12112_11_gram236_checked

private def box12112_11_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram231_right.bind (run row12112Orientation.signs 4 0x8632865265326130))).map Grid.toRows)
private def box12112_11_gram239_run0 : Option (Grid 12) := box12112_11_gram239_run0Rows.map Grid.ofRows
private theorem box12112_11_gram239_run0_eq : (box12112_11_gram231_right.bind (run row12112Orientation.signs 4 0x8632865265326130)) = box12112_11_gram239_run0 := by decide +kernel

private theorem box12112_11_gram239_run : box12112_11_gram231_right.bind (run row12112Orientation.signs 4 0x8632865265326130) = box12112_11_gram239_run0 :=
  box12112_11_gram239_run0_eq

private def box12112_11_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram239_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram239_left : Option (Grid 12) := box12112_11_gram239_leftRows.map Grid.ofRows
private theorem box12112_11_gram239_left_eq : splitChild? row12112Orientation.signs box12112_11_gram239_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram239_left := by decide +kernel

private def box12112_11_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram239_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram239_right : Option (Grid 12) := box12112_11_gram239_rightRows.map Grid.ofRows
private theorem box12112_11_gram239_right_eq : splitChild? row12112Orientation.signs box12112_11_gram239_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram239_right := by decide +kernel

private def box12112_11_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram239_left.bind (run row12112Orientation.signs 3 0x928393629286))).map Grid.toRows)
private def box12112_11_gram240_run0 : Option (Grid 12) := box12112_11_gram240_run0Rows.map Grid.ofRows
private theorem box12112_11_gram240_run0_eq : (box12112_11_gram239_left.bind (run row12112Orientation.signs 3 0x928393629286)) = box12112_11_gram240_run0 := by decide +kernel

private theorem box12112_11_gram240_run : box12112_11_gram239_left.bind (run row12112Orientation.signs 3 0x928393629286) = box12112_11_gram240_run0 :=
  box12112_11_gram240_run0_eq

private def box12112_11_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram240_run0 0 0 2 3 (35912425408523) false).map Grid.toRows)
private def box12112_11_gram240_left : Option (Grid 12) := box12112_11_gram240_leftRows.map Grid.ofRows
private theorem box12112_11_gram240_left_eq : splitChild? row12112Orientation.signs box12112_11_gram240_run0 0 0 2 3 (35912425408523) false = box12112_11_gram240_left := by decide +kernel

private def box12112_11_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram240_run0 0 0 2 3 (35912425408523) true).map Grid.toRows)
private def box12112_11_gram240_right : Option (Grid 12) := box12112_11_gram240_rightRows.map Grid.ofRows
private theorem box12112_11_gram240_right_eq : splitChild? row12112Orientation.signs box12112_11_gram240_run0 0 0 2 3 (35912425408523) true = box12112_11_gram240_right := by decide +kernel

private def box12112_11_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram240_left.bind (run row12112Orientation.signs 16 0x32b772b6b273b26363b7b3877683b873b863b372863263b7b276768372838632))).map Grid.toRows)
private def box12112_11_gram241_run0 : Option (Grid 12) := box12112_11_gram241_run0Rows.map Grid.ofRows
private theorem box12112_11_gram241_run0_eq : (box12112_11_gram240_left.bind (run row12112Orientation.signs 16 0x32b772b6b273b26363b7b3877683b873b863b372863263b7b276768372838632)) = box12112_11_gram241_run0 := by decide +kernel

private theorem box12112_11_gram241_run : box12112_11_gram240_left.bind (run row12112Orientation.signs 16 0x32b772b6b273b26363b7b3877683b873b863b372863263b7b276768372838632) = box12112_11_gram241_run0 :=
  box12112_11_gram241_run0_eq

def box12112_11_gram241 : Tree 12 := .close 16 0x32b772b6b273b26363b7b3877683b873b863b372863263b7b276768372838632
private theorem box12112_11_gram241_checked : box12112_11_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram240_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram241_run (by decide +kernel)

private def box12112_11_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram240_right.bind (run row12112Orientation.signs 17 0x86418431432143104296619440316480431040314381918281326132803260322130))).map Grid.toRows)
private def box12112_11_gram242_run0 : Option (Grid 12) := box12112_11_gram242_run0Rows.map Grid.ofRows
private theorem box12112_11_gram242_run0_eq : (box12112_11_gram240_right.bind (run row12112Orientation.signs 17 0x86418431432143104296619440316480431040314381918281326132803260322130)) = box12112_11_gram242_run0 := by decide +kernel

private theorem box12112_11_gram242_run : box12112_11_gram240_right.bind (run row12112Orientation.signs 17 0x86418431432143104296619440316480431040314381918281326132803260322130) = box12112_11_gram242_run0 :=
  box12112_11_gram242_run0_eq

def box12112_11_gram242 : Tree 12 := .close 17 0x86418431432143104296619440316480431040314381918281326132803260322130
private theorem box12112_11_gram242_checked : box12112_11_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram240_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram242_run (by decide +kernel)

def box12112_11_gram240 : Tree 12 := .split 3 0x928393629286 2 3 (35912425408523) box12112_11_gram241 box12112_11_gram242
private theorem box12112_11_gram240_checked : box12112_11_gram240.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram239_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram240_run box12112_11_gram240_left_eq box12112_11_gram240_right_eq box12112_11_gram241_checked box12112_11_gram242_checked

private def box12112_11_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram239_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632))).map Grid.toRows)
private def box12112_11_gram243_run0 : Option (Grid 12) := box12112_11_gram243_run0Rows.map Grid.ofRows
private theorem box12112_11_gram243_run0_eq : (box12112_11_gram239_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632)) = box12112_11_gram243_run0 := by decide +kernel

private theorem box12112_11_gram243_run : box12112_11_gram239_right.bind (run row12112Orientation.signs 6 0x63b77683863263b776838632) = box12112_11_gram243_run0 :=
  box12112_11_gram243_run0_eq

def box12112_11_gram243 : Tree 12 := .close 6 0x63b77683863263b776838632
private theorem box12112_11_gram243_checked : box12112_11_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram239_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram243_run (by decide +kernel)

def box12112_11_gram239 : Tree 12 := .split 4 0x8632865265326130 2 8 (-89453929917239) box12112_11_gram240 box12112_11_gram243
private theorem box12112_11_gram239_checked : box12112_11_gram239.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram231_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram239_run box12112_11_gram239_left_eq box12112_11_gram239_right_eq box12112_11_gram240_checked box12112_11_gram243_checked

def box12112_11_gram231 : Tree 12 := .split 3 0x865265326032 3 6 (-58167268498299) box12112_11_gram232 box12112_11_gram239
private theorem box12112_11_gram231_checked : box12112_11_gram231.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram230_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram231_run box12112_11_gram231_left_eq box12112_11_gram231_right_eq box12112_11_gram232_checked box12112_11_gram239_checked

private theorem box12112_11_gram244_run : box12112_11_gram230_right.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram230_right :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram230_right

private def box12112_11_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram230_right 0 0 3 6 (-58167268498299) false).map Grid.toRows)
private def box12112_11_gram244_left : Option (Grid 12) := box12112_11_gram244_leftRows.map Grid.ofRows
private theorem box12112_11_gram244_left_eq : splitChild? row12112Orientation.signs box12112_11_gram230_right 0 0 3 6 (-58167268498299) false = box12112_11_gram244_left := by decide +kernel

private def box12112_11_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram230_right 0 0 3 6 (-58167268498299) true).map Grid.toRows)
private def box12112_11_gram244_right : Option (Grid 12) := box12112_11_gram244_rightRows.map Grid.ofRows
private theorem box12112_11_gram244_right_eq : splitChild? row12112Orientation.signs box12112_11_gram230_right 0 0 3 6 (-58167268498299) true = box12112_11_gram244_right := by decide +kernel

private theorem box12112_11_gram245_run : box12112_11_gram244_left.bind (run row12112Orientation.signs 0 0x0) = box12112_11_gram244_left :=
  run_from_zero row12112Orientation.signs 0 box12112_11_gram244_left

private def box12112_11_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram244_left 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram245_left : Option (Grid 12) := box12112_11_gram245_leftRows.map Grid.ofRows
private theorem box12112_11_gram245_left_eq : splitChild? row12112Orientation.signs box12112_11_gram244_left 0 0 2 8 (-89453929917239) false = box12112_11_gram245_left := by decide +kernel

private def box12112_11_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram244_left 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram245_right : Option (Grid 12) := box12112_11_gram245_rightRows.map Grid.ofRows
private theorem box12112_11_gram245_right_eq : splitChild? row12112Orientation.signs box12112_11_gram244_left 0 0 2 8 (-89453929917239) true = box12112_11_gram245_right := by decide +kernel

private def box12112_11_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram245_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_11_gram246_run0 : Option (Grid 12) := box12112_11_gram246_run0Rows.map Grid.ofRows
private theorem box12112_11_gram246_run0_eq : (box12112_11_gram245_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_11_gram246_run0 := by decide +kernel

private theorem box12112_11_gram246_run : box12112_11_gram245_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_11_gram246_run0 :=
  box12112_11_gram246_run0_eq

private def box12112_11_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram246_run0 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram246_left : Option (Grid 12) := box12112_11_gram246_leftRows.map Grid.ofRows
private theorem box12112_11_gram246_left_eq : splitChild? row12112Orientation.signs box12112_11_gram246_run0 0 0 2 3 (68690098786537) false = box12112_11_gram246_left := by decide +kernel

private def box12112_11_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram246_run0 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram246_right : Option (Grid 12) := box12112_11_gram246_rightRows.map Grid.ofRows
private theorem box12112_11_gram246_right_eq : splitChild? row12112Orientation.signs box12112_11_gram246_run0 0 0 2 3 (68690098786537) true = box12112_11_gram246_right := by decide +kernel

private def box12112_11_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram246_left.bind (run row12112Orientation.signs 14 0x82969285956386526598956395629362653292717283538286322130))).map Grid.toRows)
private def box12112_11_gram247_run0 : Option (Grid 12) := box12112_11_gram247_run0Rows.map Grid.ofRows
private theorem box12112_11_gram247_run0_eq : (box12112_11_gram246_left.bind (run row12112Orientation.signs 14 0x82969285956386526598956395629362653292717283538286322130)) = box12112_11_gram247_run0 := by decide +kernel

private theorem box12112_11_gram247_run : box12112_11_gram246_left.bind (run row12112Orientation.signs 14 0x82969285956386526598956395629362653292717283538286322130) = box12112_11_gram247_run0 :=
  box12112_11_gram247_run0_eq

def box12112_11_gram247 : Tree 12 := .close 14 0x82969285956386526598956395629362653292717283538286322130
private theorem box12112_11_gram247_checked : box12112_11_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram246_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram247_run (by decide +kernel)

private def box12112_11_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram246_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_11_gram248_run0 : Option (Grid 12) := box12112_11_gram248_run0Rows.map Grid.ofRows
private theorem box12112_11_gram248_run0_eq : (box12112_11_gram246_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_11_gram248_run0 := by decide +kernel

private theorem box12112_11_gram248_run : box12112_11_gram246_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_11_gram248_run0 :=
  box12112_11_gram248_run0_eq

def box12112_11_gram248 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_11_gram248_checked : box12112_11_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram246_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram248_run (by decide +kernel)

def box12112_11_gram246 : Tree 12 := .split 1 0x7283 2 3 (68690098786537) box12112_11_gram247 box12112_11_gram248
private theorem box12112_11_gram246_checked : box12112_11_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram245_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram246_run box12112_11_gram246_left_eq box12112_11_gram246_right_eq box12112_11_gram247_checked box12112_11_gram248_checked

private def box12112_11_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram245_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_11_gram249_run0 : Option (Grid 12) := box12112_11_gram249_run0Rows.map Grid.ofRows
private theorem box12112_11_gram249_run0_eq : (box12112_11_gram245_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_11_gram249_run0 := by decide +kernel

private theorem box12112_11_gram249_run : box12112_11_gram245_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_11_gram249_run0 :=
  box12112_11_gram249_run0_eq

private def box12112_11_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram249_run0 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram249_left : Option (Grid 12) := box12112_11_gram249_leftRows.map Grid.ofRows
private theorem box12112_11_gram249_left_eq : splitChild? row12112Orientation.signs box12112_11_gram249_run0 0 0 2 3 (68690098786537) false = box12112_11_gram249_left := by decide +kernel

private def box12112_11_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram249_run0 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram249_right : Option (Grid 12) := box12112_11_gram249_rightRows.map Grid.ofRows
private theorem box12112_11_gram249_right_eq : splitChild? row12112Orientation.signs box12112_11_gram249_run0 0 0 2 3 (68690098786537) true = box12112_11_gram249_right := by decide +kernel

private def box12112_11_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram249_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130))).map Grid.toRows)
private def box12112_11_gram250_run0 : Option (Grid 12) := box12112_11_gram250_run0Rows.map Grid.ofRows
private theorem box12112_11_gram250_run0_eq : (box12112_11_gram249_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130)) = box12112_11_gram250_run0 := by decide +kernel

private theorem box12112_11_gram250_run : box12112_11_gram249_left.bind (run row12112Orientation.signs 14 0x86428432428184314321431042104031863243818652653281322130) = box12112_11_gram250_run0 :=
  box12112_11_gram250_run0_eq

def box12112_11_gram250 : Tree 12 := .close 14 0x86428432428184314321431042104031863243818652653281322130
private theorem box12112_11_gram250_checked : box12112_11_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram250_run (by decide +kernel)

private def box12112_11_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram249_right.bind (run row12112Orientation.signs 10 0x9562653292717283718353829182863281322130))).map Grid.toRows)
private def box12112_11_gram251_run0 : Option (Grid 12) := box12112_11_gram251_run0Rows.map Grid.ofRows
private theorem box12112_11_gram251_run0_eq : (box12112_11_gram249_right.bind (run row12112Orientation.signs 10 0x9562653292717283718353829182863281322130)) = box12112_11_gram251_run0 := by decide +kernel

private theorem box12112_11_gram251_run : box12112_11_gram249_right.bind (run row12112Orientation.signs 10 0x9562653292717283718353829182863281322130) = box12112_11_gram251_run0 :=
  box12112_11_gram251_run0_eq

private def box12112_11_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram251_run0 0 0 3 6 (-70175076092772) false).map Grid.toRows)
private def box12112_11_gram251_left : Option (Grid 12) := box12112_11_gram251_leftRows.map Grid.ofRows
private theorem box12112_11_gram251_left_eq : splitChild? row12112Orientation.signs box12112_11_gram251_run0 0 0 3 6 (-70175076092772) false = box12112_11_gram251_left := by decide +kernel

private def box12112_11_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram251_run0 0 0 3 6 (-70175076092772) true).map Grid.toRows)
private def box12112_11_gram251_right : Option (Grid 12) := box12112_11_gram251_rightRows.map Grid.ofRows
private theorem box12112_11_gram251_right_eq : splitChild? row12112Orientation.signs box12112_11_gram251_run0 0 0 3 6 (-70175076092772) true = box12112_11_gram251_right := by decide +kernel

private def box12112_11_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram251_left.bind (run row12112Orientation.signs 5 0x82969285956386326532))).map Grid.toRows)
private def box12112_11_gram252_run0 : Option (Grid 12) := box12112_11_gram252_run0Rows.map Grid.ofRows
private theorem box12112_11_gram252_run0_eq : (box12112_11_gram251_left.bind (run row12112Orientation.signs 5 0x82969285956386326532)) = box12112_11_gram252_run0 := by decide +kernel

private theorem box12112_11_gram252_run : box12112_11_gram251_left.bind (run row12112Orientation.signs 5 0x82969285956386326532) = box12112_11_gram252_run0 :=
  box12112_11_gram252_run0_eq

def box12112_11_gram252 : Tree 12 := .close 5 0x82969285956386326532
private theorem box12112_11_gram252_checked : box12112_11_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram252_run (by decide +kernel)

private def box12112_11_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram251_right.bind (run row12112Orientation.signs 20 0x92869285956386929582936286526598829692869563863265988296928695639263936286526532))).map Grid.toRows)
private def box12112_11_gram253_run0 : Option (Grid 12) := box12112_11_gram253_run0Rows.map Grid.ofRows
private theorem box12112_11_gram253_run0_eq : (box12112_11_gram251_right.bind (run row12112Orientation.signs 20 0x92869285956386929582936286526598829692869563863265988296928695639263936286526532)) = box12112_11_gram253_run0 := by decide +kernel

private theorem box12112_11_gram253_run : box12112_11_gram251_right.bind (run row12112Orientation.signs 20 0x92869285956386929582936286526598829692869563863265988296928695639263936286526532) = box12112_11_gram253_run0 :=
  box12112_11_gram253_run0_eq

def box12112_11_gram253 : Tree 12 := .close 20 0x92869285956386929582936286526598829692869563863265988296928695639263936286526532
private theorem box12112_11_gram253_checked : box12112_11_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram253_run (by decide +kernel)

def box12112_11_gram251 : Tree 12 := .split 10 0x9562653292717283718353829182863281322130 3 6 (-70175076092772) box12112_11_gram252 box12112_11_gram253
private theorem box12112_11_gram251_checked : box12112_11_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram251_run box12112_11_gram251_left_eq box12112_11_gram251_right_eq box12112_11_gram252_checked box12112_11_gram253_checked

def box12112_11_gram249 : Tree 12 := .split 1 0x4285 2 3 (68690098786537) box12112_11_gram250 box12112_11_gram251
private theorem box12112_11_gram249_checked : box12112_11_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram245_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram249_run box12112_11_gram249_left_eq box12112_11_gram249_right_eq box12112_11_gram250_checked box12112_11_gram251_checked

def box12112_11_gram245 : Tree 12 := .split 0 0x0 2 8 (-89453929917239) box12112_11_gram246 box12112_11_gram249
private theorem box12112_11_gram245_checked : box12112_11_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram244_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram245_run box12112_11_gram245_left_eq box12112_11_gram245_right_eq box12112_11_gram246_checked box12112_11_gram249_checked

private def box12112_11_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram244_right.bind (run row12112Orientation.signs 4 0x6130506365326032))).map Grid.toRows)
private def box12112_11_gram254_run0 : Option (Grid 12) := box12112_11_gram254_run0Rows.map Grid.ofRows
private theorem box12112_11_gram254_run0_eq : (box12112_11_gram244_right.bind (run row12112Orientation.signs 4 0x6130506365326032)) = box12112_11_gram254_run0 := by decide +kernel

private theorem box12112_11_gram254_run : box12112_11_gram244_right.bind (run row12112Orientation.signs 4 0x6130506365326032) = box12112_11_gram254_run0 :=
  box12112_11_gram254_run0_eq

private def box12112_11_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram254_run0 0 0 2 8 (-89453929917239) false).map Grid.toRows)
private def box12112_11_gram254_left : Option (Grid 12) := box12112_11_gram254_leftRows.map Grid.ofRows
private theorem box12112_11_gram254_left_eq : splitChild? row12112Orientation.signs box12112_11_gram254_run0 0 0 2 8 (-89453929917239) false = box12112_11_gram254_left := by decide +kernel

private def box12112_11_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram254_run0 0 0 2 8 (-89453929917239) true).map Grid.toRows)
private def box12112_11_gram254_right : Option (Grid 12) := box12112_11_gram254_rightRows.map Grid.ofRows
private theorem box12112_11_gram254_right_eq : splitChild? row12112Orientation.signs box12112_11_gram254_run0 0 0 2 8 (-89453929917239) true = box12112_11_gram254_right := by decide +kernel

private def box12112_11_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram254_left.bind (run row12112Orientation.signs 1 0x5120))).map Grid.toRows)
private def box12112_11_gram255_run0 : Option (Grid 12) := box12112_11_gram255_run0Rows.map Grid.ofRows
private theorem box12112_11_gram255_run0_eq : (box12112_11_gram254_left.bind (run row12112Orientation.signs 1 0x5120)) = box12112_11_gram255_run0 := by decide +kernel

private theorem box12112_11_gram255_run : box12112_11_gram254_left.bind (run row12112Orientation.signs 1 0x5120) = box12112_11_gram255_run0 :=
  box12112_11_gram255_run0_eq

private def box12112_11_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram255_run0 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram255_left : Option (Grid 12) := box12112_11_gram255_leftRows.map Grid.ofRows
private theorem box12112_11_gram255_left_eq : splitChild? row12112Orientation.signs box12112_11_gram255_run0 0 0 2 3 (68690098786537) false = box12112_11_gram255_left := by decide +kernel

private def box12112_11_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram255_run0 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram255_right : Option (Grid 12) := box12112_11_gram255_rightRows.map Grid.ofRows
private theorem box12112_11_gram255_right_eq : splitChild? row12112Orientation.signs box12112_11_gram255_run0 0 0 2 3 (68690098786537) true = box12112_11_gram255_right := by decide +kernel

private def box12112_11_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram255_left.bind (run row12112Orientation.signs 6 0x927172838652653251322130))).map Grid.toRows)
private def box12112_11_gram256_run0 : Option (Grid 12) := box12112_11_gram256_run0Rows.map Grid.ofRows
private theorem box12112_11_gram256_run0_eq : (box12112_11_gram255_left.bind (run row12112Orientation.signs 6 0x927172838652653251322130)) = box12112_11_gram256_run0 := by decide +kernel

private theorem box12112_11_gram256_run : box12112_11_gram255_left.bind (run row12112Orientation.signs 6 0x927172838652653251322130) = box12112_11_gram256_run0 :=
  box12112_11_gram256_run0_eq

private def box12112_11_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram256_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram256_left : Option (Grid 12) := box12112_11_gram256_leftRows.map Grid.ofRows
private theorem box12112_11_gram256_left_eq : splitChild? row12112Orientation.signs box12112_11_gram256_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram256_left := by decide +kernel

private def box12112_11_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram256_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram256_right : Option (Grid 12) := box12112_11_gram256_rightRows.map Grid.ofRows
private theorem box12112_11_gram256_right_eq : splitChild? row12112Orientation.signs box12112_11_gram256_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram256_right := by decide +kernel

private def box12112_11_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram256_left.bind (run row12112Orientation.signs 7 0x9362b165b2639263936265326032))).map Grid.toRows)
private def box12112_11_gram257_run0 : Option (Grid 12) := box12112_11_gram257_run0Rows.map Grid.ofRows
private theorem box12112_11_gram257_run0_eq : (box12112_11_gram256_left.bind (run row12112Orientation.signs 7 0x9362b165b2639263936265326032)) = box12112_11_gram257_run0 := by decide +kernel

private theorem box12112_11_gram257_run : box12112_11_gram256_left.bind (run row12112Orientation.signs 7 0x9362b165b2639263936265326032) = box12112_11_gram257_run0 :=
  box12112_11_gram257_run0_eq

private def box12112_11_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram257_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram257_left : Option (Grid 12) := box12112_11_gram257_leftRows.map Grid.ofRows
private theorem box12112_11_gram257_left_eq : splitChild? row12112Orientation.signs box12112_11_gram257_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram257_left := by decide +kernel

private def box12112_11_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram257_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram257_right : Option (Grid 12) := box12112_11_gram257_rightRows.map Grid.ofRows
private theorem box12112_11_gram257_right_eq : splitChild? row12112Orientation.signs box12112_11_gram257_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram257_right := by decide +kernel

private def box12112_11_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram257_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632))).map Grid.toRows)
private def box12112_11_gram258_run0 : Option (Grid 12) := box12112_11_gram258_run0Rows.map Grid.ofRows
private theorem box12112_11_gram258_run0_eq : (box12112_11_gram257_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632)) = box12112_11_gram258_run0 := by decide +kernel

private theorem box12112_11_gram258_run : box12112_11_gram257_left.bind (run row12112Orientation.signs 10 0x9286927692857683728395639582658253828632) = box12112_11_gram258_run0 :=
  box12112_11_gram258_run0_eq

def box12112_11_gram258 : Tree 12 := .close 10 0x9286927692857683728395639582658253828632
private theorem box12112_11_gram258_checked : box12112_11_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram257_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram258_run (by decide +kernel)

private def box12112_11_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram257_right.bind (run row12112Orientation.signs 32 0x8762763272b1b27186909086b276b1a5a19476b37683b5639063869291829082b372b1729362905271329286b276a985928576837283956395826582538251825082863281328032))).map Grid.toRows)
private def box12112_11_gram259_run0 : Option (Grid 12) := box12112_11_gram259_run0Rows.map Grid.ofRows
private theorem box12112_11_gram259_run0_eq : (box12112_11_gram257_right.bind (run row12112Orientation.signs 32 0x8762763272b1b27186909086b276b1a5a19476b37683b5639063869291829082b372b1729362905271329286b276a985928576837283956395826582538251825082863281328032)) = box12112_11_gram259_run0 := by decide +kernel

private def box12112_11_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram259_run0.bind (run row12112Orientation.signs 4 0x8762763272b1b271))).map Grid.toRows)
private def box12112_11_gram259_run32 : Option (Grid 12) := box12112_11_gram259_run32Rows.map Grid.ofRows
private theorem box12112_11_gram259_run32_eq : (box12112_11_gram259_run0.bind (run row12112Orientation.signs 4 0x8762763272b1b271)) = box12112_11_gram259_run32 := by decide +kernel

private theorem box12112_11_gram259_run : box12112_11_gram257_right.bind (run row12112Orientation.signs 36 0x8762763272b1b27186909086b276b1a5a19476b37683b5639063869291829082b372b1729362905271329286b276a985928576837283956395826582538251825082863281328032) = box12112_11_gram259_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x8762763272b1b27186909086b276b1a5a19476b37683b5639063869291829082b372b1729362905271329286b276a985928576837283956395826582538251825082863281328032 box12112_11_gram259_run0_eq (box12112_11_gram259_run32_eq)

def box12112_11_gram259 : Tree 12 := .close 36 0x8762763272b1b27186909086b276b1a5a19476b37683b5639063869291829082b372b1729362905271329286b276a985928576837283956395826582538251825082863281328032
private theorem box12112_11_gram259_checked : box12112_11_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram257_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram259_run (by decide +kernel)

def box12112_11_gram257 : Tree 12 := .split 7 0x9362b165b2639263936265326032 2 8 (-101108986783526) box12112_11_gram258 box12112_11_gram259
private theorem box12112_11_gram257_checked : box12112_11_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram256_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram257_run box12112_11_gram257_left_eq box12112_11_gram257_right_eq box12112_11_gram258_checked box12112_11_gram259_checked

private def box12112_11_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram256_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b276b16576838632))).map Grid.toRows)
private def box12112_11_gram260_run0 : Option (Grid 12) := box12112_11_gram260_run0Rows.map Grid.ofRows
private theorem box12112_11_gram260_run0_eq : (box12112_11_gram256_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b276b16576838632)) = box12112_11_gram260_run0 := by decide +kernel

private theorem box12112_11_gram260_run : box12112_11_gram256_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b276b16576838632) = box12112_11_gram260_run0 :=
  box12112_11_gram260_run0_eq

private def box12112_11_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram260_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram260_left : Option (Grid 12) := box12112_11_gram260_leftRows.map Grid.ofRows
private theorem box12112_11_gram260_left_eq : splitChild? row12112Orientation.signs box12112_11_gram260_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram260_left := by decide +kernel

private def box12112_11_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram260_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram260_right : Option (Grid 12) := box12112_11_gram260_rightRows.map Grid.ofRows
private theorem box12112_11_gram260_right_eq : splitChild? row12112Orientation.signs box12112_11_gram260_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram260_right := by decide +kernel

private def box12112_11_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram260_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132))).map Grid.toRows)
private def box12112_11_gram261_run0 : Option (Grid 12) := box12112_11_gram261_run0Rows.map Grid.ofRows
private theorem box12112_11_gram261_run0_eq : (box12112_11_gram260_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132)) = box12112_11_gram261_run0 := by decide +kernel

private theorem box12112_11_gram261_run : box12112_11_gram260_left.bind (run row12112Orientation.signs 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132) = box12112_11_gram261_run0 :=
  box12112_11_gram261_run0_eq

def box12112_11_gram261 : Tree 12 := .close 17 0x21b7b1a5a194b563b2639182b372713292867283b263658253825182b37286328132
private theorem box12112_11_gram261_checked : box12112_11_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram261_run (by decide +kernel)

private def box12112_11_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram260_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a18291827132a251b3879286a1947283b873b8636582538291825182b37286328132))).map Grid.toRows)
private def box12112_11_gram262_run0 : Option (Grid 12) := box12112_11_gram262_run0Rows.map Grid.ofRows
private theorem box12112_11_gram262_run0_eq : (box12112_11_gram260_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a18291827132a251b3879286a1947283b873b8636582538291825182b37286328132)) = box12112_11_gram262_run0 := by decide +kernel

private theorem box12112_11_gram262_run : box12112_11_gram260_right.bind (run row12112Orientation.signs 22 0x21b7b1a5a194b563b263a18291827132a251b3879286a1947283b873b8636582538291825182b37286328132) = box12112_11_gram262_run0 :=
  box12112_11_gram262_run0_eq

def box12112_11_gram262 : Tree 12 := .close 22 0x21b7b1a5a194b563b263a18291827132a251b3879286a1947283b873b8636582538291825182b37286328132
private theorem box12112_11_gram262_checked : box12112_11_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram262_run (by decide +kernel)

def box12112_11_gram260 : Tree 12 := .split 9 0xb263b372b263b372b263b276b16576838632 2 8 (-101108986783526) box12112_11_gram261 box12112_11_gram262
private theorem box12112_11_gram260_checked : box12112_11_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram256_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram260_run box12112_11_gram260_left_eq box12112_11_gram260_right_eq box12112_11_gram261_checked box12112_11_gram262_checked

def box12112_11_gram256 : Tree 12 := .split 6 0x927172838652653251322130 3 6 (-46159460903826) box12112_11_gram257 box12112_11_gram260
private theorem box12112_11_gram256_checked : box12112_11_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram256_run box12112_11_gram256_left_eq box12112_11_gram256_right_eq box12112_11_gram257_checked box12112_11_gram260_checked

private def box12112_11_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram255_right.bind (run row12112Orientation.signs 10 0x9582927191828132927181737132728372632130))).map Grid.toRows)
private def box12112_11_gram263_run0 : Option (Grid 12) := box12112_11_gram263_run0Rows.map Grid.ofRows
private theorem box12112_11_gram263_run0_eq : (box12112_11_gram255_right.bind (run row12112Orientation.signs 10 0x9582927191828132927181737132728372632130)) = box12112_11_gram263_run0 := by decide +kernel

private theorem box12112_11_gram263_run : box12112_11_gram255_right.bind (run row12112Orientation.signs 10 0x9582927191828132927181737132728372632130) = box12112_11_gram263_run0 :=
  box12112_11_gram263_run0_eq

private def box12112_11_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram263_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram263_left : Option (Grid 12) := box12112_11_gram263_leftRows.map Grid.ofRows
private theorem box12112_11_gram263_left_eq : splitChild? row12112Orientation.signs box12112_11_gram263_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram263_left := by decide +kernel

private def box12112_11_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram263_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram263_right : Option (Grid 12) := box12112_11_gram263_rightRows.map Grid.ofRows
private theorem box12112_11_gram263_right_eq : splitChild? row12112Orientation.signs box12112_11_gram263_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram263_right := by decide +kernel

private def box12112_11_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram263_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_11_gram264_run0 : Option (Grid 12) := box12112_11_gram264_run0Rows.map Grid.ofRows
private theorem box12112_11_gram264_run0_eq : (box12112_11_gram263_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_11_gram264_run0 := by decide +kernel

private theorem box12112_11_gram264_run : box12112_11_gram263_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_11_gram264_run0 :=
  box12112_11_gram264_run0_eq

def box12112_11_gram264 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_11_gram264_checked : box12112_11_gram264.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram263_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram264_run (by decide +kernel)

private def box12112_11_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram263_right.bind (run row12112Orientation.signs 3 0x867361326032))).map Grid.toRows)
private def box12112_11_gram265_run0 : Option (Grid 12) := box12112_11_gram265_run0Rows.map Grid.ofRows
private theorem box12112_11_gram265_run0_eq : (box12112_11_gram263_right.bind (run row12112Orientation.signs 3 0x867361326032)) = box12112_11_gram265_run0 := by decide +kernel

private theorem box12112_11_gram265_run : box12112_11_gram263_right.bind (run row12112Orientation.signs 3 0x867361326032) = box12112_11_gram265_run0 :=
  box12112_11_gram265_run0_eq

private def box12112_11_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram265_run0 0 0 2 8 (-101108986783526) false).map Grid.toRows)
private def box12112_11_gram265_left : Option (Grid 12) := box12112_11_gram265_leftRows.map Grid.ofRows
private theorem box12112_11_gram265_left_eq : splitChild? row12112Orientation.signs box12112_11_gram265_run0 0 0 2 8 (-101108986783526) false = box12112_11_gram265_left := by decide +kernel

private def box12112_11_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram265_run0 0 0 2 8 (-101108986783526) true).map Grid.toRows)
private def box12112_11_gram265_right : Option (Grid 12) := box12112_11_gram265_rightRows.map Grid.ofRows
private theorem box12112_11_gram265_right_eq : splitChild? row12112Orientation.signs box12112_11_gram265_run0 0 0 2 8 (-101108986783526) true = box12112_11_gram265_right := by decide +kernel

private def box12112_11_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram265_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_11_gram266_run0 : Option (Grid 12) := box12112_11_gram266_run0Rows.map Grid.ofRows
private theorem box12112_11_gram266_run0_eq : (box12112_11_gram265_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_11_gram266_run0 := by decide +kernel

private theorem box12112_11_gram266_run : box12112_11_gram265_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_11_gram266_run0 :=
  box12112_11_gram266_run0_eq

def box12112_11_gram266 : Tree 12 := .close 2 0x82968632
private theorem box12112_11_gram266_checked : box12112_11_gram266.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram265_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram266_run (by decide +kernel)

private def box12112_11_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram265_right.bind (run row12112Orientation.signs 12 0x631061988196869291829271619892867283718386328132))).map Grid.toRows)
private def box12112_11_gram267_run0 : Option (Grid 12) := box12112_11_gram267_run0Rows.map Grid.ofRows
private theorem box12112_11_gram267_run0_eq : (box12112_11_gram265_right.bind (run row12112Orientation.signs 12 0x631061988196869291829271619892867283718386328132)) = box12112_11_gram267_run0 := by decide +kernel

private theorem box12112_11_gram267_run : box12112_11_gram265_right.bind (run row12112Orientation.signs 12 0x631061988196869291829271619892867283718386328132) = box12112_11_gram267_run0 :=
  box12112_11_gram267_run0_eq

def box12112_11_gram267 : Tree 12 := .close 12 0x631061988196869291829271619892867283718386328132
private theorem box12112_11_gram267_checked : box12112_11_gram267.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram265_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram267_run (by decide +kernel)

def box12112_11_gram265 : Tree 12 := .split 3 0x867361326032 2 8 (-101108986783526) box12112_11_gram266 box12112_11_gram267
private theorem box12112_11_gram265_checked : box12112_11_gram265.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram263_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram265_run box12112_11_gram265_left_eq box12112_11_gram265_right_eq box12112_11_gram266_checked box12112_11_gram267_checked

def box12112_11_gram263 : Tree 12 := .split 10 0x9582927191828132927181737132728372632130 3 6 (-46159460903826) box12112_11_gram264 box12112_11_gram265
private theorem box12112_11_gram263_checked : box12112_11_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram263_run box12112_11_gram263_left_eq box12112_11_gram263_right_eq box12112_11_gram264_checked box12112_11_gram265_checked

def box12112_11_gram255 : Tree 12 := .split 1 0x5120 2 3 (68690098786537) box12112_11_gram256 box12112_11_gram263
private theorem box12112_11_gram255_checked : box12112_11_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram254_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram255_run box12112_11_gram255_left_eq box12112_11_gram255_right_eq box12112_11_gram256_checked box12112_11_gram263_checked

private def box12112_11_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram254_right.bind (run row12112Orientation.signs 3 0x512042858652))).map Grid.toRows)
private def box12112_11_gram268_run0 : Option (Grid 12) := box12112_11_gram268_run0Rows.map Grid.ofRows
private theorem box12112_11_gram268_run0_eq : (box12112_11_gram254_right.bind (run row12112Orientation.signs 3 0x512042858652)) = box12112_11_gram268_run0 := by decide +kernel

private theorem box12112_11_gram268_run : box12112_11_gram254_right.bind (run row12112Orientation.signs 3 0x512042858652) = box12112_11_gram268_run0 :=
  box12112_11_gram268_run0_eq

private def box12112_11_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram268_run0 0 0 2 3 (68690098786537) false).map Grid.toRows)
private def box12112_11_gram268_left : Option (Grid 12) := box12112_11_gram268_leftRows.map Grid.ofRows
private theorem box12112_11_gram268_left_eq : splitChild? row12112Orientation.signs box12112_11_gram268_run0 0 0 2 3 (68690098786537) false = box12112_11_gram268_left := by decide +kernel

private def box12112_11_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram268_run0 0 0 2 3 (68690098786537) true).map Grid.toRows)
private def box12112_11_gram268_right : Option (Grid 12) := box12112_11_gram268_rightRows.map Grid.ofRows
private theorem box12112_11_gram268_right_eq : splitChild? row12112Orientation.signs box12112_11_gram268_run0 0 0 2 3 (68690098786537) true = box12112_11_gram268_right := by decide +kernel

private def box12112_11_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram268_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130))).map Grid.toRows)
private def box12112_11_gram269_run0 : Option (Grid 12) := box12112_11_gram269_run0Rows.map Grid.ofRows
private theorem box12112_11_gram269_run0_eq : (box12112_11_gram268_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130)) = box12112_11_gram269_run0 := by decide +kernel

private theorem box12112_11_gram269_run : box12112_11_gram268_left.bind (run row12112Orientation.signs 12 0x864284324281843143214310421040314381863281322130) = box12112_11_gram269_run0 :=
  box12112_11_gram269_run0_eq

def box12112_11_gram269 : Tree 12 := .close 12 0x864284324281843143214310421040314381863281322130
private theorem box12112_11_gram269_checked : box12112_11_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram268_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram269_run (by decide +kernel)

private def box12112_11_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram268_right.bind (run row12112Orientation.signs 4 0x9271421072832130))).map Grid.toRows)
private def box12112_11_gram270_run0 : Option (Grid 12) := box12112_11_gram270_run0Rows.map Grid.ofRows
private theorem box12112_11_gram270_run0_eq : (box12112_11_gram268_right.bind (run row12112Orientation.signs 4 0x9271421072832130)) = box12112_11_gram270_run0 := by decide +kernel

private theorem box12112_11_gram270_run : box12112_11_gram268_right.bind (run row12112Orientation.signs 4 0x9271421072832130) = box12112_11_gram270_run0 :=
  box12112_11_gram270_run0_eq

private def box12112_11_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram270_run0 0 0 3 6 (-46159460903826) false).map Grid.toRows)
private def box12112_11_gram270_left : Option (Grid 12) := box12112_11_gram270_leftRows.map Grid.ofRows
private theorem box12112_11_gram270_left_eq : splitChild? row12112Orientation.signs box12112_11_gram270_run0 0 0 3 6 (-46159460903826) false = box12112_11_gram270_left := by decide +kernel

private def box12112_11_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram270_run0 0 0 3 6 (-46159460903826) true).map Grid.toRows)
private def box12112_11_gram270_right : Option (Grid 12) := box12112_11_gram270_rightRows.map Grid.ofRows
private theorem box12112_11_gram270_right_eq : splitChild? row12112Orientation.signs box12112_11_gram270_run0 0 0 3 6 (-46159460903826) true = box12112_11_gram270_right := by decide +kernel

private def box12112_11_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram270_left.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_11_gram271_run0 : Option (Grid 12) := box12112_11_gram271_run0Rows.map Grid.ofRows
private theorem box12112_11_gram271_run0_eq : (box12112_11_gram270_left.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_11_gram271_run0 := by decide +kernel

private theorem box12112_11_gram271_run : box12112_11_gram270_left.bind (run row12112Orientation.signs 2 0x93626532) = box12112_11_gram271_run0 :=
  box12112_11_gram271_run0_eq

private def box12112_11_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram271_run0 0 0 2 8 (-77798873050952) false).map Grid.toRows)
private def box12112_11_gram271_left : Option (Grid 12) := box12112_11_gram271_leftRows.map Grid.ofRows
private theorem box12112_11_gram271_left_eq : splitChild? row12112Orientation.signs box12112_11_gram271_run0 0 0 2 8 (-77798873050952) false = box12112_11_gram271_left := by decide +kernel

private def box12112_11_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram271_run0 0 0 2 8 (-77798873050952) true).map Grid.toRows)
private def box12112_11_gram271_right : Option (Grid 12) := box12112_11_gram271_rightRows.map Grid.ofRows
private theorem box12112_11_gram271_right_eq : splitChild? row12112Orientation.signs box12112_11_gram271_run0 0 0 2 8 (-77798873050952) true = box12112_11_gram271_right := by decide +kernel

private def box12112_11_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram271_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632))).map Grid.toRows)
private def box12112_11_gram272_run0 : Option (Grid 12) := box12112_11_gram272_run0Rows.map Grid.ofRows
private theorem box12112_11_gram272_run0_eq : (box12112_11_gram271_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632)) = box12112_11_gram272_run0 := by decide +kernel

private theorem box12112_11_gram272_run : box12112_11_gram271_left.bind (run row12112Orientation.signs 17 0x92769285768372839563869293628652659895869286928595639582658253828632) = box12112_11_gram272_run0 :=
  box12112_11_gram272_run0_eq

def box12112_11_gram272 : Tree 12 := .close 17 0x92769285768372839563869293628652659895869286928595639582658253828632
private theorem box12112_11_gram272_checked : box12112_11_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram271_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram272_run (by decide +kernel)

private def box12112_11_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram271_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_11_gram273_run0 : Option (Grid 12) := box12112_11_gram273_run0Rows.map Grid.ofRows
private theorem box12112_11_gram273_run0_eq : (box12112_11_gram271_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_11_gram273_run0 := by decide +kernel

private theorem box12112_11_gram273_run : box12112_11_gram271_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_11_gram273_run0 :=
  box12112_11_gram273_run0_eq

def box12112_11_gram273 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_11_gram273_checked : box12112_11_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram273_run (by decide +kernel)

def box12112_11_gram271 : Tree 12 := .split 2 0x93626532 2 8 (-77798873050952) box12112_11_gram272 box12112_11_gram273
private theorem box12112_11_gram271_checked : box12112_11_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram270_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram271_run box12112_11_gram271_left_eq box12112_11_gram271_right_eq box12112_11_gram272_checked box12112_11_gram273_checked

private def box12112_11_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram270_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_11_gram274_run0 : Option (Grid 12) := box12112_11_gram274_run0Rows.map Grid.ofRows
private theorem box12112_11_gram274_run0_eq : (box12112_11_gram270_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_11_gram274_run0 := by decide +kernel

private theorem box12112_11_gram274_run : box12112_11_gram270_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_11_gram274_run0 :=
  box12112_11_gram274_run0_eq

private def box12112_11_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram274_run0 0 0 2 8 (-77798873050952) false).map Grid.toRows)
private def box12112_11_gram274_left : Option (Grid 12) := box12112_11_gram274_leftRows.map Grid.ofRows
private theorem box12112_11_gram274_left_eq : splitChild? row12112Orientation.signs box12112_11_gram274_run0 0 0 2 8 (-77798873050952) false = box12112_11_gram274_left := by decide +kernel

private def box12112_11_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram274_run0 0 0 2 8 (-77798873050952) true).map Grid.toRows)
private def box12112_11_gram274_right : Option (Grid 12) := box12112_11_gram274_rightRows.map Grid.ofRows
private theorem box12112_11_gram274_right_eq : splitChild? row12112Orientation.signs box12112_11_gram274_run0 0 0 2 8 (-77798873050952) true = box12112_11_gram274_right := by decide +kernel

private def box12112_11_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram274_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958291829362928665825382518286328132))).map Grid.toRows)
private def box12112_11_gram275_run0 : Option (Grid 12) := box12112_11_gram275_run0Rows.map Grid.ofRows
private theorem box12112_11_gram275_run0_eq : (box12112_11_gram274_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958291829362928665825382518286328132)) = box12112_11_gram275_run0 := by decide +kernel

private theorem box12112_11_gram275_run : box12112_11_gram274_left.bind (run row12112Orientation.signs 15 0x619464828491425154969563958291829362928665825382518286328132) = box12112_11_gram275_run0 :=
  box12112_11_gram275_run0_eq

def box12112_11_gram275 : Tree 12 := .close 15 0x619464828491425154969563958291829362928665825382518286328132
private theorem box12112_11_gram275_checked : box12112_11_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram274_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram275_run (by decide +kernel)

private def box12112_11_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram274_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132))).map Grid.toRows)
private def box12112_11_gram276_run0 : Option (Grid 12) := box12112_11_gram276_run0Rows.map Grid.ofRows
private theorem box12112_11_gram276_run0_eq : (box12112_11_gram274_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132)) = box12112_11_gram276_run0 := by decide +kernel

private theorem box12112_11_gram276_run : box12112_11_gram274_right.bind (run row12112Orientation.signs 16 0x6194918464535482918242518421549642859563958265825382518286328132) = box12112_11_gram276_run0 :=
  box12112_11_gram276_run0_eq

def box12112_11_gram276 : Tree 12 := .close 16 0x6194918464535482918242518421549642859563958265825382518286328132
private theorem box12112_11_gram276_checked : box12112_11_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram274_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram276_run (by decide +kernel)

def box12112_11_gram274 : Tree 12 := .split 1 0x6132 2 8 (-77798873050952) box12112_11_gram275 box12112_11_gram276
private theorem box12112_11_gram274_checked : box12112_11_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram270_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram274_run box12112_11_gram274_left_eq box12112_11_gram274_right_eq box12112_11_gram275_checked box12112_11_gram276_checked

def box12112_11_gram270 : Tree 12 := .split 4 0x9271421072832130 3 6 (-46159460903826) box12112_11_gram271 box12112_11_gram274
private theorem box12112_11_gram270_checked : box12112_11_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram270_run box12112_11_gram270_left_eq box12112_11_gram270_right_eq box12112_11_gram271_checked box12112_11_gram274_checked

def box12112_11_gram268 : Tree 12 := .split 3 0x512042858652 2 3 (68690098786537) box12112_11_gram269 box12112_11_gram270
private theorem box12112_11_gram268_checked : box12112_11_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram254_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram268_run box12112_11_gram268_left_eq box12112_11_gram268_right_eq box12112_11_gram269_checked box12112_11_gram270_checked

def box12112_11_gram254 : Tree 12 := .split 4 0x6130506365326032 2 8 (-89453929917239) box12112_11_gram255 box12112_11_gram268
private theorem box12112_11_gram254_checked : box12112_11_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram244_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram254_run box12112_11_gram254_left_eq box12112_11_gram254_right_eq box12112_11_gram255_checked box12112_11_gram268_checked

def box12112_11_gram244 : Tree 12 := .split 0 0x0 3 6 (-58167268498299) box12112_11_gram245 box12112_11_gram254
private theorem box12112_11_gram244_checked : box12112_11_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram230_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram244_run box12112_11_gram244_left_eq box12112_11_gram244_right_eq box12112_11_gram245_checked box12112_11_gram254_checked

def box12112_11_gram230 : Tree 12 := .split 0 0x0 2 3 (52301262097530) box12112_11_gram231 box12112_11_gram244
private theorem box12112_11_gram230_checked : box12112_11_gram230.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram229_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram230_run box12112_11_gram230_left_eq box12112_11_gram230_right_eq box12112_11_gram231_checked box12112_11_gram244_checked

private def box12112_11_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram229_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_11_gram277_run0 : Option (Grid 12) := box12112_11_gram277_run0Rows.map Grid.ofRows
private theorem box12112_11_gram277_run0_eq : (box12112_11_gram229_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_11_gram277_run0 := by decide +kernel

private theorem box12112_11_gram277_run : box12112_11_gram229_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_11_gram277_run0 :=
  box12112_11_gram277_run0_eq

private def box12112_11_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram277_run0 0 0 2 3 (52301262097530) false).map Grid.toRows)
private def box12112_11_gram277_left : Option (Grid 12) := box12112_11_gram277_leftRows.map Grid.ofRows
private theorem box12112_11_gram277_left_eq : splitChild? row12112Orientation.signs box12112_11_gram277_run0 0 0 2 3 (52301262097530) false = box12112_11_gram277_left := by decide +kernel

private def box12112_11_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_11_gram277_run0 0 0 2 3 (52301262097530) true).map Grid.toRows)
private def box12112_11_gram277_right : Option (Grid 12) := box12112_11_gram277_rightRows.map Grid.ofRows
private theorem box12112_11_gram277_right_eq : splitChild? row12112Orientation.signs box12112_11_gram277_run0 0 0 2 3 (52301262097530) true = box12112_11_gram277_right := by decide +kernel

private def box12112_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram277_left.bind (run row12112Orientation.signs 14 0x863263b776836382863263b77683863263b776836382863286526532))).map Grid.toRows)
private def box12112_11_gram278_run0 : Option (Grid 12) := box12112_11_gram278_run0Rows.map Grid.ofRows
private theorem box12112_11_gram278_run0_eq : (box12112_11_gram277_left.bind (run row12112Orientation.signs 14 0x863263b776836382863263b77683863263b776836382863286526532)) = box12112_11_gram278_run0 := by decide +kernel

private theorem box12112_11_gram278_run : box12112_11_gram277_left.bind (run row12112Orientation.signs 14 0x863263b776836382863263b77683863263b776836382863286526532) = box12112_11_gram278_run0 :=
  box12112_11_gram278_run0_eq

def box12112_11_gram278 : Tree 12 := .close 14 0x863263b776836382863263b77683863263b776836382863286526532
private theorem box12112_11_gram278_checked : box12112_11_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram277_left = true :=
  Tree.checkToFrom_close_eq box12112_11_gram278_run (by decide +kernel)

private def box12112_11_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_11_gram277_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130))).map Grid.toRows)
private def box12112_11_gram279_run0 : Option (Grid 12) := box12112_11_gram279_run0Rows.map Grid.ofRows
private theorem box12112_11_gram279_run0_eq : (box12112_11_gram277_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130)) = box12112_11_gram279_run0 := by decide +kernel

private theorem box12112_11_gram279_run : box12112_11_gram277_right.bind (run row12112Orientation.signs 9 0x403143214021428543818421421081322130) = box12112_11_gram279_run0 :=
  box12112_11_gram279_run0_eq

def box12112_11_gram279 : Tree 12 := .close 9 0x403143214021428543818421421081322130
private theorem box12112_11_gram279_checked : box12112_11_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram277_right = true :=
  Tree.checkToFrom_close_eq box12112_11_gram279_run (by decide +kernel)

def box12112_11_gram277 : Tree 12 := .split 1 0x4285 2 3 (52301262097530) box12112_11_gram278 box12112_11_gram279
private theorem box12112_11_gram277_checked : box12112_11_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram229_right = true :=
  Tree.checkToFrom_split_eq box12112_11_gram277_run box12112_11_gram277_left_eq box12112_11_gram277_right_eq box12112_11_gram278_checked box12112_11_gram279_checked

def box12112_11_gram229 : Tree 12 := .split 1 0x7263 2 8 (-66143816184665) box12112_11_gram230 box12112_11_gram277
theorem box12112_11_gram229_checked : box12112_11_gram229.checkToFrom row12112Orientation.signs (fun _ => false) box12112_11_gram228_left = true :=
  Tree.checkToFrom_split_eq box12112_11_gram229_run box12112_11_gram229_left_eq box12112_11_gram229_right_eq box12112_11_gram230_checked box12112_11_gram277_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
