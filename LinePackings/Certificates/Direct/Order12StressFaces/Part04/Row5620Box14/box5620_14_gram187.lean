module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box14.Bounds

/-! # Gram checks for row 5620 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram121_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296))).map Grid.toRows)
private def box5620_14_gram187_run0 : Option (Grid 12) := box5620_14_gram187_run0Rows.map Grid.ofRows
private theorem box5620_14_gram187_run0_eq : (box5620_14_gram121_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296)) = box5620_14_gram187_run0 := by decide +kernel

private theorem box5620_14_gram187_run : box5620_14_gram121_right.bind (run row5620Orientation.signs 6 0x213032102130321021303296) = box5620_14_gram187_run0 :=
  box5620_14_gram187_run0_eq

private def box5620_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram187_run0 0 0 7 9 (-73916127129659) false).map Grid.toRows)
private def box5620_14_gram187_left : Option (Grid 12) := box5620_14_gram187_leftRows.map Grid.ofRows
private theorem box5620_14_gram187_left_eq : splitChild? row5620Orientation.signs box5620_14_gram187_run0 0 0 7 9 (-73916127129659) false = box5620_14_gram187_left := by decide +kernel

private def box5620_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram187_run0 0 0 7 9 (-73916127129659) true).map Grid.toRows)
private def box5620_14_gram187_right : Option (Grid 12) := box5620_14_gram187_rightRows.map Grid.ofRows
private theorem box5620_14_gram187_right_eq : splitChild? row5620Orientation.signs box5620_14_gram187_run0 0 0 7 9 (-73916127129659) true = box5620_14_gram187_right := by decide +kernel

private def box5620_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram187_left.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293))).map Grid.toRows)
private def box5620_14_gram188_run0 : Option (Grid 12) := box5620_14_gram188_run0Rows.map Grid.ofRows
private theorem box5620_14_gram188_run0_eq : (box5620_14_gram187_left.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293)) = box5620_14_gram188_run0 := by decide +kernel

private def box5620_14_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram188_run0.bind (run row5620Orientation.signs 8 0x9184816282939321819491848162983291329321918482938162))).map Grid.toRows)
private def box5620_14_gram188_run8 : Option (Grid 12) := box5620_14_gram188_run8Rows.map Grid.ofRows
private theorem box5620_14_gram188_run8_eq : (box5620_14_gram188_run0.bind (run row5620Orientation.signs 8 0x9184816282939321819491848162983291329321918482938162)) = box5620_14_gram188_run8 := by decide +kernel

private def box5620_14_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram188_run8.bind (run row5620Orientation.signs 5 0x91848162829393218194))).map Grid.toRows)
private def box5620_14_gram188_run16 : Option (Grid 12) := box5620_14_gram188_run16Rows.map Grid.ofRows
private theorem box5620_14_gram188_run16_eq : (box5620_14_gram188_run8.bind (run row5620Orientation.signs 5 0x91848162829393218194)) = box5620_14_gram188_run16 := by decide +kernel

private theorem box5620_14_gram188_run : box5620_14_gram187_left.bind (run row5620Orientation.signs 21 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293) = box5620_14_gram188_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293 box5620_14_gram188_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816282939321819491848162983291329321918482938162 box5620_14_gram188_run8_eq (box5620_14_gram188_run16_eq))

private def box5620_14_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram188_run16 0 0 1 9 (61594422813605) false).map Grid.toRows)
private def box5620_14_gram188_left : Option (Grid 12) := box5620_14_gram188_leftRows.map Grid.ofRows
private theorem box5620_14_gram188_left_eq : splitChild? row5620Orientation.signs box5620_14_gram188_run16 0 0 1 9 (61594422813605) false = box5620_14_gram188_left := by decide +kernel

private def box5620_14_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram188_run16 0 0 1 9 (61594422813605) true).map Grid.toRows)
private def box5620_14_gram188_right : Option (Grid 12) := box5620_14_gram188_rightRows.map Grid.ofRows
private theorem box5620_14_gram188_right_eq : splitChild? row5620Orientation.signs box5620_14_gram188_run16 0 0 1 9 (61594422813605) true = box5620_14_gram188_right := by decide +kernel

private def box5620_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram188_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321))).map Grid.toRows)
private def box5620_14_gram189_run0 : Option (Grid 12) := box5620_14_gram189_run0Rows.map Grid.ofRows
private theorem box5620_14_gram189_run0_eq : (box5620_14_gram188_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321)) = box5620_14_gram189_run0 := by decide +kernel

private def box5620_14_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram189_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231))).map Grid.toRows)
private def box5620_14_gram189_run8 : Option (Grid 12) := box5620_14_gram189_run8Rows.map Grid.ofRows
private theorem box5620_14_gram189_run8_eq : (box5620_14_gram189_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231)) = box5620_14_gram189_run8 := by decide +kernel

private theorem box5620_14_gram189_run : box5620_14_gram188_left.bind (run row5620Orientation.signs 15 0x218681946193983291326132923193212130321032968293219392319321) = box5620_14_gram189_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x218681946193983291326132923193212130321032968293219392319321 box5620_14_gram189_run0_eq (box5620_14_gram189_run8_eq)

def box5620_14_gram189 : Tree 12 := .close 15 0x218681946193983291326132923193212130321032968293219392319321
private theorem box5620_14_gram189_checked : box5620_14_gram189.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram188_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram189_run (by decide +kernel)

private def box5620_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram188_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321))).map Grid.toRows)
private def box5620_14_gram190_run0 : Option (Grid 12) := box5620_14_gram190_run0Rows.map Grid.ofRows
private theorem box5620_14_gram190_run0_eq : (box5620_14_gram188_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321)) = box5620_14_gram190_run0 := by decide +kernel

private theorem box5620_14_gram190_run : box5620_14_gram188_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321) = box5620_14_gram190_run0 :=
  box5620_14_gram190_run0_eq

def box5620_14_gram190 : Tree 12 := .close 8 0x32103296928621868194983298419321
private theorem box5620_14_gram190_checked : box5620_14_gram190.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram188_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram190_run (by decide +kernel)

def box5620_14_gram188 : Tree 12 := .split 21 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293 1 9 (61594422813605) box5620_14_gram189 box5620_14_gram190
private theorem box5620_14_gram188_checked : box5620_14_gram188.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram187_left = true :=
  Tree.checkToFrom_split_eq box5620_14_gram188_run box5620_14_gram188_left_eq box5620_14_gram188_right_eq box5620_14_gram189_checked box5620_14_gram190_checked

private def box5620_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram187_right.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293))).map Grid.toRows)
private def box5620_14_gram191_run0 : Option (Grid 12) := box5620_14_gram191_run0Rows.map Grid.ofRows
private theorem box5620_14_gram191_run0_eq : (box5620_14_gram187_right.bind (run row5620Orientation.signs 8 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293)) = box5620_14_gram191_run0 := by decide +kernel

private def box5620_14_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram191_run0.bind (run row5620Orientation.signs 8 0x9184816282939321819491848162983291329321918482938162))).map Grid.toRows)
private def box5620_14_gram191_run8 : Option (Grid 12) := box5620_14_gram191_run8Rows.map Grid.ofRows
private theorem box5620_14_gram191_run8_eq : (box5620_14_gram191_run0.bind (run row5620Orientation.signs 8 0x9184816282939321819491848162983291329321918482938162)) = box5620_14_gram191_run8 := by decide +kernel

private def box5620_14_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram191_run8.bind (run row5620Orientation.signs 5 0x91848162829393218194))).map Grid.toRows)
private def box5620_14_gram191_run16 : Option (Grid 12) := box5620_14_gram191_run16Rows.map Grid.ofRows
private theorem box5620_14_gram191_run16_eq : (box5620_14_gram191_run8.bind (run row5620Orientation.signs 5 0x91848162829393218194)) = box5620_14_gram191_run16 := by decide +kernel

private theorem box5620_14_gram191_run : box5620_14_gram187_right.bind (run row5620Orientation.signs 21 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293) = box5620_14_gram191_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293 box5620_14_gram191_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9184816282939321819491848162983291329321918482938162 box5620_14_gram191_run8_eq (box5620_14_gram191_run16_eq))

private def box5620_14_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram191_run16 0 0 1 9 (61594422813605) false).map Grid.toRows)
private def box5620_14_gram191_left : Option (Grid 12) := box5620_14_gram191_leftRows.map Grid.ofRows
private theorem box5620_14_gram191_left_eq : splitChild? row5620Orientation.signs box5620_14_gram191_run16 0 0 1 9 (61594422813605) false = box5620_14_gram191_left := by decide +kernel

private def box5620_14_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_14_gram191_run16 0 0 1 9 (61594422813605) true).map Grid.toRows)
private def box5620_14_gram191_right : Option (Grid 12) := box5620_14_gram191_rightRows.map Grid.ofRows
private theorem box5620_14_gram191_right_eq : splitChild? row5620Orientation.signs box5620_14_gram191_run16 0 0 1 9 (61594422813605) true = box5620_14_gram191_right := by decide +kernel

private def box5620_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram191_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321))).map Grid.toRows)
private def box5620_14_gram192_run0 : Option (Grid 12) := box5620_14_gram192_run0Rows.map Grid.ofRows
private theorem box5620_14_gram192_run0_eq : (box5620_14_gram191_left.bind (run row5620Orientation.signs 8 0x218681946193983291326132923193212130321032968293219392319321)) = box5620_14_gram192_run0 := by decide +kernel

private def box5620_14_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram192_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231))).map Grid.toRows)
private def box5620_14_gram192_run8 : Option (Grid 12) := box5620_14_gram192_run8Rows.map Grid.ofRows
private theorem box5620_14_gram192_run8_eq : (box5620_14_gram192_run0.bind (run row5620Orientation.signs 7 0x2186819461939832913261329231)) = box5620_14_gram192_run8 := by decide +kernel

private theorem box5620_14_gram192_run : box5620_14_gram191_left.bind (run row5620Orientation.signs 15 0x218681946193983291326132923193212130321032968293219392319321) = box5620_14_gram192_run8 :=
  run_from_eq row5620Orientation.signs 8 7 0x218681946193983291326132923193212130321032968293219392319321 box5620_14_gram192_run0_eq (box5620_14_gram192_run8_eq)

def box5620_14_gram192 : Tree 12 := .close 15 0x218681946193983291326132923193212130321032968293219392319321
private theorem box5620_14_gram192_checked : box5620_14_gram192.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram191_left = true :=
  Tree.checkToFrom_close_eq box5620_14_gram192_run (by decide +kernel)

private def box5620_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_14_gram191_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321))).map Grid.toRows)
private def box5620_14_gram193_run0 : Option (Grid 12) := box5620_14_gram193_run0Rows.map Grid.ofRows
private theorem box5620_14_gram193_run0_eq : (box5620_14_gram191_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321)) = box5620_14_gram193_run0 := by decide +kernel

private theorem box5620_14_gram193_run : box5620_14_gram191_right.bind (run row5620Orientation.signs 8 0x32103296928621868194983298419321) = box5620_14_gram193_run0 :=
  box5620_14_gram193_run0_eq

def box5620_14_gram193 : Tree 12 := .close 8 0x32103296928621868194983298419321
private theorem box5620_14_gram193_checked : box5620_14_gram193.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram191_right = true :=
  Tree.checkToFrom_close_eq box5620_14_gram193_run (by decide +kernel)

def box5620_14_gram191 : Tree 12 := .split 21 0x918481628293932181949184816298329132932191848293816298329321918482938162983293218293 1 9 (61594422813605) box5620_14_gram192 box5620_14_gram193
private theorem box5620_14_gram191_checked : box5620_14_gram191.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram187_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram191_run box5620_14_gram191_left_eq box5620_14_gram191_right_eq box5620_14_gram192_checked box5620_14_gram193_checked

def box5620_14_gram187 : Tree 12 := .split 6 0x213032102130321021303296 7 9 (-73916127129659) box5620_14_gram188 box5620_14_gram191
theorem box5620_14_gram187_checked : box5620_14_gram187.checkToFrom row5620Orientation.signs (fun _ => false) box5620_14_gram121_right = true :=
  Tree.checkToFrom_split_eq box5620_14_gram187_run box5620_14_gram187_left_eq box5620_14_gram187_right_eq box5620_14_gram188_checked box5620_14_gram191_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
