module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23072Box15.Bounds

/-! # Gram checks for row 23072 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23072_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram138_right.bind (run row23072Orientation.signs 8 0x65b2b0623210b253b351b25121303210))).map Grid.toRows)
private def box23072_15_gram192_run0 : Option (Grid 12) := box23072_15_gram192_run0Rows.map Grid.ofRows
private theorem box23072_15_gram192_run0_eq : (box23072_15_gram138_right.bind (run row23072Orientation.signs 8 0x65b2b0623210b253b351b25121303210)) = box23072_15_gram192_run0 := by decide +kernel

private theorem box23072_15_gram192_run : box23072_15_gram138_right.bind (run row23072Orientation.signs 8 0x65b2b0623210b253b351b25121303210) = box23072_15_gram192_run0 :=
  box23072_15_gram192_run0_eq

private def box23072_15_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram192_run0 0 0 0 5 (188211218515153) false).map Grid.toRows)
private def box23072_15_gram192_left : Option (Grid 12) := box23072_15_gram192_leftRows.map Grid.ofRows
private theorem box23072_15_gram192_left_eq : splitChild? row23072Orientation.signs box23072_15_gram192_run0 0 0 0 5 (188211218515153) false = box23072_15_gram192_left := by decide +kernel

private def box23072_15_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23072Orientation.signs box23072_15_gram192_run0 0 0 0 5 (188211218515153) true).map Grid.toRows)
private def box23072_15_gram192_right : Option (Grid 12) := box23072_15_gram192_rightRows.map Grid.ofRows
private theorem box23072_15_gram192_right_eq : splitChild? row23072Orientation.signs box23072_15_gram192_run0 0 0 0 5 (188211218515153) true = box23072_15_gram192_right := by decide +kernel

private def box23072_15_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram192_left.bind (run row23072Orientation.signs 8 0x10b3b362635232b663b5b253b3515310))).map Grid.toRows)
private def box23072_15_gram193_run0 : Option (Grid 12) := box23072_15_gram193_run0Rows.map Grid.ofRows
private theorem box23072_15_gram193_run0_eq : (box23072_15_gram192_left.bind (run row23072Orientation.signs 8 0x10b3b362635232b663b5b253b3515310)) = box23072_15_gram193_run0 := by decide +kernel

private theorem box23072_15_gram193_run : box23072_15_gram192_left.bind (run row23072Orientation.signs 8 0x10b3b362635232b663b5b253b3515310) = box23072_15_gram193_run0 :=
  box23072_15_gram193_run0_eq

def box23072_15_gram193 : Tree 12 := .close 8 0x10b3b362635232b663b5b253b3515310
private theorem box23072_15_gram193_checked : box23072_15_gram193.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram192_left = true :=
  Tree.checkToFrom_close_eq box23072_15_gram193_run (by decide +kernel)

private def box23072_15_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23072_15_gram192_right.bind (run row23072Orientation.signs 26 0x21b661b5b25365b2b1626152b261b32121b0b120612021b5b265b25365b2b062b051b26032b663b5b253b1536052b351b0515310))).map Grid.toRows)
private def box23072_15_gram194_run0 : Option (Grid 12) := box23072_15_gram194_run0Rows.map Grid.ofRows
private theorem box23072_15_gram194_run0_eq : (box23072_15_gram192_right.bind (run row23072Orientation.signs 26 0x21b661b5b25365b2b1626152b261b32121b0b120612021b5b265b25365b2b062b051b26032b663b5b253b1536052b351b0515310)) = box23072_15_gram194_run0 := by decide +kernel

private theorem box23072_15_gram194_run : box23072_15_gram192_right.bind (run row23072Orientation.signs 26 0x21b661b5b25365b2b1626152b261b32121b0b120612021b5b265b25365b2b062b051b26032b663b5b253b1536052b351b0515310) = box23072_15_gram194_run0 :=
  box23072_15_gram194_run0_eq

def box23072_15_gram194 : Tree 12 := .close 26 0x21b661b5b25365b2b1626152b261b32121b0b120612021b5b265b25365b2b062b051b26032b663b5b253b1536052b351b0515310
private theorem box23072_15_gram194_checked : box23072_15_gram194.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram192_right = true :=
  Tree.checkToFrom_close_eq box23072_15_gram194_run (by decide +kernel)

def box23072_15_gram192 : Tree 12 := .split 8 0x65b2b0623210b253b351b25121303210 0 5 (188211218515153) box23072_15_gram193 box23072_15_gram194
theorem box23072_15_gram192_checked : box23072_15_gram192.checkToFrom row23072Orientation.signs (fun _ => false) box23072_15_gram138_right = true :=
  Tree.checkToFrom_split_eq box23072_15_gram192_run box23072_15_gram192_left_eq box23072_15_gram192_right_eq box23072_15_gram193_checked box23072_15_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
