module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26376Box07.Bounds

/-! # Gram checks for row 26376 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26376_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram4_left.bind (run row26376Orientation.signs 32 0x92a7a29792a7a297321092a7a2972160b3a892a7b9a5a395609496b1a95193419041b9a591a5a083a9b1a6b1ba51b04191baa6b8a1b5b1a5a395a9b186b1ba81))).map Grid.toRows)
private def box26376_7_gram5_run0 : Option (Grid 12) := box26376_7_gram5_run0Rows.map Grid.ofRows
private theorem box26376_7_gram5_run0_eq : (box26376_7_gram4_left.bind (run row26376Orientation.signs 32 0x92a7a29792a7a297321092a7a2972160b3a892a7b9a5a395609496b1a95193419041b9a591a5a083a9b1a6b1ba51b04191baa6b8a1b5b1a5a395a9b186b1ba81)) = box26376_7_gram5_run0 := by decide +kernel

private theorem box26376_7_gram5_run : box26376_7_gram4_left.bind (run row26376Orientation.signs 32 0x92a7a29792a7a297321092a7a2972160b3a892a7b9a5a395609496b1a95193419041b9a591a5a083a9b1a6b1ba51b04191baa6b8a1b5b1a5a395a9b186b1ba81) = box26376_7_gram5_run0 :=
  box26376_7_gram5_run0_eq

private def box26376_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram5_run0 0 0 3 11 (-50138943710102) false).map Grid.toRows)
private def box26376_7_gram5_left : Option (Grid 12) := box26376_7_gram5_leftRows.map Grid.ofRows
private theorem box26376_7_gram5_left_eq : splitChild? row26376Orientation.signs box26376_7_gram5_run0 0 0 3 11 (-50138943710102) false = box26376_7_gram5_left := by decide +kernel

private def box26376_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26376Orientation.signs box26376_7_gram5_run0 0 0 3 11 (-50138943710102) true).map Grid.toRows)
private def box26376_7_gram5_right : Option (Grid 12) := box26376_7_gram5_rightRows.map Grid.ofRows
private theorem box26376_7_gram5_right_eq : splitChild? row26376Orientation.signs box26376_7_gram5_run0 0 0 3 11 (-50138943710102) true = box26376_7_gram5_right := by decide +kernel

private def box26376_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram5_left.bind (run row26376Orientation.signs 22 0x423132402140213042b632b6b2933290b9a5a9b332a0b9a5a9b363b1a031a0b9a3b863b4b493a0b1b431b031))).map Grid.toRows)
private def box26376_7_gram6_run0 : Option (Grid 12) := box26376_7_gram6_run0Rows.map Grid.ofRows
private theorem box26376_7_gram6_run0_eq : (box26376_7_gram5_left.bind (run row26376Orientation.signs 22 0x423132402140213042b632b6b2933290b9a5a9b332a0b9a5a9b363b1a031a0b9a3b863b4b493a0b1b431b031)) = box26376_7_gram6_run0 := by decide +kernel

private theorem box26376_7_gram6_run : box26376_7_gram5_left.bind (run row26376Orientation.signs 22 0x423132402140213042b632b6b2933290b9a5a9b332a0b9a5a9b363b1a031a0b9a3b863b4b493a0b1b431b031) = box26376_7_gram6_run0 :=
  box26376_7_gram6_run0_eq

def box26376_7_gram6 : Tree 12 := .close 22 0x423132402140213042b632b6b2933290b9a5a9b332a0b9a5a9b363b1a031a0b9a3b863b4b493a0b1b431b031
private theorem box26376_7_gram6_checked : box26376_7_gram6.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box26376_7_gram6_run (by decide +kernel)

private def box26376_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26376_7_gram5_right.bind (run row26376Orientation.signs 16 0x321032b921b992a7a29792b1b261a2612130b21032b663b4b493b293b431b031))).map Grid.toRows)
private def box26376_7_gram7_run0 : Option (Grid 12) := box26376_7_gram7_run0Rows.map Grid.ofRows
private theorem box26376_7_gram7_run0_eq : (box26376_7_gram5_right.bind (run row26376Orientation.signs 16 0x321032b921b992a7a29792b1b261a2612130b21032b663b4b493b293b431b031)) = box26376_7_gram7_run0 := by decide +kernel

private theorem box26376_7_gram7_run : box26376_7_gram5_right.bind (run row26376Orientation.signs 16 0x321032b921b992a7a29792b1b261a2612130b21032b663b4b493b293b431b031) = box26376_7_gram7_run0 :=
  box26376_7_gram7_run0_eq

def box26376_7_gram7 : Tree 12 := .close 16 0x321032b921b992a7a29792b1b261a2612130b21032b663b4b493b293b431b031
private theorem box26376_7_gram7_checked : box26376_7_gram7.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box26376_7_gram7_run (by decide +kernel)

def box26376_7_gram5 : Tree 12 := .split 32 0x92a7a29792a7a297321092a7a2972160b3a892a7b9a5a395609496b1a95193419041b9a591a5a083a9b1a6b1ba51b04191baa6b8a1b5b1a5a395a9b186b1ba81 3 11 (-50138943710102) box26376_7_gram6 box26376_7_gram7
theorem box26376_7_gram5_checked : box26376_7_gram5.checkToFrom row26376Orientation.signs (fun _ => false) box26376_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box26376_7_gram5_run box26376_7_gram5_left_eq box26376_7_gram5_right_eq box26376_7_gram6_checked box26376_7_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
