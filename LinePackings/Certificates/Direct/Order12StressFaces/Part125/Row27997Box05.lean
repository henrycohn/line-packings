module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box27997_5_start : Option (Grid 12) := box27997_5_startRows.map Grid.ofRows
private theorem box27997_5_start_eq : (some (angleStart row27997Pattern row27997Cuts (205635062673177, 206004498580110))) = box27997_5_start := by decide +kernel

private def box27997_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_start.bind (run row27997Orientation.signs 8 0x97647032327076406340978363916091))).map Grid.toRows)
private def box27997_5_gram0_run0 : Option (Grid 12) := box27997_5_gram0_run0Rows.map Grid.ofRows
private theorem box27997_5_gram0_run0_eq : (box27997_5_start.bind (run row27997Orientation.signs 8 0x97647032327076406340978363916091)) = box27997_5_gram0_run0 := by decide +kernel

private theorem box27997_5_gram0_run : box27997_5_start.bind (run row27997Orientation.signs 8 0x97647032327076406340978363916091) = box27997_5_gram0_run0 :=
  box27997_5_gram0_run0_eq

private def box27997_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram0_run0 0 0 3 11 (-112494026408898) false).map Grid.toRows)
private def box27997_5_gram0_left : Option (Grid 12) := box27997_5_gram0_leftRows.map Grid.ofRows
private theorem box27997_5_gram0_left_eq : splitChild? row27997Orientation.signs box27997_5_gram0_run0 0 0 3 11 (-112494026408898) false = box27997_5_gram0_left := by decide +kernel

private def box27997_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram0_run0 0 0 3 11 (-112494026408898) true).map Grid.toRows)
private def box27997_5_gram0_right : Option (Grid 12) := box27997_5_gram0_rightRows.map Grid.ofRows
private theorem box27997_5_gram0_right_eq : splitChild? row27997Orientation.signs box27997_5_gram0_run0 0 0 3 11 (-112494026408898) true = box27997_5_gram0_right := by decide +kernel

private def box27997_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53))).map Grid.toRows)
private def box27997_5_gram1_run0 : Option (Grid 12) := box27997_5_gram1_run0Rows.map Grid.ofRows
private theorem box27997_5_gram1_run0_eq : (box27997_5_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53)) = box27997_5_gram1_run0 := by decide +kernel

private theorem box27997_5_gram1_run : box27997_5_gram0_left.bind (run row27997Orientation.signs 4 0x87a3a3b8b493ba53) = box27997_5_gram1_run0 :=
  box27997_5_gram1_run0_eq

private def box27997_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram1_run0 0 0 1 11 (79524751947294) false).map Grid.toRows)
private def box27997_5_gram1_left : Option (Grid 12) := box27997_5_gram1_leftRows.map Grid.ofRows
private theorem box27997_5_gram1_left_eq : splitChild? row27997Orientation.signs box27997_5_gram1_run0 0 0 1 11 (79524751947294) false = box27997_5_gram1_left := by decide +kernel

private def box27997_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram1_run0 0 0 1 11 (79524751947294) true).map Grid.toRows)
private def box27997_5_gram1_right : Option (Grid 12) := box27997_5_gram1_rightRows.map Grid.ofRows
private theorem box27997_5_gram1_right_eq : splitChild? row27997Orientation.signs box27997_5_gram1_run0 0 0 1 11 (79524751947294) true = box27997_5_gram1_right := by decide +kernel

private def box27997_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram1_left.bind (run row27997Orientation.signs 17 0x7062609176b0b79070b9b7a8b098b784b0848793849397839183908398b1b691b091))).map Grid.toRows)
private def box27997_5_gram2_run0 : Option (Grid 12) := box27997_5_gram2_run0Rows.map Grid.ofRows
private theorem box27997_5_gram2_run0_eq : (box27997_5_gram1_left.bind (run row27997Orientation.signs 17 0x7062609176b0b79070b9b7a8b098b784b0848793849397839183908398b1b691b091)) = box27997_5_gram2_run0 := by decide +kernel

private theorem box27997_5_gram2_run : box27997_5_gram1_left.bind (run row27997Orientation.signs 17 0x7062609176b0b79070b9b7a8b098b784b0848793849397839183908398b1b691b091) = box27997_5_gram2_run0 :=
  box27997_5_gram2_run0_eq

def box27997_5_gram2 : Tree 12 := .close 17 0x7062609176b0b79070b9b7a8b098b784b0848793849397839183908398b1b691b091
private theorem box27997_5_gram2_checked : box27997_5_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_5_gram2_run (by decide +kernel)

private def box27997_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram1_right.bind (run row27997Orientation.signs 8 0xb19587a375a3b49395b1a3b8b195b381))).map Grid.toRows)
private def box27997_5_gram3_run0 : Option (Grid 12) := box27997_5_gram3_run0Rows.map Grid.ofRows
private theorem box27997_5_gram3_run0_eq : (box27997_5_gram1_right.bind (run row27997Orientation.signs 8 0xb19587a375a3b49395b1a3b8b195b381)) = box27997_5_gram3_run0 := by decide +kernel

private theorem box27997_5_gram3_run : box27997_5_gram1_right.bind (run row27997Orientation.signs 8 0xb19587a375a3b49395b1a3b8b195b381) = box27997_5_gram3_run0 :=
  box27997_5_gram3_run0_eq

private def box27997_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram3_run0 0 0 3 11 (-146261549729717) false).map Grid.toRows)
private def box27997_5_gram3_left : Option (Grid 12) := box27997_5_gram3_leftRows.map Grid.ofRows
private theorem box27997_5_gram3_left_eq : splitChild? row27997Orientation.signs box27997_5_gram3_run0 0 0 3 11 (-146261549729717) false = box27997_5_gram3_left := by decide +kernel

private def box27997_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram3_run0 0 0 3 11 (-146261549729717) true).map Grid.toRows)
private def box27997_5_gram3_right : Option (Grid 12) := box27997_5_gram3_rightRows.map Grid.ofRows
private theorem box27997_5_gram3_right_eq : splitChild? row27997Orientation.signs box27997_5_gram3_run0 0 0 3 11 (-146261549729717) true = box27997_5_gram3_right := by decide +kernel

private def box27997_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram3_left.bind (run row27997Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27997_5_gram4_run0 : Option (Grid 12) := box27997_5_gram4_run0Rows.map Grid.ofRows
private theorem box27997_5_gram4_run0_eq : (box27997_5_gram3_left.bind (run row27997Orientation.signs 1 0xb031)) = box27997_5_gram4_run0 := by decide +kernel

private theorem box27997_5_gram4_run : box27997_5_gram3_left.bind (run row27997Orientation.signs 1 0xb031) = box27997_5_gram4_run0 :=
  box27997_5_gram4_run0_eq

def box27997_5_gram4 : Tree 12 := .close 1 0xb031
private theorem box27997_5_gram4_checked : box27997_5_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box27997_5_gram4_run (by decide +kernel)

private def box27997_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram3_right.bind (run row27997Orientation.signs 28 0x70b5b074b793706276916091509197b095b07140b7a8b78461849764879384938193978391839083b04350b18691948198b3b493b083b043))).map Grid.toRows)
private def box27997_5_gram5_run0 : Option (Grid 12) := box27997_5_gram5_run0Rows.map Grid.ofRows
private theorem box27997_5_gram5_run0_eq : (box27997_5_gram3_right.bind (run row27997Orientation.signs 28 0x70b5b074b793706276916091509197b095b07140b7a8b78461849764879384938193978391839083b04350b18691948198b3b493b083b043)) = box27997_5_gram5_run0 := by decide +kernel

private theorem box27997_5_gram5_run : box27997_5_gram3_right.bind (run row27997Orientation.signs 28 0x70b5b074b793706276916091509197b095b07140b7a8b78461849764879384938193978391839083b04350b18691948198b3b493b083b043) = box27997_5_gram5_run0 :=
  box27997_5_gram5_run0_eq

def box27997_5_gram5 : Tree 12 := .close 28 0x70b5b074b793706276916091509197b095b07140b7a8b78461849764879384938193978391839083b04350b18691948198b3b493b083b043
private theorem box27997_5_gram5_checked : box27997_5_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box27997_5_gram5_run (by decide +kernel)

def box27997_5_gram3 : Tree 12 := .split 8 0xb19587a375a3b49395b1a3b8b195b381 3 11 (-146261549729717) box27997_5_gram4 box27997_5_gram5
private theorem box27997_5_gram3_checked : box27997_5_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box27997_5_gram3_run box27997_5_gram3_left_eq box27997_5_gram3_right_eq box27997_5_gram4_checked box27997_5_gram5_checked

def box27997_5_gram1 : Tree 12 := .split 4 0x87a3a3b8b493ba53 1 11 (79524751947294) box27997_5_gram2 box27997_5_gram3
private theorem box27997_5_gram1_checked : box27997_5_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_5_gram1_run box27997_5_gram1_left_eq box27997_5_gram1_right_eq box27997_5_gram2_checked box27997_5_gram3_checked

private theorem box27997_5_gram6_run : box27997_5_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_5_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_5_gram0_right

private def box27997_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram0_right 0 0 1 11 (81113506043146) false).map Grid.toRows)
private def box27997_5_gram6_left : Option (Grid 12) := box27997_5_gram6_leftRows.map Grid.ofRows
private theorem box27997_5_gram6_left_eq : splitChild? row27997Orientation.signs box27997_5_gram0_right 0 0 1 11 (81113506043146) false = box27997_5_gram6_left := by decide +kernel

private def box27997_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram0_right 0 0 1 11 (81113506043146) true).map Grid.toRows)
private def box27997_5_gram6_right : Option (Grid 12) := box27997_5_gram6_rightRows.map Grid.ofRows
private theorem box27997_5_gram6_right_eq : splitChild? row27997Orientation.signs box27997_5_gram0_right 0 0 1 11 (81113506043146) true = box27997_5_gram6_right := by decide +kernel

private def box27997_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_5_gram7_run0 : Option (Grid 12) := box27997_5_gram7_run0Rows.map Grid.ofRows
private theorem box27997_5_gram7_run0_eq : (box27997_5_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_5_gram7_run0 := by decide +kernel

private theorem box27997_5_gram7_run : box27997_5_gram6_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_5_gram7_run0 :=
  box27997_5_gram7_run0_eq

def box27997_5_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_5_gram7_checked : box27997_5_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box27997_5_gram7_run (by decide +kernel)

private def box27997_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81))).map Grid.toRows)
private def box27997_5_gram8_run0 : Option (Grid 12) := box27997_5_gram8_run0Rows.map Grid.ofRows
private theorem box27997_5_gram8_run0_eq : (box27997_5_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81)) = box27997_5_gram8_run0 := by decide +kernel

private theorem box27997_5_gram8_run : box27997_5_gram6_right.bind (run row27997Orientation.signs 2 0xb195ba81) = box27997_5_gram8_run0 :=
  box27997_5_gram8_run0_eq

private def box27997_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram8_run0 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box27997_5_gram8_left : Option (Grid 12) := box27997_5_gram8_leftRows.map Grid.ofRows
private theorem box27997_5_gram8_left_eq : splitChild? row27997Orientation.signs box27997_5_gram8_run0 0 0 3 11 (-65738790323292) false = box27997_5_gram8_left := by decide +kernel

private def box27997_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram8_run0 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box27997_5_gram8_right : Option (Grid 12) := box27997_5_gram8_rightRows.map Grid.ofRows
private theorem box27997_5_gram8_right_eq : splitChild? row27997Orientation.signs box27997_5_gram8_run0 0 0 3 11 (-65738790323292) true = box27997_5_gram8_right := by decide +kernel

private def box27997_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram8_left.bind (run row27997Orientation.signs 1 0xb493))).map Grid.toRows)
private def box27997_5_gram9_run0 : Option (Grid 12) := box27997_5_gram9_run0Rows.map Grid.ofRows
private theorem box27997_5_gram9_run0_eq : (box27997_5_gram8_left.bind (run row27997Orientation.signs 1 0xb493)) = box27997_5_gram9_run0 := by decide +kernel

private theorem box27997_5_gram9_run : box27997_5_gram8_left.bind (run row27997Orientation.signs 1 0xb493) = box27997_5_gram9_run0 :=
  box27997_5_gram9_run0_eq

private def box27997_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram9_run0 0 0 1 11 (109368995362072) false).map Grid.toRows)
private def box27997_5_gram9_left : Option (Grid 12) := box27997_5_gram9_leftRows.map Grid.ofRows
private theorem box27997_5_gram9_left_eq : splitChild? row27997Orientation.signs box27997_5_gram9_run0 0 0 1 11 (109368995362072) false = box27997_5_gram9_left := by decide +kernel

private def box27997_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram9_run0 0 0 1 11 (109368995362072) true).map Grid.toRows)
private def box27997_5_gram9_right : Option (Grid 12) := box27997_5_gram9_rightRows.map Grid.ofRows
private theorem box27997_5_gram9_right_eq : splitChild? row27997Orientation.signs box27997_5_gram9_run0 0 0 1 11 (109368995362072) true = box27997_5_gram9_right := by decide +kernel

private def box27997_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram9_left.bind (run row27997Orientation.signs 20 0x87a575909764765385417590541063b465b16591b0915091b481b45184935493908398b195b1b691))).map Grid.toRows)
private def box27997_5_gram10_run0 : Option (Grid 12) := box27997_5_gram10_run0Rows.map Grid.ofRows
private theorem box27997_5_gram10_run0_eq : (box27997_5_gram9_left.bind (run row27997Orientation.signs 20 0x87a575909764765385417590541063b465b16591b0915091b481b45184935493908398b195b1b691)) = box27997_5_gram10_run0 := by decide +kernel

private theorem box27997_5_gram10_run : box27997_5_gram9_left.bind (run row27997Orientation.signs 20 0x87a575909764765385417590541063b465b16591b0915091b481b45184935493908398b195b1b691) = box27997_5_gram10_run0 :=
  box27997_5_gram10_run0_eq

private def box27997_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram10_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box27997_5_gram10_left : Option (Grid 12) := box27997_5_gram10_leftRows.map Grid.ofRows
private theorem box27997_5_gram10_left_eq : splitChild? row27997Orientation.signs box27997_5_gram10_run0 0 0 3 11 (-89116408366095) false = box27997_5_gram10_left := by decide +kernel

private def box27997_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_5_gram10_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box27997_5_gram10_right : Option (Grid 12) := box27997_5_gram10_rightRows.map Grid.ofRows
private theorem box27997_5_gram10_right_eq : splitChild? row27997Orientation.signs box27997_5_gram10_run0 0 0 3 11 (-89116408366095) true = box27997_5_gram10_right := by decide +kernel

private def box27997_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram10_left.bind (run row27997Orientation.signs 24 0xb764b753b470b760b750b7a875a885a787a5b78487937593978370625091854195b054b060b4976498b394b3b493b083))).map Grid.toRows)
private def box27997_5_gram11_run0 : Option (Grid 12) := box27997_5_gram11_run0Rows.map Grid.ofRows
private theorem box27997_5_gram11_run0_eq : (box27997_5_gram10_left.bind (run row27997Orientation.signs 24 0xb764b753b470b760b750b7a875a885a787a5b78487937593978370625091854195b054b060b4976498b394b3b493b083)) = box27997_5_gram11_run0 := by decide +kernel

private theorem box27997_5_gram11_run : box27997_5_gram10_left.bind (run row27997Orientation.signs 24 0xb764b753b470b760b750b7a875a885a787a5b78487937593978370625091854195b054b060b4976498b394b3b493b083) = box27997_5_gram11_run0 :=
  box27997_5_gram11_run0_eq

def box27997_5_gram11 : Tree 12 := .close 24 0xb764b753b470b760b750b7a875a885a787a5b78487937593978370625091854195b054b060b4976498b394b3b493b083
private theorem box27997_5_gram11_checked : box27997_5_gram11.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box27997_5_gram11_run (by decide +kernel)

private def box27997_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram10_right.bind (run row27997Orientation.signs 6 0x43b1b431b430b410b053b043))).map Grid.toRows)
private def box27997_5_gram12_run0 : Option (Grid 12) := box27997_5_gram12_run0Rows.map Grid.ofRows
private theorem box27997_5_gram12_run0_eq : (box27997_5_gram10_right.bind (run row27997Orientation.signs 6 0x43b1b431b430b410b053b043)) = box27997_5_gram12_run0 := by decide +kernel

private theorem box27997_5_gram12_run : box27997_5_gram10_right.bind (run row27997Orientation.signs 6 0x43b1b431b430b410b053b043) = box27997_5_gram12_run0 :=
  box27997_5_gram12_run0_eq

def box27997_5_gram12 : Tree 12 := .close 6 0x43b1b431b430b410b053b043
private theorem box27997_5_gram12_checked : box27997_5_gram12.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box27997_5_gram12_run (by decide +kernel)

def box27997_5_gram10 : Tree 12 := .split 20 0x87a575909764765385417590541063b465b16591b0915091b481b45184935493908398b195b1b691 3 11 (-89116408366095) box27997_5_gram11 box27997_5_gram12
private theorem box27997_5_gram10_checked : box27997_5_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box27997_5_gram10_run box27997_5_gram10_left_eq box27997_5_gram10_right_eq box27997_5_gram11_checked box27997_5_gram12_checked

private def box27997_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram9_right.bind (run row27997Orientation.signs 32 0x61a56184a6746574a174765354b186a1a69186916391a481754154b0b4507640634071a9a6b5a6749764b493849365b150b154a1b6916591b0916091a981a48198319431a9b8a1b591b5b19595b1ba81b051))).map Grid.toRows)
private def box27997_5_gram13_run0 : Option (Grid 12) := box27997_5_gram13_run0Rows.map Grid.ofRows
private theorem box27997_5_gram13_run0_eq : (box27997_5_gram9_right.bind (run row27997Orientation.signs 32 0x61a56184a6746574a174765354b186a1a69186916391a481754154b0b4507640634071a9a6b5a6749764b493849365b150b154a1b6916591b0916091a981a48198319431a9b8a1b591b5b19595b1ba81b051)) = box27997_5_gram13_run0 := by decide +kernel

private def box27997_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram13_run0.bind (run row27997Orientation.signs 9 0x61a56184a6746574a174765354b186a1a691))).map Grid.toRows)
private def box27997_5_gram13_run32 : Option (Grid 12) := box27997_5_gram13_run32Rows.map Grid.ofRows
private theorem box27997_5_gram13_run32_eq : (box27997_5_gram13_run0.bind (run row27997Orientation.signs 9 0x61a56184a6746574a174765354b186a1a691)) = box27997_5_gram13_run32 := by decide +kernel

private theorem box27997_5_gram13_run : box27997_5_gram9_right.bind (run row27997Orientation.signs 41 0x61a56184a6746574a174765354b186a1a69186916391a481754154b0b4507640634071a9a6b5a6749764b493849365b150b154a1b6916591b0916091a981a48198319431a9b8a1b591b5b19595b1ba81b051) = box27997_5_gram13_run32 :=
  run_from_eq row27997Orientation.signs 32 9 0x61a56184a6746574a174765354b186a1a69186916391a481754154b0b4507640634071a9a6b5a6749764b493849365b150b154a1b6916591b0916091a981a48198319431a9b8a1b591b5b19595b1ba81b051 box27997_5_gram13_run0_eq (box27997_5_gram13_run32_eq)

def box27997_5_gram13 : Tree 12 := .close 41 0x61a56184a6746574a174765354b186a1a69186916391a481754154b0b4507640634071a9a6b5a6749764b493849365b150b154a1b6916591b0916091a981a48198319431a9b8a1b591b5b19595b1ba81b051
private theorem box27997_5_gram13_checked : box27997_5_gram13.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box27997_5_gram13_run (by decide +kernel)

def box27997_5_gram9 : Tree 12 := .split 1 0xb493 1 11 (109368995362072) box27997_5_gram10 box27997_5_gram13
private theorem box27997_5_gram9_checked : box27997_5_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box27997_5_gram9_run box27997_5_gram9_left_eq box27997_5_gram9_right_eq box27997_5_gram10_checked box27997_5_gram13_checked

private def box27997_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram8_right.bind (run row27997Orientation.signs 32 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8a186a1b56184b053a67250b1a6918691a2916091ba81926121907640a9b8b398b198a1b598b3b08392612160a698b3986184608498b38691a9b8b39898b3b093))).map Grid.toRows)
private def box27997_5_gram14_run0 : Option (Grid 12) := box27997_5_gram14_run0Rows.map Grid.ofRows
private theorem box27997_5_gram14_run0_eq : (box27997_5_gram8_right.bind (run row27997Orientation.signs 32 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8a186a1b56184b053a67250b1a6918691a2916091ba81926121907640a9b8b398b198a1b598b3b08392612160a698b3986184608498b38691a9b8b39898b3b093)) = box27997_5_gram14_run0 := by decide +kernel

private def box27997_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_5_gram14_run0.bind (run row27997Orientation.signs 14 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8))).map Grid.toRows)
private def box27997_5_gram14_run32 : Option (Grid 12) := box27997_5_gram14_run32Rows.map Grid.ofRows
private theorem box27997_5_gram14_run32_eq : (box27997_5_gram14_run0.bind (run row27997Orientation.signs 14 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8)) = box27997_5_gram14_run32 := by decide +kernel

private theorem box27997_5_gram14_run : box27997_5_gram8_right.bind (run row27997Orientation.signs 46 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8a186a1b56184b053a67250b1a6918691a2916091ba81926121907640a9b8b398b198a1b598b3b08392612160a698b3986184608498b38691a9b8b39898b3b093) = box27997_5_gram14_run32 :=
  run_from_eq row27997Orientation.signs 32 14 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8a186a1b56184b053a67250b1a6918691a2916091ba81926121907640a9b8b398b198a1b598b3b08392612160a698b3986184608498b38691a9b8b39898b3b093 box27997_5_gram14_run0_eq (box27997_5_gram14_run32_eq)

def box27997_5_gram14 : Tree 12 := .close 46 0xa186a195618495b3a672a6918691a291a961926195b021907640a9b8a186a1b56184b053a67250b1a6918691a2916091ba81926121907640a9b8b398b198a1b598b3b08392612160a698b3986184608498b38691a9b8b39898b3b093
private theorem box27997_5_gram14_checked : box27997_5_gram14.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box27997_5_gram14_run (by decide +kernel)

def box27997_5_gram8 : Tree 12 := .split 2 0xb195ba81 3 11 (-65738790323292) box27997_5_gram9 box27997_5_gram14
private theorem box27997_5_gram8_checked : box27997_5_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box27997_5_gram8_run box27997_5_gram8_left_eq box27997_5_gram8_right_eq box27997_5_gram9_checked box27997_5_gram14_checked

def box27997_5_gram6 : Tree 12 := .split 0 0x0 1 11 (81113506043146) box27997_5_gram7 box27997_5_gram8
private theorem box27997_5_gram6_checked : box27997_5_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_5_gram6_run box27997_5_gram6_left_eq box27997_5_gram6_right_eq box27997_5_gram7_checked box27997_5_gram8_checked

def box27997_5_gram0 : Tree 12 := .split 8 0x97647032327076406340978363916091 3 11 (-112494026408898) box27997_5_gram1 box27997_5_gram6
private theorem box27997_5_gram0_checked : box27997_5_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_5_start = true :=
  Tree.checkToFrom_split_eq box27997_5_gram0_run box27997_5_gram0_left_eq box27997_5_gram0_right_eq box27997_5_gram1_checked box27997_5_gram6_checked

def box27997_5 : CoherenceTree 12 := .box box27997_5_gram0

theorem box27997_5_checked : box27997_5.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box27997_5_gram0)
    box27997_5_start_eq box27997_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
