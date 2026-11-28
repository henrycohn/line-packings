module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box00.Bounds

/-! # Gram checks for row 27034 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27034_0_gram239_run : box27034_0_gram165_right.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram165_right :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram165_right

private def box27034_0_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram165_right 0 0 0 11 (60506952112072) false).map Grid.toRows)
private def box27034_0_gram239_left : Option (Grid 12) := box27034_0_gram239_leftRows.map Grid.ofRows
private theorem box27034_0_gram239_left_eq : splitChild? row27034Orientation.signs box27034_0_gram165_right 0 0 0 11 (60506952112072) false = box27034_0_gram239_left := by decide +kernel

private def box27034_0_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram165_right 0 0 0 11 (60506952112072) true).map Grid.toRows)
private def box27034_0_gram239_right : Option (Grid 12) := box27034_0_gram239_rightRows.map Grid.ofRows
private theorem box27034_0_gram239_right_eq : splitChild? row27034Orientation.signs box27034_0_gram165_right 0 0 0 11 (60506952112072) true = box27034_0_gram239_right := by decide +kernel

private def box27034_0_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram239_left.bind (run row27034Orientation.signs 1 0xb430))).map Grid.toRows)
private def box27034_0_gram240_run0 : Option (Grid 12) := box27034_0_gram240_run0Rows.map Grid.ofRows
private theorem box27034_0_gram240_run0_eq : (box27034_0_gram239_left.bind (run row27034Orientation.signs 1 0xb430)) = box27034_0_gram240_run0 := by decide +kernel

private theorem box27034_0_gram240_run : box27034_0_gram239_left.bind (run row27034Orientation.signs 1 0xb430) = box27034_0_gram240_run0 :=
  box27034_0_gram240_run0_eq

private def box27034_0_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram240_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram240_left : Option (Grid 12) := box27034_0_gram240_leftRows.map Grid.ofRows
private theorem box27034_0_gram240_left_eq : splitChild? row27034Orientation.signs box27034_0_gram240_run0 0 0 0 6 (156520458802562) false = box27034_0_gram240_left := by decide +kernel

private def box27034_0_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram240_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram240_right : Option (Grid 12) := box27034_0_gram240_rightRows.map Grid.ofRows
private theorem box27034_0_gram240_right_eq : splitChild? row27034Orientation.signs box27034_0_gram240_run0 0 0 0 6 (156520458802562) true = box27034_0_gram240_right := by decide +kernel

private def box27034_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram240_left.bind (run row27034Orientation.signs 2 0xb2606320))).map Grid.toRows)
private def box27034_0_gram241_run0 : Option (Grid 12) := box27034_0_gram241_run0Rows.map Grid.ofRows
private theorem box27034_0_gram241_run0_eq : (box27034_0_gram240_left.bind (run row27034Orientation.signs 2 0xb2606320)) = box27034_0_gram241_run0 := by decide +kernel

private theorem box27034_0_gram241_run : box27034_0_gram240_left.bind (run row27034Orientation.signs 2 0xb2606320) = box27034_0_gram241_run0 :=
  box27034_0_gram241_run0_eq

private def box27034_0_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram241_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram241_left : Option (Grid 12) := box27034_0_gram241_leftRows.map Grid.ofRows
private theorem box27034_0_gram241_left_eq : splitChild? row27034Orientation.signs box27034_0_gram241_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram241_left := by decide +kernel

private def box27034_0_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram241_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram241_right : Option (Grid 12) := box27034_0_gram241_rightRows.map Grid.ofRows
private theorem box27034_0_gram241_right_eq : splitChild? row27034Orientation.signs box27034_0_gram241_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram241_right := by decide +kernel

private def box27034_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram241_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_0_gram242_run0 : Option (Grid 12) := box27034_0_gram242_run0Rows.map Grid.ofRows
private theorem box27034_0_gram242_run0_eq : (box27034_0_gram241_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_0_gram242_run0 := by decide +kernel

private theorem box27034_0_gram242_run : box27034_0_gram241_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_0_gram242_run0 :=
  box27034_0_gram242_run0_eq

private def box27034_0_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram242_run0 0 0 0 11 (36565224289843) false).map Grid.toRows)
private def box27034_0_gram242_left : Option (Grid 12) := box27034_0_gram242_leftRows.map Grid.ofRows
private theorem box27034_0_gram242_left_eq : splitChild? row27034Orientation.signs box27034_0_gram242_run0 0 0 0 11 (36565224289843) false = box27034_0_gram242_left := by decide +kernel

private def box27034_0_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram242_run0 0 0 0 11 (36565224289843) true).map Grid.toRows)
private def box27034_0_gram242_right : Option (Grid 12) := box27034_0_gram242_rightRows.map Grid.ofRows
private theorem box27034_0_gram242_right_eq : splitChild? row27034Orientation.signs box27034_0_gram242_run0 0 0 0 11 (36565224289843) true = box27034_0_gram242_right := by decide +kernel

private def box27034_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram242_left.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_0_gram243_run0 : Option (Grid 12) := box27034_0_gram243_run0Rows.map Grid.ofRows
private theorem box27034_0_gram243_run0_eq : (box27034_0_gram242_left.bind (run row27034Orientation.signs 1 0xb410)) = box27034_0_gram243_run0 := by decide +kernel

private theorem box27034_0_gram243_run : box27034_0_gram242_left.bind (run row27034Orientation.signs 1 0xb410) = box27034_0_gram243_run0 :=
  box27034_0_gram243_run0_eq

private def box27034_0_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram243_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram243_left : Option (Grid 12) := box27034_0_gram243_leftRows.map Grid.ofRows
private theorem box27034_0_gram243_left_eq : splitChild? row27034Orientation.signs box27034_0_gram243_run0 0 0 0 6 (132702028681120) false = box27034_0_gram243_left := by decide +kernel

private def box27034_0_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram243_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram243_right : Option (Grid 12) := box27034_0_gram243_rightRows.map Grid.ofRows
private theorem box27034_0_gram243_right_eq : splitChild? row27034Orientation.signs box27034_0_gram243_run0 0 0 0 6 (132702028681120) true = box27034_0_gram243_right := by decide +kernel

private def box27034_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram243_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_0_gram244_run0 : Option (Grid 12) := box27034_0_gram244_run0Rows.map Grid.ofRows
private theorem box27034_0_gram244_run0_eq : (box27034_0_gram243_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_0_gram244_run0 := by decide +kernel

private theorem box27034_0_gram244_run : box27034_0_gram243_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_0_gram244_run0 :=
  box27034_0_gram244_run0_eq

def box27034_0_gram244 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_0_gram244_checked : box27034_0_gram244.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram243_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram244_run (by decide +kernel)

private def box27034_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram243_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_0_gram245_run0 : Option (Grid 12) := box27034_0_gram245_run0Rows.map Grid.ofRows
private theorem box27034_0_gram245_run0_eq : (box27034_0_gram243_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_0_gram245_run0 := by decide +kernel

private theorem box27034_0_gram245_run : box27034_0_gram243_right.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_0_gram245_run0 :=
  box27034_0_gram245_run0_eq

def box27034_0_gram245 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_0_gram245_checked : box27034_0_gram245.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram243_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram245_run (by decide +kernel)

def box27034_0_gram243 : Tree 12 := .split 1 0xb410 0 6 (132702028681120) box27034_0_gram244 box27034_0_gram245
private theorem box27034_0_gram243_checked : box27034_0_gram243.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram242_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram243_run box27034_0_gram243_left_eq box27034_0_gram243_right_eq box27034_0_gram244_checked box27034_0_gram245_checked

private def box27034_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram242_right.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410))).map Grid.toRows)
private def box27034_0_gram246_run0 : Option (Grid 12) := box27034_0_gram246_run0Rows.map Grid.ofRows
private theorem box27034_0_gram246_run0_eq : (box27034_0_gram242_right.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410)) = box27034_0_gram246_run0 := by decide +kernel

private theorem box27034_0_gram246_run : box27034_0_gram242_right.bind (run row27034Orientation.signs 5 0x421021b0b260b130b410) = box27034_0_gram246_run0 :=
  box27034_0_gram246_run0_eq

private def box27034_0_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram246_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram246_left : Option (Grid 12) := box27034_0_gram246_leftRows.map Grid.ofRows
private theorem box27034_0_gram246_left_eq : splitChild? row27034Orientation.signs box27034_0_gram246_run0 0 0 0 6 (132702028681120) false = box27034_0_gram246_left := by decide +kernel

private def box27034_0_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram246_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram246_right : Option (Grid 12) := box27034_0_gram246_rightRows.map Grid.ofRows
private theorem box27034_0_gram246_right_eq : splitChild? row27034Orientation.signs box27034_0_gram246_run0 0 0 0 6 (132702028681120) true = box27034_0_gram246_right := by decide +kernel

private def box27034_0_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram246_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260))).map Grid.toRows)
private def box27034_0_gram247_run0 : Option (Grid 12) := box27034_0_gram247_run0Rows.map Grid.ofRows
private theorem box27034_0_gram247_run0_eq : (box27034_0_gram246_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260)) = box27034_0_gram247_run0 := by decide +kernel

private theorem box27034_0_gram247_run : box27034_0_gram246_left.bind (run row27034Orientation.signs 5 0x4296926442b0b460b260) = box27034_0_gram247_run0 :=
  box27034_0_gram247_run0_eq

def box27034_0_gram247 : Tree 12 := .close 5 0x4296926442b0b460b260
private theorem box27034_0_gram247_checked : box27034_0_gram247.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram246_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram247_run (by decide +kernel)

private def box27034_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram246_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_0_gram248_run0 : Option (Grid 12) := box27034_0_gram248_run0Rows.map Grid.ofRows
private theorem box27034_0_gram248_run0_eq : (box27034_0_gram246_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_0_gram248_run0 := by decide +kernel

private theorem box27034_0_gram248_run : box27034_0_gram246_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_0_gram248_run0 :=
  box27034_0_gram248_run0_eq

def box27034_0_gram248 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_0_gram248_checked : box27034_0_gram248.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram246_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram248_run (by decide +kernel)

def box27034_0_gram246 : Tree 12 := .split 5 0x421021b0b260b130b410 0 6 (132702028681120) box27034_0_gram247 box27034_0_gram248
private theorem box27034_0_gram246_checked : box27034_0_gram246.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram242_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram246_run box27034_0_gram246_left_eq box27034_0_gram246_right_eq box27034_0_gram247_checked box27034_0_gram248_checked

def box27034_0_gram242 : Tree 12 := .split 1 0xb496 0 11 (36565224289843) box27034_0_gram243 box27034_0_gram246
private theorem box27034_0_gram242_checked : box27034_0_gram242.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram241_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram242_run box27034_0_gram242_left_eq box27034_0_gram242_right_eq box27034_0_gram243_checked box27034_0_gram246_checked

private def box27034_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram241_right.bind (run row27034Orientation.signs 27 0x605465b3604265b064b054b0b450b34063406042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340))).map Grid.toRows)
private def box27034_0_gram249_run0 : Option (Grid 12) := box27034_0_gram249_run0Rows.map Grid.ofRows
private theorem box27034_0_gram249_run0_eq : (box27034_0_gram241_right.bind (run row27034Orientation.signs 27 0x605465b3604265b064b054b0b450b34063406042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340)) = box27034_0_gram249_run0 := by decide +kernel

private theorem box27034_0_gram249_run : box27034_0_gram241_right.bind (run row27034Orientation.signs 27 0x605465b3604265b064b054b0b450b34063406042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340) = box27034_0_gram249_run0 :=
  box27034_0_gram249_run0_eq

def box27034_0_gram249 : Tree 12 := .close 27 0x605465b3604265b064b054b0b450b34063406042504154b042b0b460b4635041b31050b1b16061405463614363406310429661436340
private theorem box27034_0_gram249_checked : box27034_0_gram249.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram241_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram249_run (by decide +kernel)

def box27034_0_gram241 : Tree 12 := .split 2 0xb2606320 4 6 (-61246738316794) box27034_0_gram242 box27034_0_gram249
private theorem box27034_0_gram241_checked : box27034_0_gram241.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram240_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram241_run box27034_0_gram241_left_eq box27034_0_gram241_right_eq box27034_0_gram242_checked box27034_0_gram249_checked

private def box27034_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram240_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_0_gram250_run0 : Option (Grid 12) := box27034_0_gram250_run0Rows.map Grid.ofRows
private theorem box27034_0_gram250_run0_eq : (box27034_0_gram240_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram250_run0 := by decide +kernel

private theorem box27034_0_gram250_run : box27034_0_gram240_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram250_run0 :=
  box27034_0_gram250_run0_eq

private def box27034_0_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram250_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram250_left : Option (Grid 12) := box27034_0_gram250_leftRows.map Grid.ofRows
private theorem box27034_0_gram250_left_eq : splitChild? row27034Orientation.signs box27034_0_gram250_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram250_left := by decide +kernel

private def box27034_0_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram250_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram250_right : Option (Grid 12) := box27034_0_gram250_rightRows.map Grid.ofRows
private theorem box27034_0_gram250_right_eq : splitChild? row27034Orientation.signs box27034_0_gram250_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram250_right := by decide +kernel

private def box27034_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram250_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram251_run0 : Option (Grid 12) := box27034_0_gram251_run0Rows.map Grid.ofRows
private theorem box27034_0_gram251_run0_eq : (box27034_0_gram250_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram251_run0 := by decide +kernel

private theorem box27034_0_gram251_run : box27034_0_gram250_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram251_run0 :=
  box27034_0_gram251_run0_eq

private def box27034_0_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram251_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram251_left : Option (Grid 12) := box27034_0_gram251_leftRows.map Grid.ofRows
private theorem box27034_0_gram251_left_eq : splitChild? row27034Orientation.signs box27034_0_gram251_run0 0 0 0 6 (180338888924004) false = box27034_0_gram251_left := by decide +kernel

private def box27034_0_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram251_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram251_right : Option (Grid 12) := box27034_0_gram251_rightRows.map Grid.ofRows
private theorem box27034_0_gram251_right_eq : splitChild? row27034Orientation.signs box27034_0_gram251_run0 0 0 0 6 (180338888924004) true = box27034_0_gram251_right := by decide +kernel

private def box27034_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram251_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140))).map Grid.toRows)
private def box27034_0_gram252_run0 : Option (Grid 12) := box27034_0_gram252_run0Rows.map Grid.ofRows
private theorem box27034_0_gram252_run0_eq : (box27034_0_gram251_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140)) = box27034_0_gram252_run0 := by decide +kernel

private theorem box27034_0_gram252_run : box27034_0_gram251_left.bind (run row27034Orientation.signs 7 0x6420429692644260421021606140) = box27034_0_gram252_run0 :=
  box27034_0_gram252_run0_eq

def box27034_0_gram252 : Tree 12 := .close 7 0x6420429692644260421021606140
private theorem box27034_0_gram252_checked : box27034_0_gram252.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram251_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram252_run (by decide +kernel)

private def box27034_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram251_right.bind (run row27034Orientation.signs 12 0x64204296926460b2b2604260421060b2b260216061406120))).map Grid.toRows)
private def box27034_0_gram253_run0 : Option (Grid 12) := box27034_0_gram253_run0Rows.map Grid.ofRows
private theorem box27034_0_gram253_run0_eq : (box27034_0_gram251_right.bind (run row27034Orientation.signs 12 0x64204296926460b2b2604260421060b2b260216061406120)) = box27034_0_gram253_run0 := by decide +kernel

private theorem box27034_0_gram253_run : box27034_0_gram251_right.bind (run row27034Orientation.signs 12 0x64204296926460b2b2604260421060b2b260216061406120) = box27034_0_gram253_run0 :=
  box27034_0_gram253_run0_eq

def box27034_0_gram253 : Tree 12 := .close 12 0x64204296926460b2b2604260421060b2b260216061406120
private theorem box27034_0_gram253_checked : box27034_0_gram253.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram251_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram253_run (by decide +kernel)

def box27034_0_gram251 : Tree 12 := .split 1 0x4296 0 6 (180338888924004) box27034_0_gram252 box27034_0_gram253
private theorem box27034_0_gram251_checked : box27034_0_gram251.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram250_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram251_run box27034_0_gram251_left_eq box27034_0_gram251_right_eq box27034_0_gram252_checked box27034_0_gram253_checked

private def box27034_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram250_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram254_run0 : Option (Grid 12) := box27034_0_gram254_run0Rows.map Grid.ofRows
private theorem box27034_0_gram254_run0_eq : (box27034_0_gram250_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram254_run0 := by decide +kernel

private theorem box27034_0_gram254_run : box27034_0_gram250_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram254_run0 :=
  box27034_0_gram254_run0_eq

private def box27034_0_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram254_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram254_left : Option (Grid 12) := box27034_0_gram254_leftRows.map Grid.ofRows
private theorem box27034_0_gram254_left_eq : splitChild? row27034Orientation.signs box27034_0_gram254_run0 0 0 0 6 (180338888924004) false = box27034_0_gram254_left := by decide +kernel

private def box27034_0_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram254_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram254_right : Option (Grid 12) := box27034_0_gram254_rightRows.map Grid.ofRows
private theorem box27034_0_gram254_right_eq : splitChild? row27034Orientation.signs box27034_0_gram254_run0 0 0 0 6 (180338888924004) true = box27034_0_gram254_right := by decide +kernel

private def box27034_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram254_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310))).map Grid.toRows)
private def box27034_0_gram255_run0 : Option (Grid 12) := box27034_0_gram255_run0Rows.map Grid.ofRows
private theorem box27034_0_gram255_run0_eq : (box27034_0_gram254_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310)) = box27034_0_gram255_run0 := by decide +kernel

private theorem box27034_0_gram255_run : box27034_0_gram254_left.bind (run row27034Orientation.signs 8 0x60424260421021606140614363406310) = box27034_0_gram255_run0 :=
  box27034_0_gram255_run0_eq

def box27034_0_gram255 : Tree 12 := .close 8 0x60424260421021606140614363406310
private theorem box27034_0_gram255_checked : box27034_0_gram255.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram254_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram255_run (by decide +kernel)

private def box27034_0_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram254_right.bind (run row27034Orientation.signs 7 0x60424260421060b2b26021606120))).map Grid.toRows)
private def box27034_0_gram256_run0 : Option (Grid 12) := box27034_0_gram256_run0Rows.map Grid.ofRows
private theorem box27034_0_gram256_run0_eq : (box27034_0_gram254_right.bind (run row27034Orientation.signs 7 0x60424260421060b2b26021606120)) = box27034_0_gram256_run0 := by decide +kernel

private theorem box27034_0_gram256_run : box27034_0_gram254_right.bind (run row27034Orientation.signs 7 0x60424260421060b2b26021606120) = box27034_0_gram256_run0 :=
  box27034_0_gram256_run0_eq

def box27034_0_gram256 : Tree 12 := .close 7 0x60424260421060b2b26021606120
private theorem box27034_0_gram256_checked : box27034_0_gram256.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram254_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram256_run (by decide +kernel)

def box27034_0_gram254 : Tree 12 := .split 1 0x4296 0 6 (180338888924004) box27034_0_gram255 box27034_0_gram256
private theorem box27034_0_gram254_checked : box27034_0_gram254.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram250_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram254_run box27034_0_gram254_left_eq box27034_0_gram254_right_eq box27034_0_gram255_checked box27034_0_gram256_checked

def box27034_0_gram250 : Tree 12 := .split 1 0x6120 4 6 (-61246738316794) box27034_0_gram251 box27034_0_gram254
private theorem box27034_0_gram250_checked : box27034_0_gram250.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram240_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram250_run box27034_0_gram250_left_eq box27034_0_gram250_right_eq box27034_0_gram251_checked box27034_0_gram254_checked

def box27034_0_gram240 : Tree 12 := .split 1 0xb430 0 6 (156520458802562) box27034_0_gram241 box27034_0_gram250
private theorem box27034_0_gram240_checked : box27034_0_gram240.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram239_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram240_run box27034_0_gram240_left_eq box27034_0_gram240_right_eq box27034_0_gram241_checked box27034_0_gram250_checked

private def box27034_0_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram239_right.bind (run row27034Orientation.signs 2 0xb430b310))).map Grid.toRows)
private def box27034_0_gram257_run0 : Option (Grid 12) := box27034_0_gram257_run0Rows.map Grid.ofRows
private theorem box27034_0_gram257_run0_eq : (box27034_0_gram239_right.bind (run row27034Orientation.signs 2 0xb430b310)) = box27034_0_gram257_run0 := by decide +kernel

private theorem box27034_0_gram257_run : box27034_0_gram239_right.bind (run row27034Orientation.signs 2 0xb430b310) = box27034_0_gram257_run0 :=
  box27034_0_gram257_run0_eq

private def box27034_0_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram257_run0 0 0 0 6 (156520458802562) false).map Grid.toRows)
private def box27034_0_gram257_left : Option (Grid 12) := box27034_0_gram257_leftRows.map Grid.ofRows
private theorem box27034_0_gram257_left_eq : splitChild? row27034Orientation.signs box27034_0_gram257_run0 0 0 0 6 (156520458802562) false = box27034_0_gram257_left := by decide +kernel

private def box27034_0_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram257_run0 0 0 0 6 (156520458802562) true).map Grid.toRows)
private def box27034_0_gram257_right : Option (Grid 12) := box27034_0_gram257_rightRows.map Grid.ofRows
private theorem box27034_0_gram257_right_eq : splitChild? row27034Orientation.signs box27034_0_gram257_run0 0 0 0 6 (156520458802562) true = box27034_0_gram257_right := by decide +kernel

private def box27034_0_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram257_left.bind (run row27034Orientation.signs 1 0x6320))).map Grid.toRows)
private def box27034_0_gram258_run0 : Option (Grid 12) := box27034_0_gram258_run0Rows.map Grid.ofRows
private theorem box27034_0_gram258_run0_eq : (box27034_0_gram257_left.bind (run row27034Orientation.signs 1 0x6320)) = box27034_0_gram258_run0 := by decide +kernel

private theorem box27034_0_gram258_run : box27034_0_gram257_left.bind (run row27034Orientation.signs 1 0x6320) = box27034_0_gram258_run0 :=
  box27034_0_gram258_run0_eq

private def box27034_0_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram258_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram258_left : Option (Grid 12) := box27034_0_gram258_leftRows.map Grid.ofRows
private theorem box27034_0_gram258_left_eq : splitChild? row27034Orientation.signs box27034_0_gram258_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram258_left := by decide +kernel

private def box27034_0_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram258_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram258_right : Option (Grid 12) := box27034_0_gram258_rightRows.map Grid.ofRows
private theorem box27034_0_gram258_right_eq : splitChild? row27034Orientation.signs box27034_0_gram258_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram258_right := by decide +kernel

private theorem box27034_0_gram259_run : box27034_0_gram258_left.bind (run row27034Orientation.signs 0 0x0) = box27034_0_gram258_left :=
  run_from_zero row27034Orientation.signs 0 box27034_0_gram258_left

private def box27034_0_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram258_left 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram259_left : Option (Grid 12) := box27034_0_gram259_leftRows.map Grid.ofRows
private theorem box27034_0_gram259_left_eq : splitChild? row27034Orientation.signs box27034_0_gram258_left 0 0 0 11 (84448679934301) false = box27034_0_gram259_left := by decide +kernel

private def box27034_0_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram258_left 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram259_right : Option (Grid 12) := box27034_0_gram259_rightRows.map Grid.ofRows
private theorem box27034_0_gram259_right_eq : splitChild? row27034Orientation.signs box27034_0_gram258_left 0 0 0 11 (84448679934301) true = box27034_0_gram259_right := by decide +kernel

private def box27034_0_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram259_left.bind (run row27034Orientation.signs 3 0x421021b0b260))).map Grid.toRows)
private def box27034_0_gram260_run0 : Option (Grid 12) := box27034_0_gram260_run0Rows.map Grid.ofRows
private theorem box27034_0_gram260_run0_eq : (box27034_0_gram259_left.bind (run row27034Orientation.signs 3 0x421021b0b260)) = box27034_0_gram260_run0 := by decide +kernel

private theorem box27034_0_gram260_run : box27034_0_gram259_left.bind (run row27034Orientation.signs 3 0x421021b0b260) = box27034_0_gram260_run0 :=
  box27034_0_gram260_run0_eq

private def box27034_0_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram260_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram260_left : Option (Grid 12) := box27034_0_gram260_leftRows.map Grid.ofRows
private theorem box27034_0_gram260_left_eq : splitChild? row27034Orientation.signs box27034_0_gram260_run0 0 0 0 6 (132702028681120) false = box27034_0_gram260_left := by decide +kernel

private def box27034_0_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram260_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram260_right : Option (Grid 12) := box27034_0_gram260_rightRows.map Grid.ofRows
private theorem box27034_0_gram260_right_eq : splitChild? row27034Orientation.signs box27034_0_gram260_run0 0 0 0 6 (132702028681120) true = box27034_0_gram260_right := by decide +kernel

private def box27034_0_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram260_left.bind (run row27034Orientation.signs 9 0x40b550b1b460b1606140b463614363406310))).map Grid.toRows)
private def box27034_0_gram261_run0 : Option (Grid 12) := box27034_0_gram261_run0Rows.map Grid.ofRows
private theorem box27034_0_gram261_run0_eq : (box27034_0_gram260_left.bind (run row27034Orientation.signs 9 0x40b550b1b460b1606140b463614363406310)) = box27034_0_gram261_run0 := by decide +kernel

private theorem box27034_0_gram261_run : box27034_0_gram260_left.bind (run row27034Orientation.signs 9 0x40b550b1b460b1606140b463614363406310) = box27034_0_gram261_run0 :=
  box27034_0_gram261_run0_eq

def box27034_0_gram261 : Tree 12 := .close 9 0x40b550b1b460b1606140b463614363406310
private theorem box27034_0_gram261_checked : box27034_0_gram261.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram260_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram261_run (by decide +kernel)

private def box27034_0_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram260_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260))).map Grid.toRows)
private def box27034_0_gram262_run0 : Option (Grid 12) := box27034_0_gram262_run0Rows.map Grid.ofRows
private theorem box27034_0_gram262_run0_eq : (box27034_0_gram260_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260)) = box27034_0_gram262_run0 := by decide +kernel

private theorem box27034_0_gram262_run : box27034_0_gram260_right.bind (run row27034Orientation.signs 6 0x642042969264426042b0b260) = box27034_0_gram262_run0 :=
  box27034_0_gram262_run0_eq

def box27034_0_gram262 : Tree 12 := .close 6 0x642042969264426042b0b260
private theorem box27034_0_gram262_checked : box27034_0_gram262.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram260_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram262_run (by decide +kernel)

def box27034_0_gram260 : Tree 12 := .split 3 0x421021b0b260 0 6 (132702028681120) box27034_0_gram261 box27034_0_gram262
private theorem box27034_0_gram260_checked : box27034_0_gram260.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram259_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram260_run box27034_0_gram260_left_eq box27034_0_gram260_right_eq box27034_0_gram261_checked box27034_0_gram262_checked

private def box27034_0_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram259_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430))).map Grid.toRows)
private def box27034_0_gram263_run0 : Option (Grid 12) := box27034_0_gram263_run0Rows.map Grid.ofRows
private theorem box27034_0_gram263_run0_eq : (box27034_0_gram259_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430)) = box27034_0_gram263_run0 := by decide +kernel

private theorem box27034_0_gram263_run : box27034_0_gram259_right.bind (run row27034Orientation.signs 5 0x4231421021b0b260b430) = box27034_0_gram263_run0 :=
  box27034_0_gram263_run0_eq

private def box27034_0_gram263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram263_run0 0 0 0 6 (132702028681120) false).map Grid.toRows)
private def box27034_0_gram263_left : Option (Grid 12) := box27034_0_gram263_leftRows.map Grid.ofRows
private theorem box27034_0_gram263_left_eq : splitChild? row27034Orientation.signs box27034_0_gram263_run0 0 0 0 6 (132702028681120) false = box27034_0_gram263_left := by decide +kernel

private def box27034_0_gram263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram263_run0 0 0 0 6 (132702028681120) true).map Grid.toRows)
private def box27034_0_gram263_right : Option (Grid 12) := box27034_0_gram263_rightRows.map Grid.ofRows
private theorem box27034_0_gram263_right_eq : splitChild? row27034Orientation.signs box27034_0_gram263_run0 0 0 0 6 (132702028681120) true = box27034_0_gram263_right := by decide +kernel

private def box27034_0_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram263_left.bind (run row27034Orientation.signs 4 0xb064b46363406310))).map Grid.toRows)
private def box27034_0_gram264_run0 : Option (Grid 12) := box27034_0_gram264_run0Rows.map Grid.ofRows
private theorem box27034_0_gram264_run0_eq : (box27034_0_gram263_left.bind (run row27034Orientation.signs 4 0xb064b46363406310)) = box27034_0_gram264_run0 := by decide +kernel

private theorem box27034_0_gram264_run : box27034_0_gram263_left.bind (run row27034Orientation.signs 4 0xb064b46363406310) = box27034_0_gram264_run0 :=
  box27034_0_gram264_run0_eq

def box27034_0_gram264 : Tree 12 := .close 4 0xb064b46363406310
private theorem box27034_0_gram264_checked : box27034_0_gram264.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram263_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram264_run (by decide +kernel)

private def box27034_0_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram263_right.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_0_gram265_run0 : Option (Grid 12) := box27034_0_gram265_run0Rows.map Grid.ofRows
private theorem box27034_0_gram265_run0_eq : (box27034_0_gram263_right.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_0_gram265_run0 := by decide +kernel

private theorem box27034_0_gram265_run : box27034_0_gram263_right.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_0_gram265_run0 :=
  box27034_0_gram265_run0_eq

def box27034_0_gram265 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_0_gram265_checked : box27034_0_gram265.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram263_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram265_run (by decide +kernel)

def box27034_0_gram263 : Tree 12 := .split 5 0x4231421021b0b260b430 0 6 (132702028681120) box27034_0_gram264 box27034_0_gram265
private theorem box27034_0_gram263_checked : box27034_0_gram263.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram259_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram263_run box27034_0_gram263_left_eq box27034_0_gram263_right_eq box27034_0_gram264_checked box27034_0_gram265_checked

def box27034_0_gram259 : Tree 12 := .split 0 0x0 0 11 (84448679934301) box27034_0_gram260 box27034_0_gram263
private theorem box27034_0_gram259_checked : box27034_0_gram259.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram258_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram259_run box27034_0_gram259_left_eq box27034_0_gram259_right_eq box27034_0_gram260_checked box27034_0_gram263_checked

private def box27034_0_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram258_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340))).map Grid.toRows)
private def box27034_0_gram266_run0 : Option (Grid 12) := box27034_0_gram266_run0Rows.map Grid.ofRows
private theorem box27034_0_gram266_run0_eq : (box27034_0_gram258_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340)) = box27034_0_gram266_run0 := by decide +kernel

private theorem box27034_0_gram266_run : box27034_0_gram258_right.bind (run row27034Orientation.signs 9 0x64b0b460b430b064b4636340631061436340) = box27034_0_gram266_run0 :=
  box27034_0_gram266_run0_eq

def box27034_0_gram266 : Tree 12 := .close 9 0x64b0b460b430b064b4636340631061436340
private theorem box27034_0_gram266_checked : box27034_0_gram266.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram258_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram266_run (by decide +kernel)

def box27034_0_gram258 : Tree 12 := .split 1 0x6320 4 6 (-61246738316794) box27034_0_gram259 box27034_0_gram266
private theorem box27034_0_gram258_checked : box27034_0_gram258.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram257_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram258_run box27034_0_gram258_left_eq box27034_0_gram258_right_eq box27034_0_gram259_checked box27034_0_gram266_checked

private def box27034_0_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram257_right.bind (run row27034Orientation.signs 1 0x6120))).map Grid.toRows)
private def box27034_0_gram267_run0 : Option (Grid 12) := box27034_0_gram267_run0Rows.map Grid.ofRows
private theorem box27034_0_gram267_run0_eq : (box27034_0_gram257_right.bind (run row27034Orientation.signs 1 0x6120)) = box27034_0_gram267_run0 := by decide +kernel

private theorem box27034_0_gram267_run : box27034_0_gram257_right.bind (run row27034Orientation.signs 1 0x6120) = box27034_0_gram267_run0 :=
  box27034_0_gram267_run0_eq

private def box27034_0_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram267_run0 0 0 4 6 (-61246738316794) false).map Grid.toRows)
private def box27034_0_gram267_left : Option (Grid 12) := box27034_0_gram267_leftRows.map Grid.ofRows
private theorem box27034_0_gram267_left_eq : splitChild? row27034Orientation.signs box27034_0_gram267_run0 0 0 4 6 (-61246738316794) false = box27034_0_gram267_left := by decide +kernel

private def box27034_0_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram267_run0 0 0 4 6 (-61246738316794) true).map Grid.toRows)
private def box27034_0_gram267_right : Option (Grid 12) := box27034_0_gram267_rightRows.map Grid.ofRows
private theorem box27034_0_gram267_right_eq : splitChild? row27034Orientation.signs box27034_0_gram267_run0 0 0 4 6 (-61246738316794) true = box27034_0_gram267_right := by decide +kernel

private def box27034_0_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram267_left.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram268_run0 : Option (Grid 12) := box27034_0_gram268_run0Rows.map Grid.ofRows
private theorem box27034_0_gram268_run0_eq : (box27034_0_gram267_left.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram268_run0 := by decide +kernel

private theorem box27034_0_gram268_run : box27034_0_gram267_left.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram268_run0 :=
  box27034_0_gram268_run0_eq

private def box27034_0_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram268_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram268_left : Option (Grid 12) := box27034_0_gram268_leftRows.map Grid.ofRows
private theorem box27034_0_gram268_left_eq : splitChild? row27034Orientation.signs box27034_0_gram268_run0 0 0 0 11 (84448679934301) false = box27034_0_gram268_left := by decide +kernel

private def box27034_0_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram268_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram268_right : Option (Grid 12) := box27034_0_gram268_rightRows.map Grid.ofRows
private theorem box27034_0_gram268_right_eq : splitChild? row27034Orientation.signs box27034_0_gram268_run0 0 0 0 11 (84448679934301) true = box27034_0_gram268_right := by decide +kernel

private def box27034_0_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram268_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_0_gram269_run0 : Option (Grid 12) := box27034_0_gram269_run0Rows.map Grid.ofRows
private theorem box27034_0_gram269_run0_eq : (box27034_0_gram268_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_0_gram269_run0 := by decide +kernel

private theorem box27034_0_gram269_run : box27034_0_gram268_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_0_gram269_run0 :=
  box27034_0_gram269_run0_eq

private def box27034_0_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram269_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram269_left : Option (Grid 12) := box27034_0_gram269_leftRows.map Grid.ofRows
private theorem box27034_0_gram269_left_eq : splitChild? row27034Orientation.signs box27034_0_gram269_run0 0 0 0 6 (180338888924004) false = box27034_0_gram269_left := by decide +kernel

private def box27034_0_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram269_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram269_right : Option (Grid 12) := box27034_0_gram269_rightRows.map Grid.ofRows
private theorem box27034_0_gram269_right_eq : splitChild? row27034Orientation.signs box27034_0_gram269_run0 0 0 0 6 (180338888924004) true = box27034_0_gram269_right := by decide +kernel

private def box27034_0_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram269_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310))).map Grid.toRows)
private def box27034_0_gram270_run0 : Option (Grid 12) := box27034_0_gram270_run0Rows.map Grid.ofRows
private theorem box27034_0_gram270_run0_eq : (box27034_0_gram269_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310)) = box27034_0_gram270_run0 := by decide +kernel

private theorem box27034_0_gram270_run : box27034_0_gram269_left.bind (run row27034Orientation.signs 12 0x429692b3b96342b0b410b3109364b260b160634061406310) = box27034_0_gram270_run0 :=
  box27034_0_gram270_run0_eq

def box27034_0_gram270 : Tree 12 := .close 12 0x429692b3b96342b0b410b3109364b260b160634061406310
private theorem box27034_0_gram270_checked : box27034_0_gram270.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram269_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram270_run (by decide +kernel)

private def box27034_0_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram269_right.bind (run row27034Orientation.signs 18 0x6420429692b3b963b26042606340b3103210936460b2631042b0b260b160216061406120))).map Grid.toRows)
private def box27034_0_gram271_run0 : Option (Grid 12) := box27034_0_gram271_run0Rows.map Grid.ofRows
private theorem box27034_0_gram271_run0_eq : (box27034_0_gram269_right.bind (run row27034Orientation.signs 18 0x6420429692b3b963b26042606340b3103210936460b2631042b0b260b160216061406120)) = box27034_0_gram271_run0 := by decide +kernel

private theorem box27034_0_gram271_run : box27034_0_gram269_right.bind (run row27034Orientation.signs 18 0x6420429692b3b963b26042606340b3103210936460b2631042b0b260b160216061406120) = box27034_0_gram271_run0 :=
  box27034_0_gram271_run0_eq

def box27034_0_gram271 : Tree 12 := .close 18 0x6420429692b3b963b26042606340b3103210936460b2631042b0b260b160216061406120
private theorem box27034_0_gram271_checked : box27034_0_gram271.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram269_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram271_run (by decide +kernel)

def box27034_0_gram269 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (180338888924004) box27034_0_gram270 box27034_0_gram271
private theorem box27034_0_gram269_checked : box27034_0_gram269.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram268_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram269_run box27034_0_gram269_left_eq box27034_0_gram269_right_eq box27034_0_gram270_checked box27034_0_gram271_checked

private def box27034_0_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram268_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260))).map Grid.toRows)
private def box27034_0_gram272_run0 : Option (Grid 12) := box27034_0_gram272_run0Rows.map Grid.ofRows
private theorem box27034_0_gram272_run0_eq : (box27034_0_gram268_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260)) = box27034_0_gram272_run0 := by decide +kernel

private theorem box27034_0_gram272_run : box27034_0_gram268_right.bind (run row27034Orientation.signs 4 0x4231421021b0b260) = box27034_0_gram272_run0 :=
  box27034_0_gram272_run0_eq

private def box27034_0_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram272_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram272_left : Option (Grid 12) := box27034_0_gram272_leftRows.map Grid.ofRows
private theorem box27034_0_gram272_left_eq : splitChild? row27034Orientation.signs box27034_0_gram272_run0 0 0 0 6 (180338888924004) false = box27034_0_gram272_left := by decide +kernel

private def box27034_0_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram272_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram272_right : Option (Grid 12) := box27034_0_gram272_rightRows.map Grid.ofRows
private theorem box27034_0_gram272_right_eq : splitChild? row27034Orientation.signs box27034_0_gram272_run0 0 0 0 6 (180338888924004) true = box27034_0_gram272_right := by decide +kernel

private def box27034_0_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram272_left.bind (run row27034Orientation.signs 4 0x6420429692644260))).map Grid.toRows)
private def box27034_0_gram273_run0 : Option (Grid 12) := box27034_0_gram273_run0Rows.map Grid.ofRows
private theorem box27034_0_gram273_run0_eq : (box27034_0_gram272_left.bind (run row27034Orientation.signs 4 0x6420429692644260)) = box27034_0_gram273_run0 := by decide +kernel

private theorem box27034_0_gram273_run : box27034_0_gram272_left.bind (run row27034Orientation.signs 4 0x6420429692644260) = box27034_0_gram273_run0 :=
  box27034_0_gram273_run0_eq

def box27034_0_gram273 : Tree 12 := .close 4 0x6420429692644260
private theorem box27034_0_gram273_checked : box27034_0_gram273.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram272_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram273_run (by decide +kernel)

private def box27034_0_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram272_right.bind (run row27034Orientation.signs 9 0x64204296926442b0b460b410b16061406120))).map Grid.toRows)
private def box27034_0_gram274_run0 : Option (Grid 12) := box27034_0_gram274_run0Rows.map Grid.ofRows
private theorem box27034_0_gram274_run0_eq : (box27034_0_gram272_right.bind (run row27034Orientation.signs 9 0x64204296926442b0b460b410b16061406120)) = box27034_0_gram274_run0 := by decide +kernel

private theorem box27034_0_gram274_run : box27034_0_gram272_right.bind (run row27034Orientation.signs 9 0x64204296926442b0b460b410b16061406120) = box27034_0_gram274_run0 :=
  box27034_0_gram274_run0_eq

def box27034_0_gram274 : Tree 12 := .close 9 0x64204296926442b0b460b410b16061406120
private theorem box27034_0_gram274_checked : box27034_0_gram274.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram272_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram274_run (by decide +kernel)

def box27034_0_gram272 : Tree 12 := .split 4 0x4231421021b0b260 0 6 (180338888924004) box27034_0_gram273 box27034_0_gram274
private theorem box27034_0_gram272_checked : box27034_0_gram272.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram268_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram272_run box27034_0_gram272_left_eq box27034_0_gram272_right_eq box27034_0_gram273_checked box27034_0_gram274_checked

def box27034_0_gram268 : Tree 12 := .split 1 0x4296 0 11 (84448679934301) box27034_0_gram269 box27034_0_gram272
private theorem box27034_0_gram268_checked : box27034_0_gram268.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram267_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram268_run box27034_0_gram268_left_eq box27034_0_gram268_right_eq box27034_0_gram269_checked box27034_0_gram272_checked

private def box27034_0_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram267_right.bind (run row27034Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27034_0_gram275_run0 : Option (Grid 12) := box27034_0_gram275_run0Rows.map Grid.ofRows
private theorem box27034_0_gram275_run0_eq : (box27034_0_gram267_right.bind (run row27034Orientation.signs 1 0x4296)) = box27034_0_gram275_run0 := by decide +kernel

private theorem box27034_0_gram275_run : box27034_0_gram267_right.bind (run row27034Orientation.signs 1 0x4296) = box27034_0_gram275_run0 :=
  box27034_0_gram275_run0_eq

private def box27034_0_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram275_run0 0 0 0 11 (84448679934301) false).map Grid.toRows)
private def box27034_0_gram275_left : Option (Grid 12) := box27034_0_gram275_leftRows.map Grid.ofRows
private theorem box27034_0_gram275_left_eq : splitChild? row27034Orientation.signs box27034_0_gram275_run0 0 0 0 11 (84448679934301) false = box27034_0_gram275_left := by decide +kernel

private def box27034_0_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram275_run0 0 0 0 11 (84448679934301) true).map Grid.toRows)
private def box27034_0_gram275_right : Option (Grid 12) := box27034_0_gram275_rightRows.map Grid.ofRows
private theorem box27034_0_gram275_right_eq : splitChild? row27034Orientation.signs box27034_0_gram275_run0 0 0 0 11 (84448679934301) true = box27034_0_gram275_right := by decide +kernel

private def box27034_0_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram275_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130))).map Grid.toRows)
private def box27034_0_gram276_run0 : Option (Grid 12) := box27034_0_gram276_run0Rows.map Grid.ofRows
private theorem box27034_0_gram276_run0_eq : (box27034_0_gram275_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130)) = box27034_0_gram276_run0 := by decide +kernel

private theorem box27034_0_gram276_run : box27034_0_gram275_left.bind (run row27034Orientation.signs 4 0x421021b0b260b130) = box27034_0_gram276_run0 :=
  box27034_0_gram276_run0_eq

private def box27034_0_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram276_run0 0 0 0 6 (180338888924004) false).map Grid.toRows)
private def box27034_0_gram276_left : Option (Grid 12) := box27034_0_gram276_leftRows.map Grid.ofRows
private theorem box27034_0_gram276_left_eq : splitChild? row27034Orientation.signs box27034_0_gram276_run0 0 0 0 6 (180338888924004) false = box27034_0_gram276_left := by decide +kernel

private def box27034_0_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_0_gram276_run0 0 0 0 6 (180338888924004) true).map Grid.toRows)
private def box27034_0_gram276_right : Option (Grid 12) := box27034_0_gram276_rightRows.map Grid.ofRows
private theorem box27034_0_gram276_right_eq : splitChild? row27034Orientation.signs box27034_0_gram276_run0 0 0 0 6 (180338888924004) true = box27034_0_gram276_right := by decide +kernel

private def box27034_0_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram276_left.bind (run row27034Orientation.signs 3 0x642042b0b260))).map Grid.toRows)
private def box27034_0_gram277_run0 : Option (Grid 12) := box27034_0_gram277_run0Rows.map Grid.ofRows
private theorem box27034_0_gram277_run0_eq : (box27034_0_gram276_left.bind (run row27034Orientation.signs 3 0x642042b0b260)) = box27034_0_gram277_run0 := by decide +kernel

private theorem box27034_0_gram277_run : box27034_0_gram276_left.bind (run row27034Orientation.signs 3 0x642042b0b260) = box27034_0_gram277_run0 :=
  box27034_0_gram277_run0_eq

def box27034_0_gram277 : Tree 12 := .close 3 0x642042b0b260
private theorem box27034_0_gram277_checked : box27034_0_gram277.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram276_left = true :=
  Tree.checkToFrom_close_eq box27034_0_gram277_run (by decide +kernel)

private def box27034_0_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram276_right.bind (run row27034Orientation.signs 6 0x60424260642060b242b0b260))).map Grid.toRows)
private def box27034_0_gram278_run0 : Option (Grid 12) := box27034_0_gram278_run0Rows.map Grid.ofRows
private theorem box27034_0_gram278_run0_eq : (box27034_0_gram276_right.bind (run row27034Orientation.signs 6 0x60424260642060b242b0b260)) = box27034_0_gram278_run0 := by decide +kernel

private theorem box27034_0_gram278_run : box27034_0_gram276_right.bind (run row27034Orientation.signs 6 0x60424260642060b242b0b260) = box27034_0_gram278_run0 :=
  box27034_0_gram278_run0_eq

def box27034_0_gram278 : Tree 12 := .close 6 0x60424260642060b242b0b260
private theorem box27034_0_gram278_checked : box27034_0_gram278.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram276_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram278_run (by decide +kernel)

def box27034_0_gram276 : Tree 12 := .split 4 0x421021b0b260b130 0 6 (180338888924004) box27034_0_gram277 box27034_0_gram278
private theorem box27034_0_gram276_checked : box27034_0_gram276.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram275_left = true :=
  Tree.checkToFrom_split_eq box27034_0_gram276_run box27034_0_gram276_left_eq box27034_0_gram276_right_eq box27034_0_gram277_checked box27034_0_gram278_checked

private def box27034_0_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_0_gram275_right.bind (run row27034Orientation.signs 11 0x42b6423121b0b460b140b4204210321021b0b260b430))).map Grid.toRows)
private def box27034_0_gram279_run0 : Option (Grid 12) := box27034_0_gram279_run0Rows.map Grid.ofRows
private theorem box27034_0_gram279_run0_eq : (box27034_0_gram275_right.bind (run row27034Orientation.signs 11 0x42b6423121b0b460b140b4204210321021b0b260b430)) = box27034_0_gram279_run0 := by decide +kernel

private theorem box27034_0_gram279_run : box27034_0_gram275_right.bind (run row27034Orientation.signs 11 0x42b6423121b0b460b140b4204210321021b0b260b430) = box27034_0_gram279_run0 :=
  box27034_0_gram279_run0_eq

def box27034_0_gram279 : Tree 12 := .close 11 0x42b6423121b0b460b140b4204210321021b0b260b430
private theorem box27034_0_gram279_checked : box27034_0_gram279.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram275_right = true :=
  Tree.checkToFrom_close_eq box27034_0_gram279_run (by decide +kernel)

def box27034_0_gram275 : Tree 12 := .split 1 0x4296 0 11 (84448679934301) box27034_0_gram276 box27034_0_gram279
private theorem box27034_0_gram275_checked : box27034_0_gram275.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram267_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram275_run box27034_0_gram275_left_eq box27034_0_gram275_right_eq box27034_0_gram276_checked box27034_0_gram279_checked

def box27034_0_gram267 : Tree 12 := .split 1 0x6120 4 6 (-61246738316794) box27034_0_gram268 box27034_0_gram275
private theorem box27034_0_gram267_checked : box27034_0_gram267.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram257_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram267_run box27034_0_gram267_left_eq box27034_0_gram267_right_eq box27034_0_gram268_checked box27034_0_gram275_checked

def box27034_0_gram257 : Tree 12 := .split 2 0xb430b310 0 6 (156520458802562) box27034_0_gram258 box27034_0_gram267
private theorem box27034_0_gram257_checked : box27034_0_gram257.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram239_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram257_run box27034_0_gram257_left_eq box27034_0_gram257_right_eq box27034_0_gram258_checked box27034_0_gram267_checked

def box27034_0_gram239 : Tree 12 := .split 0 0x0 0 11 (60506952112072) box27034_0_gram240 box27034_0_gram257
theorem box27034_0_gram239_checked : box27034_0_gram239.checkToFrom row27034Orientation.signs (fun _ => false) box27034_0_gram165_right = true :=
  Tree.checkToFrom_split_eq box27034_0_gram239_run box27034_0_gram239_left_eq box27034_0_gram239_right_eq box27034_0_gram240_checked box27034_0_gram257_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
