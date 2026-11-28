module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part126.Row28022Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28022 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28022_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28022Pattern row28022Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box28022_5_start : Option (Grid 12) := box28022_5_startRows.map Grid.ofRows
private theorem box28022_5_start_eq : (some (angleStart row28022Pattern row28022Cuts (205635062673177, 206004498580110))) = box28022_5_start := by decide +kernel

private def box28022_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043869160918640))).map Grid.toRows)
private def box28022_5_gram0_run0 : Option (Grid 12) := box28022_5_gram0_run0Rows.map Grid.ofRows
private theorem box28022_5_gram0_run0_eq : (box28022_5_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043869160918640)) = box28022_5_gram0_run0 := by decide +kernel

private theorem box28022_5_gram0_run : box28022_5_start.bind (run row28022Orientation.signs 10 0x609292612160634054a3a153a043869160918640) = box28022_5_gram0_run0 :=
  box28022_5_gram0_run0_eq

private def box28022_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_run0 0 0 3 11 (-112494026408898) false).map Grid.toRows)
private def box28022_5_gram0_left : Option (Grid 12) := box28022_5_gram0_leftRows.map Grid.ofRows
private theorem box28022_5_gram0_left_eq : splitChild? row28022Orientation.signs box28022_5_gram0_run0 0 0 3 11 (-112494026408898) false = box28022_5_gram0_left := by decide +kernel

private def box28022_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_run0 0 0 3 11 (-112494026408898) true).map Grid.toRows)
private def box28022_5_gram0_right : Option (Grid 12) := box28022_5_gram0_rightRows.map Grid.ofRows
private theorem box28022_5_gram0_right_eq : splitChild? row28022Orientation.signs box28022_5_gram0_run0 0 0 3 11 (-112494026408898) true = box28022_5_gram0_right := by decide +kernel

private theorem box28022_5_gram1_run : box28022_5_gram0_left.bind (run row28022Orientation.signs 0 0x0) = box28022_5_gram0_left :=
  run_from_zero row28022Orientation.signs 0 box28022_5_gram0_left

private def box28022_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_left 0 0 1 11 (79524751947294) false).map Grid.toRows)
private def box28022_5_gram1_left : Option (Grid 12) := box28022_5_gram1_leftRows.map Grid.ofRows
private theorem box28022_5_gram1_left_eq : splitChild? row28022Orientation.signs box28022_5_gram0_left 0 0 1 11 (79524751947294) false = box28022_5_gram1_left := by decide +kernel

private def box28022_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_left 0 0 1 11 (79524751947294) true).map Grid.toRows)
private def box28022_5_gram1_right : Option (Grid 12) := box28022_5_gram1_rightRows.map Grid.ofRows
private theorem box28022_5_gram1_right_eq : splitChild? row28022Orientation.signs box28022_5_gram0_left 0 0 1 11 (79524751947294) true = box28022_5_gram1_right := by decide +kernel

private def box28022_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram1_left.bind (run row28022Orientation.signs 15 0x90626091928182612190926061846084849381939183908398b186b1b691))).map Grid.toRows)
private def box28022_5_gram2_run0 : Option (Grid 12) := box28022_5_gram2_run0Rows.map Grid.ofRows
private theorem box28022_5_gram2_run0_eq : (box28022_5_gram1_left.bind (run row28022Orientation.signs 15 0x90626091928182612190926061846084849381939183908398b186b1b691)) = box28022_5_gram2_run0 := by decide +kernel

private theorem box28022_5_gram2_run : box28022_5_gram1_left.bind (run row28022Orientation.signs 15 0x90626091928182612190926061846084849381939183908398b186b1b691) = box28022_5_gram2_run0 :=
  box28022_5_gram2_run0_eq

def box28022_5_gram2 : Tree 12 := .close 15 0x90626091928182612190926061846084849381939183908398b186b1b691
private theorem box28022_5_gram2_checked : box28022_5_gram2.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box28022_5_gram2_run (by decide +kernel)

private def box28022_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram1_right.bind (run row28022Orientation.signs 5 0xb195b49395b1b381b195))).map Grid.toRows)
private def box28022_5_gram3_run0 : Option (Grid 12) := box28022_5_gram3_run0Rows.map Grid.ofRows
private theorem box28022_5_gram3_run0_eq : (box28022_5_gram1_right.bind (run row28022Orientation.signs 5 0xb195b49395b1b381b195)) = box28022_5_gram3_run0 := by decide +kernel

private theorem box28022_5_gram3_run : box28022_5_gram1_right.bind (run row28022Orientation.signs 5 0xb195b49395b1b381b195) = box28022_5_gram3_run0 :=
  box28022_5_gram3_run0_eq

private def box28022_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram3_run0 0 0 3 11 (-146261549729717) false).map Grid.toRows)
private def box28022_5_gram3_left : Option (Grid 12) := box28022_5_gram3_leftRows.map Grid.ofRows
private theorem box28022_5_gram3_left_eq : splitChild? row28022Orientation.signs box28022_5_gram3_run0 0 0 3 11 (-146261549729717) false = box28022_5_gram3_left := by decide +kernel

private def box28022_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram3_run0 0 0 3 11 (-146261549729717) true).map Grid.toRows)
private def box28022_5_gram3_right : Option (Grid 12) := box28022_5_gram3_rightRows.map Grid.ofRows
private theorem box28022_5_gram3_right_eq : splitChild? row28022Orientation.signs box28022_5_gram3_run0 0 0 3 11 (-146261549729717) true = box28022_5_gram3_right := by decide +kernel

private def box28022_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram3_left.bind (run row28022Orientation.signs 1 0xb031))).map Grid.toRows)
private def box28022_5_gram4_run0 : Option (Grid 12) := box28022_5_gram4_run0Rows.map Grid.ofRows
private theorem box28022_5_gram4_run0_eq : (box28022_5_gram3_left.bind (run row28022Orientation.signs 1 0xb031)) = box28022_5_gram4_run0 := by decide +kernel

private theorem box28022_5_gram4_run : box28022_5_gram3_left.bind (run row28022Orientation.signs 1 0xb031) = box28022_5_gram4_run0 :=
  box28022_5_gram4_run0_eq

def box28022_5_gram4 : Tree 12 := .close 1 0xb031
private theorem box28022_5_gram4_checked : box28022_5_gram4.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box28022_5_gram4_run (by decide +kernel)

private def box28022_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram3_right.bind (run row28022Orientation.signs 32 0x21a9a287a195a964a893a953a65365918291926195b02190a940a6409483a053914350916381926195b02160943061846084849381939083b04350b1869198b3b493b083b043))).map Grid.toRows)
private def box28022_5_gram5_run0 : Option (Grid 12) := box28022_5_gram5_run0Rows.map Grid.ofRows
private theorem box28022_5_gram5_run0_eq : (box28022_5_gram3_right.bind (run row28022Orientation.signs 32 0x21a9a287a195a964a893a953a65365918291926195b02190a940a6409483a053914350916381926195b02160943061846084849381939083b04350b1869198b3b493b083b043)) = box28022_5_gram5_run0 := by decide +kernel

private def box28022_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram5_run0.bind (run row28022Orientation.signs 3 0x21a9a287a195))).map Grid.toRows)
private def box28022_5_gram5_run32 : Option (Grid 12) := box28022_5_gram5_run32Rows.map Grid.ofRows
private theorem box28022_5_gram5_run32_eq : (box28022_5_gram5_run0.bind (run row28022Orientation.signs 3 0x21a9a287a195)) = box28022_5_gram5_run32 := by decide +kernel

private theorem box28022_5_gram5_run : box28022_5_gram3_right.bind (run row28022Orientation.signs 35 0x21a9a287a195a964a893a953a65365918291926195b02190a940a6409483a053914350916381926195b02160943061846084849381939083b04350b1869198b3b493b083b043) = box28022_5_gram5_run32 :=
  run_from_eq row28022Orientation.signs 32 3 0x21a9a287a195a964a893a953a65365918291926195b02190a940a6409483a053914350916381926195b02160943061846084849381939083b04350b1869198b3b493b083b043 box28022_5_gram5_run0_eq (box28022_5_gram5_run32_eq)

def box28022_5_gram5 : Tree 12 := .close 35 0x21a9a287a195a964a893a953a65365918291926195b02190a940a6409483a053914350916381926195b02160943061846084849381939083b04350b1869198b3b493b083b043
private theorem box28022_5_gram5_checked : box28022_5_gram5.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box28022_5_gram5_run (by decide +kernel)

def box28022_5_gram3 : Tree 12 := .split 5 0xb195b49395b1b381b195 3 11 (-146261549729717) box28022_5_gram4 box28022_5_gram5
private theorem box28022_5_gram3_checked : box28022_5_gram3.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box28022_5_gram3_run box28022_5_gram3_left_eq box28022_5_gram3_right_eq box28022_5_gram4_checked box28022_5_gram5_checked

def box28022_5_gram1 : Tree 12 := .split 0 0x0 1 11 (79524751947294) box28022_5_gram2 box28022_5_gram3
private theorem box28022_5_gram1_checked : box28022_5_gram1.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box28022_5_gram1_run box28022_5_gram1_left_eq box28022_5_gram1_right_eq box28022_5_gram2_checked box28022_5_gram3_checked

private theorem box28022_5_gram6_run : box28022_5_gram0_right.bind (run row28022Orientation.signs 0 0x0) = box28022_5_gram0_right :=
  run_from_zero row28022Orientation.signs 0 box28022_5_gram0_right

private def box28022_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_right 0 0 1 11 (81113506043146) false).map Grid.toRows)
private def box28022_5_gram6_left : Option (Grid 12) := box28022_5_gram6_leftRows.map Grid.ofRows
private theorem box28022_5_gram6_left_eq : splitChild? row28022Orientation.signs box28022_5_gram0_right 0 0 1 11 (81113506043146) false = box28022_5_gram6_left := by decide +kernel

private def box28022_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram0_right 0 0 1 11 (81113506043146) true).map Grid.toRows)
private def box28022_5_gram6_right : Option (Grid 12) := box28022_5_gram6_rightRows.map Grid.ofRows
private theorem box28022_5_gram6_right_eq : splitChild? row28022Orientation.signs box28022_5_gram0_right 0 0 1 11 (81113506043146) true = box28022_5_gram6_right := by decide +kernel

private def box28022_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box28022_5_gram7_run0 : Option (Grid 12) := box28022_5_gram7_run0Rows.map Grid.ofRows
private theorem box28022_5_gram7_run0_eq : (box28022_5_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1)) = box28022_5_gram7_run0 := by decide +kernel

private theorem box28022_5_gram7_run : box28022_5_gram6_left.bind (run row28022Orientation.signs 2 0xb98398b1) = box28022_5_gram7_run0 :=
  box28022_5_gram7_run0_eq

def box28022_5_gram7 : Tree 12 := .close 2 0xb98398b1
private theorem box28022_5_gram7_checked : box28022_5_gram7.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box28022_5_gram7_run (by decide +kernel)

private def box28022_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram6_right.bind (run row28022Orientation.signs 2 0xb451b195))).map Grid.toRows)
private def box28022_5_gram8_run0 : Option (Grid 12) := box28022_5_gram8_run0Rows.map Grid.ofRows
private theorem box28022_5_gram8_run0_eq : (box28022_5_gram6_right.bind (run row28022Orientation.signs 2 0xb451b195)) = box28022_5_gram8_run0 := by decide +kernel

private theorem box28022_5_gram8_run : box28022_5_gram6_right.bind (run row28022Orientation.signs 2 0xb451b195) = box28022_5_gram8_run0 :=
  box28022_5_gram8_run0_eq

private def box28022_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram8_run0 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box28022_5_gram8_left : Option (Grid 12) := box28022_5_gram8_leftRows.map Grid.ofRows
private theorem box28022_5_gram8_left_eq : splitChild? row28022Orientation.signs box28022_5_gram8_run0 0 0 3 11 (-65738790323292) false = box28022_5_gram8_left := by decide +kernel

private def box28022_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram8_run0 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box28022_5_gram8_right : Option (Grid 12) := box28022_5_gram8_rightRows.map Grid.ofRows
private theorem box28022_5_gram8_right_eq : splitChild? row28022Orientation.signs box28022_5_gram8_run0 0 0 3 11 (-65738790323292) true = box28022_5_gram8_right := by decide +kernel

private def box28022_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram8_left.bind (run row28022Orientation.signs 2 0xb493b083))).map Grid.toRows)
private def box28022_5_gram9_run0 : Option (Grid 12) := box28022_5_gram9_run0Rows.map Grid.ofRows
private theorem box28022_5_gram9_run0_eq : (box28022_5_gram8_left.bind (run row28022Orientation.signs 2 0xb493b083)) = box28022_5_gram9_run0 := by decide +kernel

private theorem box28022_5_gram9_run : box28022_5_gram8_left.bind (run row28022Orientation.signs 2 0xb493b083) = box28022_5_gram9_run0 :=
  box28022_5_gram9_run0_eq

private def box28022_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram9_run0 0 0 1 11 (109368995362072) false).map Grid.toRows)
private def box28022_5_gram9_left : Option (Grid 12) := box28022_5_gram9_leftRows.map Grid.ofRows
private theorem box28022_5_gram9_left_eq : splitChild? row28022Orientation.signs box28022_5_gram9_run0 0 0 1 11 (109368995362072) false = box28022_5_gram9_left := by decide +kernel

private def box28022_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram9_run0 0 0 1 11 (109368995362072) true).map Grid.toRows)
private def box28022_5_gram9_right : Option (Grid 12) := box28022_5_gram9_rightRows.map Grid.ofRows
private theorem box28022_5_gram9_right_eq : splitChild? row28022Orientation.signs box28022_5_gram9_run0 0 0 1 11 (109368995362072) true = box28022_5_gram9_right := by decide +kernel

private def box28022_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram9_left.bind (run row28022Orientation.signs 18 0xa65365a4a653541063b465a465b165915091a6405493a05395b150b1b691b091b481b451))).map Grid.toRows)
private def box28022_5_gram10_run0 : Option (Grid 12) := box28022_5_gram10_run0Rows.map Grid.ofRows
private theorem box28022_5_gram10_run0_eq : (box28022_5_gram9_left.bind (run row28022Orientation.signs 18 0xa65365a4a653541063b465a465b165915091a6405493a05395b150b1b691b091b481b451)) = box28022_5_gram10_run0 := by decide +kernel

private theorem box28022_5_gram10_run : box28022_5_gram9_left.bind (run row28022Orientation.signs 18 0xa65365a4a653541063b465a465b165915091a6405493a05395b150b1b691b091b481b451) = box28022_5_gram10_run0 :=
  box28022_5_gram10_run0_eq

private def box28022_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram10_run0 0 0 3 11 (-89116408366095) false).map Grid.toRows)
private def box28022_5_gram10_left : Option (Grid 12) := box28022_5_gram10_leftRows.map Grid.ofRows
private theorem box28022_5_gram10_left_eq : splitChild? row28022Orientation.signs box28022_5_gram10_run0 0 0 3 11 (-89116408366095) false = box28022_5_gram10_left := by decide +kernel

private def box28022_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28022Orientation.signs box28022_5_gram10_run0 0 0 3 11 (-89116408366095) true).map Grid.toRows)
private def box28022_5_gram10_right : Option (Grid 12) := box28022_5_gram10_rightRows.map Grid.ofRows
private theorem box28022_5_gram10_right_eq : splitChild? row28022Orientation.signs box28022_5_gram10_run0 0 0 3 11 (-89116408366095) true = box28022_5_gram10_right := by decide +kernel

private def box28022_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram10_left.bind (run row28022Orientation.signs 24 0x90629281219082a7a893a953a291926195b021909083a9535091926195b02160a1b560b4ba64a96498b394b3b493b083))).map Grid.toRows)
private def box28022_5_gram11_run0 : Option (Grid 12) := box28022_5_gram11_run0Rows.map Grid.ofRows
private theorem box28022_5_gram11_run0_eq : (box28022_5_gram10_left.bind (run row28022Orientation.signs 24 0x90629281219082a7a893a953a291926195b021909083a9535091926195b02160a1b560b4ba64a96498b394b3b493b083)) = box28022_5_gram11_run0 := by decide +kernel

private theorem box28022_5_gram11_run : box28022_5_gram10_left.bind (run row28022Orientation.signs 24 0x90629281219082a7a893a953a291926195b021909083a9535091926195b02160a1b560b4ba64a96498b394b3b493b083) = box28022_5_gram11_run0 :=
  box28022_5_gram11_run0_eq

def box28022_5_gram11 : Tree 12 := .close 24 0x90629281219082a7a893a953a291926195b021909083a9535091926195b02160a1b560b4ba64a96498b394b3b493b083
private theorem box28022_5_gram11_checked : box28022_5_gram11.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box28022_5_gram11_run (by decide +kernel)

private def box28022_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram10_right.bind (run row28022Orientation.signs 5 0x43b1b431b430b410b053))).map Grid.toRows)
private def box28022_5_gram12_run0 : Option (Grid 12) := box28022_5_gram12_run0Rows.map Grid.ofRows
private theorem box28022_5_gram12_run0_eq : (box28022_5_gram10_right.bind (run row28022Orientation.signs 5 0x43b1b431b430b410b053)) = box28022_5_gram12_run0 := by decide +kernel

private theorem box28022_5_gram12_run : box28022_5_gram10_right.bind (run row28022Orientation.signs 5 0x43b1b431b430b410b053) = box28022_5_gram12_run0 :=
  box28022_5_gram12_run0_eq

def box28022_5_gram12 : Tree 12 := .close 5 0x43b1b431b430b410b053
private theorem box28022_5_gram12_checked : box28022_5_gram12.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box28022_5_gram12_run (by decide +kernel)

def box28022_5_gram10 : Tree 12 := .split 18 0xa65365a4a653541063b465a465b165915091a6405493a05395b150b1b691b091b481b451 3 11 (-89116408366095) box28022_5_gram11 box28022_5_gram12
private theorem box28022_5_gram10_checked : box28022_5_gram10.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box28022_5_gram10_run box28022_5_gram10_left_eq box28022_5_gram10_right_eq box28022_5_gram11_checked box28022_5_gram12_checked

private def box28022_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a19560b4a964a953a65395b1b69165916391b091a951a651b4515490b1956184b493849395b165b150b1b691869165919831943191b5b19595b1b051))).map Grid.toRows)
private def box28022_5_gram13_run0 : Option (Grid 12) := box28022_5_gram13_run0Rows.map Grid.ofRows
private theorem box28022_5_gram13_run0_eq : (box28022_5_gram9_right.bind (run row28022Orientation.signs 32 0xa062a691a291a091a961a19560b4a964a953a65395b1b69165916391b091a951a651b4515490b1956184b493849395b165b150b1b691869165919831943191b5b19595b1b051)) = box28022_5_gram13_run0 := by decide +kernel

private def box28022_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram13_run0.bind (run row28022Orientation.signs 3 0xa062a691a291))).map Grid.toRows)
private def box28022_5_gram13_run32 : Option (Grid 12) := box28022_5_gram13_run32Rows.map Grid.ofRows
private theorem box28022_5_gram13_run32_eq : (box28022_5_gram13_run0.bind (run row28022Orientation.signs 3 0xa062a691a291)) = box28022_5_gram13_run32 := by decide +kernel

private theorem box28022_5_gram13_run : box28022_5_gram9_right.bind (run row28022Orientation.signs 35 0xa062a691a291a091a961a19560b4a964a953a65395b1b69165916391b091a951a651b4515490b1956184b493849395b165b150b1b691869165919831943191b5b19595b1b051) = box28022_5_gram13_run32 :=
  run_from_eq row28022Orientation.signs 32 3 0xa062a691a291a091a961a19560b4a964a953a65395b1b69165916391b091a951a651b4515490b1956184b493849395b165b150b1b691869165919831943191b5b19595b1b051 box28022_5_gram13_run0_eq (box28022_5_gram13_run32_eq)

def box28022_5_gram13 : Tree 12 := .close 35 0xa062a691a291a091a961a19560b4a964a953a65395b1b69165916391b091a951a651b4515490b1956184b493849395b165b150b1b691869165919831943191b5b19595b1b051
private theorem box28022_5_gram13_checked : box28022_5_gram13.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box28022_5_gram13_run (by decide +kernel)

def box28022_5_gram9 : Tree 12 := .split 2 0xb493b083 1 11 (109368995362072) box28022_5_gram10 box28022_5_gram13
private theorem box28022_5_gram9_checked : box28022_5_gram9.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box28022_5_gram9_run box28022_5_gram9_left_eq box28022_5_gram9_right_eq box28022_5_gram10_checked box28022_5_gram13_checked

private def box28022_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram8_right.bind (run row28022Orientation.signs 32 0x321032a921a9a287a1b4a964a864a9b3a6918691a29192618261b45154a02160a140a9b8b398a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53))).map Grid.toRows)
private def box28022_5_gram14_run0 : Option (Grid 12) := box28022_5_gram14_run0Rows.map Grid.ofRows
private theorem box28022_5_gram14_run0_eq : (box28022_5_gram8_right.bind (run row28022Orientation.signs 32 0x321032a921a9a287a1b4a964a864a9b3a6918691a29192618261b45154a02160a140a9b8b398a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53)) = box28022_5_gram14_run0 := by decide +kernel

private def box28022_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28022_5_gram14_run0.bind (run row28022Orientation.signs 6 0x321032a921a9a287a1b4a964))).map Grid.toRows)
private def box28022_5_gram14_run32 : Option (Grid 12) := box28022_5_gram14_run32Rows.map Grid.ofRows
private theorem box28022_5_gram14_run32_eq : (box28022_5_gram14_run0.bind (run row28022Orientation.signs 6 0x321032a921a9a287a1b4a964)) = box28022_5_gram14_run32 := by decide +kernel

private theorem box28022_5_gram14_run : box28022_5_gram8_right.bind (run row28022Orientation.signs 38 0x321032a921a9a287a1b4a964a864a9b3a6918691a29192618261b45154a02160a140a9b8b398a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53) = box28022_5_gram14_run32 :=
  run_from_eq row28022Orientation.signs 32 6 0x321032a921a9a287a1b4a964a864a9b3a6918691a29192618261b45154a02160a140a9b8b398a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53 box28022_5_gram14_run0_eq (box28022_5_gram14_run32_eq)

def box28022_5_gram14 : Tree 12 := .close 38 0x321032a921a9a287a1b4a964a864a9b3a6918691a29192618261b45154a02160a140a9b8b398a0b461846084a964a8b398b3b083ba538691b45154a0a640b398a0b4b08498b3b093b483ba53
private theorem box28022_5_gram14_checked : box28022_5_gram14.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box28022_5_gram14_run (by decide +kernel)

def box28022_5_gram8 : Tree 12 := .split 2 0xb451b195 3 11 (-65738790323292) box28022_5_gram9 box28022_5_gram14
private theorem box28022_5_gram8_checked : box28022_5_gram8.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box28022_5_gram8_run box28022_5_gram8_left_eq box28022_5_gram8_right_eq box28022_5_gram9_checked box28022_5_gram14_checked

def box28022_5_gram6 : Tree 12 := .split 0 0x0 1 11 (81113506043146) box28022_5_gram7 box28022_5_gram8
private theorem box28022_5_gram6_checked : box28022_5_gram6.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box28022_5_gram6_run box28022_5_gram6_left_eq box28022_5_gram6_right_eq box28022_5_gram7_checked box28022_5_gram8_checked

def box28022_5_gram0 : Tree 12 := .split 10 0x609292612160634054a3a153a043869160918640 3 11 (-112494026408898) box28022_5_gram1 box28022_5_gram6
private theorem box28022_5_gram0_checked : box28022_5_gram0.checkToFrom row28022Orientation.signs (fun _ => false) box28022_5_start = true :=
  Tree.checkToFrom_split_eq box28022_5_gram0_run box28022_5_gram0_left_eq box28022_5_gram0_right_eq box28022_5_gram1_checked box28022_5_gram6_checked

def box28022_5 : CoherenceTree 12 := .box box28022_5_gram0

theorem box28022_5_checked : box28022_5.withAngles row28022Pattern row28022Orientation.signs row28022Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28022Pattern) (s := row28022Orientation.signs) (cuts := row28022Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box28022_5_gram0)
    box28022_5_start_eq box28022_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
