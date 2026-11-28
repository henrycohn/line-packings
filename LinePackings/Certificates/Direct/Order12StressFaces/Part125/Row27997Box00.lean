module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27997_0_start : Option (Grid 12) := box27997_0_startRows.map Grid.ofRows
private theorem box27997_0_start_eq : (some (angleStart row27997Pattern row27997Cuts (203787883138514, 204157319045446))) = box27997_0_start := by decide +kernel

private def box27997_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_start.bind (run row27997Orientation.signs 18 0x6184926186212190926121908291926121909261219092612160b1958691609186408230))).map Grid.toRows)
private def box27997_0_gram0_run0 : Option (Grid 12) := box27997_0_gram0_run0Rows.map Grid.ofRows
private theorem box27997_0_gram0_run0_eq : (box27997_0_start.bind (run row27997Orientation.signs 18 0x6184926186212190926121908291926121909261219092612160b1958691609186408230)) = box27997_0_gram0_run0 := by decide +kernel

private theorem box27997_0_gram0_run : box27997_0_start.bind (run row27997Orientation.signs 18 0x6184926186212190926121908291926121909261219092612160b1958691609186408230) = box27997_0_gram0_run0 :=
  box27997_0_gram0_run0_eq

private def box27997_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram0_run0 0 0 3 11 (-93699304471026) false).map Grid.toRows)
private def box27997_0_gram0_left : Option (Grid 12) := box27997_0_gram0_leftRows.map Grid.ofRows
private theorem box27997_0_gram0_left_eq : splitChild? row27997Orientation.signs box27997_0_gram0_run0 0 0 3 11 (-93699304471026) false = box27997_0_gram0_left := by decide +kernel

private def box27997_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram0_run0 0 0 3 11 (-93699304471026) true).map Grid.toRows)
private def box27997_0_gram0_right : Option (Grid 12) := box27997_0_gram0_rightRows.map Grid.ofRows
private theorem box27997_0_gram0_right_eq : splitChild? row27997Orientation.signs box27997_0_gram0_run0 0 0 3 11 (-93699304471026) true = box27997_0_gram0_right := by decide +kernel

private def box27997_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram0_left.bind (run row27997Orientation.signs 32 0xb2a8a273a1929861926121903210a9b86184a273986192618621219032106184926182618621219061849261862121906184a283926186212190321061849261826186212190a3b8b3986184ba5386919861926186212190))).map Grid.toRows)
private def box27997_0_gram1_run0 : Option (Grid 12) := box27997_0_gram1_run0Rows.map Grid.ofRows
private theorem box27997_0_gram1_run0_eq : (box27997_0_gram0_left.bind (run row27997Orientation.signs 32 0xb2a8a273a1929861926121903210a9b86184a273986192618621219032106184926182618621219061849261862121906184a283926186212190321061849261826186212190a3b8b3986184ba5386919861926186212190)) = box27997_0_gram1_run0 := by decide +kernel

private def box27997_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram1_run0.bind (run row27997Orientation.signs 12 0xb2a8a273a1929861926121903210a9b86184a27398619261))).map Grid.toRows)
private def box27997_0_gram1_run32 : Option (Grid 12) := box27997_0_gram1_run32Rows.map Grid.ofRows
private theorem box27997_0_gram1_run32_eq : (box27997_0_gram1_run0.bind (run row27997Orientation.signs 12 0xb2a8a273a1929861926121903210a9b86184a27398619261)) = box27997_0_gram1_run32 := by decide +kernel

private theorem box27997_0_gram1_run : box27997_0_gram0_left.bind (run row27997Orientation.signs 44 0xb2a8a273a1929861926121903210a9b86184a273986192618621219032106184926182618621219061849261862121906184a283926186212190321061849261826186212190a3b8b3986184ba5386919861926186212190) = box27997_0_gram1_run32 :=
  run_from_eq row27997Orientation.signs 32 12 0xb2a8a273a1929861926121903210a9b86184a273986192618621219032106184926182618621219061849261862121906184a283926186212190321061849261826186212190a3b8b3986184ba5386919861926186212190 box27997_0_gram1_run0_eq (box27997_0_gram1_run32_eq)

private def box27997_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram1_run32 0 0 1 11 (78032977473674) false).map Grid.toRows)
private def box27997_0_gram1_left : Option (Grid 12) := box27997_0_gram1_leftRows.map Grid.ofRows
private theorem box27997_0_gram1_left_eq : splitChild? row27997Orientation.signs box27997_0_gram1_run32 0 0 1 11 (78032977473674) false = box27997_0_gram1_left := by decide +kernel

private def box27997_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram1_run32 0 0 1 11 (78032977473674) true).map Grid.toRows)
private def box27997_0_gram1_right : Option (Grid 12) := box27997_0_gram1_rightRows.map Grid.ofRows
private theorem box27997_0_gram1_right_eq : splitChild? row27997Orientation.signs box27997_0_gram1_run32 0 0 1 11 (78032977473674) true = box27997_0_gram1_right := by decide +kernel

private def box27997_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram1_left.bind (run row27997Orientation.signs 2 0xb291b281))).map Grid.toRows)
private def box27997_0_gram2_run0 : Option (Grid 12) := box27997_0_gram2_run0Rows.map Grid.ofRows
private theorem box27997_0_gram2_run0_eq : (box27997_0_gram1_left.bind (run row27997Orientation.signs 2 0xb291b281)) = box27997_0_gram2_run0 := by decide +kernel

private theorem box27997_0_gram2_run : box27997_0_gram1_left.bind (run row27997Orientation.signs 2 0xb291b281) = box27997_0_gram2_run0 :=
  box27997_0_gram2_run0_eq

def box27997_0_gram2 : Tree 12 := .close 2 0xb291b281
private theorem box27997_0_gram2_checked : box27997_0_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_0_gram2_run (by decide +kernel)

private def box27997_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram1_right.bind (run row27997Orientation.signs 6 0x921021a9a9b8a1b5ba81ba51))).map Grid.toRows)
private def box27997_0_gram3_run0 : Option (Grid 12) := box27997_0_gram3_run0Rows.map Grid.ofRows
private theorem box27997_0_gram3_run0_eq : (box27997_0_gram1_right.bind (run row27997Orientation.signs 6 0x921021a9a9b8a1b5ba81ba51)) = box27997_0_gram3_run0 := by decide +kernel

private theorem box27997_0_gram3_run : box27997_0_gram1_right.bind (run row27997Orientation.signs 6 0x921021a9a9b8a1b5ba81ba51) = box27997_0_gram3_run0 :=
  box27997_0_gram3_run0_eq

def box27997_0_gram3 : Tree 12 := .close 6 0x921021a9a9b8a1b5ba81ba51
private theorem box27997_0_gram3_checked : box27997_0_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27997_0_gram3_run (by decide +kernel)

def box27997_0_gram1 : Tree 12 := .split 44 0xb2a8a273a1929861926121903210a9b86184a273986192618621219032106184926182618621219061849261862121906184a283926186212190321061849261826186212190a3b8b3986184ba5386919861926186212190 1 11 (78032977473674) box27997_0_gram2 box27997_0_gram3
private theorem box27997_0_gram1_checked : box27997_0_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_0_gram1_run box27997_0_gram1_left_eq box27997_0_gram1_right_eq box27997_0_gram2_checked box27997_0_gram3_checked

private def box27997_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram0_right.bind (run row27997Orientation.signs 22 0x9261826186212190764061848691609192618621219061849261862121906184926182618621b2902190b093))).map Grid.toRows)
private def box27997_0_gram4_run0 : Option (Grid 12) := box27997_0_gram4_run0Rows.map Grid.ofRows
private theorem box27997_0_gram4_run0_eq : (box27997_0_gram0_right.bind (run row27997Orientation.signs 22 0x9261826186212190764061848691609192618621219061849261862121906184926182618621b2902190b093)) = box27997_0_gram4_run0 := by decide +kernel

private theorem box27997_0_gram4_run : box27997_0_gram0_right.bind (run row27997Orientation.signs 22 0x9261826186212190764061848691609192618621219061849261862121906184926182618621b2902190b093) = box27997_0_gram4_run0 :=
  box27997_0_gram4_run0_eq

private def box27997_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram4_run0 0 0 1 11 (78032977473674) false).map Grid.toRows)
private def box27997_0_gram4_left : Option (Grid 12) := box27997_0_gram4_leftRows.map Grid.ofRows
private theorem box27997_0_gram4_left_eq : splitChild? row27997Orientation.signs box27997_0_gram4_run0 0 0 1 11 (78032977473674) false = box27997_0_gram4_left := by decide +kernel

private def box27997_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_0_gram4_run0 0 0 1 11 (78032977473674) true).map Grid.toRows)
private def box27997_0_gram4_right : Option (Grid 12) := box27997_0_gram4_rightRows.map Grid.ofRows
private theorem box27997_0_gram4_right_eq : splitChild? row27997Orientation.signs box27997_0_gram4_run0 0 0 1 11 (78032977473674) true = box27997_0_gram4_right := by decide +kernel

private def box27997_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram4_left.bind (run row27997Orientation.signs 2 0xb291b281))).map Grid.toRows)
private def box27997_0_gram5_run0 : Option (Grid 12) := box27997_0_gram5_run0Rows.map Grid.ofRows
private theorem box27997_0_gram5_run0_eq : (box27997_0_gram4_left.bind (run row27997Orientation.signs 2 0xb291b281)) = box27997_0_gram5_run0 := by decide +kernel

private theorem box27997_0_gram5_run : box27997_0_gram4_left.bind (run row27997Orientation.signs 2 0xb291b281) = box27997_0_gram5_run0 :=
  box27997_0_gram5_run0_eq

def box27997_0_gram5 : Tree 12 := .close 2 0xb291b281
private theorem box27997_0_gram5_checked : box27997_0_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box27997_0_gram5_run (by decide +kernel)

private def box27997_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_0_gram4_right.bind (run row27997Orientation.signs 19 0xa186a1b5a6b1b691ba61ba51a621a186b195a692a67295b1b691a291a9b8a1b5b19595b1ba81))).map Grid.toRows)
private def box27997_0_gram6_run0 : Option (Grid 12) := box27997_0_gram6_run0Rows.map Grid.ofRows
private theorem box27997_0_gram6_run0_eq : (box27997_0_gram4_right.bind (run row27997Orientation.signs 19 0xa186a1b5a6b1b691ba61ba51a621a186b195a692a67295b1b691a291a9b8a1b5b19595b1ba81)) = box27997_0_gram6_run0 := by decide +kernel

private theorem box27997_0_gram6_run : box27997_0_gram4_right.bind (run row27997Orientation.signs 19 0xa186a1b5a6b1b691ba61ba51a621a186b195a692a67295b1b691a291a9b8a1b5b19595b1ba81) = box27997_0_gram6_run0 :=
  box27997_0_gram6_run0_eq

def box27997_0_gram6 : Tree 12 := .close 19 0xa186a1b5a6b1b691ba61ba51a621a186b195a692a67295b1b691a291a9b8a1b5b19595b1ba81
private theorem box27997_0_gram6_checked : box27997_0_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box27997_0_gram6_run (by decide +kernel)

def box27997_0_gram4 : Tree 12 := .split 22 0x9261826186212190764061848691609192618621219061849261862121906184926182618621b2902190b093 1 11 (78032977473674) box27997_0_gram5 box27997_0_gram6
private theorem box27997_0_gram4_checked : box27997_0_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_0_gram4_run box27997_0_gram4_left_eq box27997_0_gram4_right_eq box27997_0_gram5_checked box27997_0_gram6_checked

def box27997_0_gram0 : Tree 12 := .split 18 0x6184926186212190926121908291926121909261219092612160b1958691609186408230 3 11 (-93699304471026) box27997_0_gram1 box27997_0_gram4
private theorem box27997_0_gram0_checked : box27997_0_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_0_start = true :=
  Tree.checkToFrom_split_eq box27997_0_gram0_run box27997_0_gram0_left_eq box27997_0_gram0_right_eq box27997_0_gram1_checked box27997_0_gram4_checked

def box27997_0 : CoherenceTree 12 := .box box27997_0_gram0

theorem box27997_0_checked : box27997_0.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27997_0_gram0)
    box27997_0_start_eq box27997_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
