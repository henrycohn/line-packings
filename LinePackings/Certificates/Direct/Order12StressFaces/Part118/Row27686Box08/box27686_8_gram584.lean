module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram583_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_8_gram584_run0 : Option (Grid 12) := box27686_8_gram584_run0Rows.map Grid.ofRows
private theorem box27686_8_gram584_run0_eq : (box27686_8_gram583_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_8_gram584_run0 := by decide +kernel

private theorem box27686_8_gram584_run : box27686_8_gram583_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_8_gram584_run0 :=
  box27686_8_gram584_run0_eq

private def box27686_8_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram584_run0 0 0 1 10 (88234466724835) false).map Grid.toRows)
private def box27686_8_gram584_left : Option (Grid 12) := box27686_8_gram584_leftRows.map Grid.ofRows
private theorem box27686_8_gram584_left_eq : splitChild? row27686Orientation.signs box27686_8_gram584_run0 0 0 1 10 (88234466724835) false = box27686_8_gram584_left := by decide +kernel

private def box27686_8_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram584_run0 0 0 1 10 (88234466724835) true).map Grid.toRows)
private def box27686_8_gram584_right : Option (Grid 12) := box27686_8_gram584_rightRows.map Grid.ofRows
private theorem box27686_8_gram584_right_eq : splitChild? row27686Orientation.signs box27686_8_gram584_run0 0 0 1 10 (88234466724835) true = box27686_8_gram584_right := by decide +kernel

private def box27686_8_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram584_left.bind (run row27686Orientation.signs 32 0x71949784917387a19781987184718741849071849174819397839173807387a184a1a48140818490981091748193978398719731918091749783983084a7807387a1a471))).map Grid.toRows)
private def box27686_8_gram585_run0 : Option (Grid 12) := box27686_8_gram585_run0Rows.map Grid.ofRows
private theorem box27686_8_gram585_run0_eq : (box27686_8_gram584_left.bind (run row27686Orientation.signs 32 0x71949784917387a19781987184718741849071849174819397839173807387a184a1a48140818490981091748193978398719731918091749783983084a7807387a1a471)) = box27686_8_gram585_run0 := by decide +kernel

private def box27686_8_gram585_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram585_run0.bind (run row27686Orientation.signs 2 0x71949784))).map Grid.toRows)
private def box27686_8_gram585_run32 : Option (Grid 12) := box27686_8_gram585_run32Rows.map Grid.ofRows
private theorem box27686_8_gram585_run32_eq : (box27686_8_gram585_run0.bind (run row27686Orientation.signs 2 0x71949784)) = box27686_8_gram585_run32 := by decide +kernel

private theorem box27686_8_gram585_run : box27686_8_gram584_left.bind (run row27686Orientation.signs 34 0x71949784917387a19781987184718741849071849174819397839173807387a184a1a48140818490981091748193978398719731918091749783983084a7807387a1a471) = box27686_8_gram585_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x71949784917387a19781987184718741849071849174819397839173807387a184a1a48140818490981091748193978398719731918091749783983084a7807387a1a471 box27686_8_gram585_run0_eq (box27686_8_gram585_run32_eq)

def box27686_8_gram585 : Tree 12 := .close 34 0x71949784917387a19781987184718741849071849174819397839173807387a184a1a48140818490981091748193978398719731918091749783983084a7807387a1a471
private theorem box27686_8_gram585_checked : box27686_8_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram584_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram585_run (by decide +kernel)

private def box27686_8_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram584_right.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a471a371))).map Grid.toRows)
private def box27686_8_gram586_run0 : Option (Grid 12) := box27686_8_gram586_run0Rows.map Grid.ofRows
private theorem box27686_8_gram586_run0_eq : (box27686_8_gram584_right.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a471a371)) = box27686_8_gram586_run0 := by decide +kernel

private theorem box27686_8_gram586_run : box27686_8_gram584_right.bind (run row27686Orientation.signs 10 0x849340319830807387a1437143a787a3a471a371) = box27686_8_gram586_run0 :=
  box27686_8_gram586_run0_eq

private def box27686_8_gram586_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram586_run0 0 0 3 7 (72908962913483) false).map Grid.toRows)
private def box27686_8_gram586_left : Option (Grid 12) := box27686_8_gram586_leftRows.map Grid.ofRows
private theorem box27686_8_gram586_left_eq : splitChild? row27686Orientation.signs box27686_8_gram586_run0 0 0 3 7 (72908962913483) false = box27686_8_gram586_left := by decide +kernel

private def box27686_8_gram586_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram586_run0 0 0 3 7 (72908962913483) true).map Grid.toRows)
private def box27686_8_gram586_right : Option (Grid 12) := box27686_8_gram586_rightRows.map Grid.ofRows
private theorem box27686_8_gram586_right_eq : splitChild? row27686Orientation.signs box27686_8_gram586_run0 0 0 3 7 (72908962913483) true = box27686_8_gram586_right := by decide +kernel

private def box27686_8_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram586_left.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b1938193917375a19810b39891749783807387a181939173809184909810b794917497838473807387a190318193917398109174978398408473807343717031))).map Grid.toRows)
private def box27686_8_gram587_run0 : Option (Grid 12) := box27686_8_gram587_run0Rows.map Grid.ofRows
private theorem box27686_8_gram587_run0_eq : (box27686_8_gram586_left.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b1938193917375a19810b39891749783807387a181939173809184909810b794917497838473807387a190318193917398109174978398408473807343717031)) = box27686_8_gram587_run0 := by decide +kernel

private def box27686_8_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram587_run0.bind (run row27686Orientation.signs 15 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184))).map Grid.toRows)
private def box27686_8_gram587_run32 : Option (Grid 12) := box27686_8_gram587_run32Rows.map Grid.ofRows
private theorem box27686_8_gram587_run32_eq : (box27686_8_gram587_run0.bind (run row27686Orientation.signs 15 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184)) = box27686_8_gram587_run32 := by decide +kernel

private theorem box27686_8_gram587_run : box27686_8_gram586_left.bind (run row27686Orientation.signs 47 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b1938193917375a19810b39891749783807387a181939173809184909810b794917497838473807387a190318193917398109174978398408473807343717031) = box27686_8_gram587_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b1938193917375a19810b39891749783807387a181939173809184909810b794917497838473807387a190318193917398109174978398408473807343717031 box27686_8_gram587_run0_eq (box27686_8_gram587_run32_eq)

def box27686_8_gram587 : Tree 12 := .close 47 0x52b6b573b273527375a1b7815371874184903270b398b19871947094b184b1938193917375a19810b39891749783807387a181939173809184909810b794917497838473807387a190318193917398109174978398408473807343717031
private theorem box27686_8_gram587_checked : box27686_8_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram586_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram587_run (by decide +kernel)

private def box27686_8_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram586_right.bind (run row27686Orientation.signs 32 0x8174817387a1849098407194819397839173807387a1809140819871847187419731903184909810917481939783807387a1987197319031819391739810917497839840847380737031))).map Grid.toRows)
private def box27686_8_gram588_run0 : Option (Grid 12) := box27686_8_gram588_run0Rows.map Grid.ofRows
private theorem box27686_8_gram588_run0_eq : (box27686_8_gram586_right.bind (run row27686Orientation.signs 32 0x8174817387a1849098407194819397839173807387a1809140819871847187419731903184909810917481939783807387a1987197319031819391739810917497839840847380737031)) = box27686_8_gram588_run0 := by decide +kernel

private def box27686_8_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram588_run0.bind (run row27686Orientation.signs 5 0x8174817387a184909840))).map Grid.toRows)
private def box27686_8_gram588_run32 : Option (Grid 12) := box27686_8_gram588_run32Rows.map Grid.ofRows
private theorem box27686_8_gram588_run32_eq : (box27686_8_gram588_run0.bind (run row27686Orientation.signs 5 0x8174817387a184909840)) = box27686_8_gram588_run32 := by decide +kernel

private theorem box27686_8_gram588_run : box27686_8_gram586_right.bind (run row27686Orientation.signs 37 0x8174817387a1849098407194819397839173807387a1809140819871847187419731903184909810917481939783807387a1987197319031819391739810917497839840847380737031) = box27686_8_gram588_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8174817387a1849098407194819397839173807387a1809140819871847187419731903184909810917481939783807387a1987197319031819391739810917497839840847380737031 box27686_8_gram588_run0_eq (box27686_8_gram588_run32_eq)

def box27686_8_gram588 : Tree 12 := .close 37 0x8174817387a1849098407194819397839173807387a1809140819871847187419731903184909810917481939783807387a1987197319031819391739810917497839840847380737031
private theorem box27686_8_gram588_checked : box27686_8_gram588.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram586_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram588_run (by decide +kernel)

def box27686_8_gram586 : Tree 12 := .split 10 0x849340319830807387a1437143a787a3a471a371 3 7 (72908962913483) box27686_8_gram587 box27686_8_gram588
private theorem box27686_8_gram586_checked : box27686_8_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram584_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram586_run box27686_8_gram586_left_eq box27686_8_gram586_right_eq box27686_8_gram587_checked box27686_8_gram588_checked

def box27686_8_gram584 : Tree 12 := .split 1 0x7031 1 10 (88234466724835) box27686_8_gram585 box27686_8_gram586
theorem box27686_8_gram584_checked : box27686_8_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram583_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram584_run box27686_8_gram584_left_eq box27686_8_gram584_right_eq box27686_8_gram585_checked box27686_8_gram586_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
