module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27810Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27810 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27810_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27810Pattern row27810Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27810_7_start : Option (Grid 12) := box27810_7_startRows.map Grid.ofRows
private theorem box27810_7_start_eq : (some (angleStart row27810Pattern row27810Cuts (208221114021707, 208590549928640))) = box27810_7_start := by decide +kernel

private def box27810_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_start.bind (run row27810Orientation.signs 8 0x7031739587a153717395715484a173a1))).map Grid.toRows)
private def box27810_7_gram0_run0 : Option (Grid 12) := box27810_7_gram0_run0Rows.map Grid.ofRows
private theorem box27810_7_gram0_run0_eq : (box27810_7_start.bind (run row27810Orientation.signs 8 0x7031739587a153717395715484a173a1)) = box27810_7_gram0_run0 := by decide +kernel

private theorem box27810_7_gram0_run : box27810_7_start.bind (run row27810Orientation.signs 8 0x7031739587a153717395715484a173a1) = box27810_7_gram0_run0 :=
  box27810_7_gram0_run0_eq

private def box27810_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram0_run0 0 0 0 7 (138054564645253) false).map Grid.toRows)
private def box27810_7_gram0_left : Option (Grid 12) := box27810_7_gram0_leftRows.map Grid.ofRows
private theorem box27810_7_gram0_left_eq : splitChild? row27810Orientation.signs box27810_7_gram0_run0 0 0 0 7 (138054564645253) false = box27810_7_gram0_left := by decide +kernel

private def box27810_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram0_run0 0 0 0 7 (138054564645253) true).map Grid.toRows)
private def box27810_7_gram0_right : Option (Grid 12) := box27810_7_gram0_rightRows.map Grid.ofRows
private theorem box27810_7_gram0_right_eq : splitChild? row27810Orientation.signs box27810_7_gram0_run0 0 0 0 7 (138054564645253) true = box27810_7_gram0_right := by decide +kernel

private def box27810_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574975370325371703132707310))).map Grid.toRows)
private def box27810_7_gram1_run0 : Option (Grid 12) := box27810_7_gram1_run0Rows.map Grid.ofRows
private theorem box27810_7_gram1_run0_eq : (box27810_7_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574975370325371703132707310)) = box27810_7_gram1_run0 := by decide +kernel

private theorem box27810_7_gram1_run : box27810_7_gram0_left.bind (run row27810Orientation.signs 9 0x731073959574975370325371703132707310) = box27810_7_gram1_run0 :=
  box27810_7_gram1_run0_eq

def box27810_7_gram1 : Tree 12 := .close 9 0x731073959574975370325371703132707310
private theorem box27810_7_gram1_checked : box27810_7_gram1.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27810_7_gram1_run (by decide +kernel)

private def box27810_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram0_right.bind (run row27810Orientation.signs 29 0x8193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a18193987487a184a15371819370949874407197317320))).map Grid.toRows)
private def box27810_7_gram2_run0 : Option (Grid 12) := box27810_7_gram2_run0Rows.map Grid.ofRows
private theorem box27810_7_gram2_run0_eq : (box27810_7_gram0_right.bind (run row27810Orientation.signs 29 0x8193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a18193987487a184a15371819370949874407197317320)) = box27810_7_gram2_run0 := by decide +kernel

private theorem box27810_7_gram2_run : box27810_7_gram0_right.bind (run row27810Orientation.signs 29 0x8193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a18193987487a184a15371819370949874407197317320) = box27810_7_gram2_run0 :=
  box27810_7_gram2_run0_eq

private def box27810_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram2_run0 0 0 0 7 (159004845213371) false).map Grid.toRows)
private def box27810_7_gram2_left : Option (Grid 12) := box27810_7_gram2_leftRows.map Grid.ofRows
private theorem box27810_7_gram2_left_eq : splitChild? row27810Orientation.signs box27810_7_gram2_run0 0 0 0 7 (159004845213371) false = box27810_7_gram2_left := by decide +kernel

private def box27810_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram2_run0 0 0 0 7 (159004845213371) true).map Grid.toRows)
private def box27810_7_gram2_right : Option (Grid 12) := box27810_7_gram2_rightRows.map Grid.ofRows
private theorem box27810_7_gram2_right_eq : splitChild? row27810Orientation.signs box27810_7_gram2_run0 0 0 0 7 (159004845213371) true = box27810_7_gram2_right := by decide +kernel

private theorem box27810_7_gram3_run : box27810_7_gram2_left.bind (run row27810Orientation.signs 0 0x0) = box27810_7_gram2_left :=
  run_from_zero row27810Orientation.signs 0 box27810_7_gram2_left

private def box27810_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram2_left 0 0 0 7 (148529704929312) false).map Grid.toRows)
private def box27810_7_gram3_left : Option (Grid 12) := box27810_7_gram3_leftRows.map Grid.ofRows
private theorem box27810_7_gram3_left_eq : splitChild? row27810Orientation.signs box27810_7_gram2_left 0 0 0 7 (148529704929312) false = box27810_7_gram3_left := by decide +kernel

private def box27810_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram2_left 0 0 0 7 (148529704929312) true).map Grid.toRows)
private def box27810_7_gram3_right : Option (Grid 12) := box27810_7_gram3_rightRows.map Grid.ofRows
private theorem box27810_7_gram3_right_eq : splitChild? row27810Orientation.signs box27810_7_gram2_left 0 0 0 7 (148529704929312) true = box27810_7_gram3_right := by decide +kernel

private def box27810_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram3_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_7_gram4_run0 : Option (Grid 12) := box27810_7_gram4_run0Rows.map Grid.ofRows
private theorem box27810_7_gram4_run0_eq : (box27810_7_gram3_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_7_gram4_run0 := by decide +kernel

private theorem box27810_7_gram4_run : box27810_7_gram3_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_7_gram4_run0 :=
  box27810_7_gram4_run0_eq

def box27810_7_gram4 : Tree 12 := .close 1 0x7310
private theorem box27810_7_gram4_checked : box27810_7_gram4.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27810_7_gram4_run (by decide +kernel)

private def box27810_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram3_right.bind (run row27810Orientation.signs 11 0x81939874807387a184a181939874607287a197317320))).map Grid.toRows)
private def box27810_7_gram5_run0 : Option (Grid 12) := box27810_7_gram5_run0Rows.map Grid.ofRows
private theorem box27810_7_gram5_run0_eq : (box27810_7_gram3_right.bind (run row27810Orientation.signs 11 0x81939874807387a184a181939874607287a197317320)) = box27810_7_gram5_run0 := by decide +kernel

private theorem box27810_7_gram5_run : box27810_7_gram3_right.bind (run row27810Orientation.signs 11 0x81939874807387a184a181939874607287a197317320) = box27810_7_gram5_run0 :=
  box27810_7_gram5_run0_eq

private def box27810_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram5_run0 0 0 0 7 (153767275071341) false).map Grid.toRows)
private def box27810_7_gram5_left : Option (Grid 12) := box27810_7_gram5_leftRows.map Grid.ofRows
private theorem box27810_7_gram5_left_eq : splitChild? row27810Orientation.signs box27810_7_gram5_run0 0 0 0 7 (153767275071341) false = box27810_7_gram5_left := by decide +kernel

private def box27810_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27810Orientation.signs box27810_7_gram5_run0 0 0 0 7 (153767275071341) true).map Grid.toRows)
private def box27810_7_gram5_right : Option (Grid 12) := box27810_7_gram5_rightRows.map Grid.ofRows
private theorem box27810_7_gram5_right_eq : splitChild? row27810Orientation.signs box27810_7_gram5_run0 0 0 0 7 (153767275071341) true = box27810_7_gram5_right := by decide +kernel

private def box27810_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram5_left.bind (run row27810Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27810_7_gram6_run0 : Option (Grid 12) := box27810_7_gram6_run0Rows.map Grid.ofRows
private theorem box27810_7_gram6_run0_eq : (box27810_7_gram5_left.bind (run row27810Orientation.signs 1 0x7310)) = box27810_7_gram6_run0 := by decide +kernel

private theorem box27810_7_gram6_run : box27810_7_gram5_left.bind (run row27810Orientation.signs 1 0x7310) = box27810_7_gram6_run0 :=
  box27810_7_gram6_run0_eq

def box27810_7_gram6 : Tree 12 := .close 1 0x7310
private theorem box27810_7_gram6_checked : box27810_7_gram6.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box27810_7_gram6_run (by decide +kernel)

private def box27810_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram5_right.bind (run row27810Orientation.signs 32 0x806480736072864086b996b873957685608498749574807387a185a184a185719640864086b996b86084987481938073975353719640864073956084987480739753607287a184a15371407186407320))).map Grid.toRows)
private def box27810_7_gram7_run0 : Option (Grid 12) := box27810_7_gram7_run0Rows.map Grid.ofRows
private theorem box27810_7_gram7_run0_eq : (box27810_7_gram5_right.bind (run row27810Orientation.signs 32 0x806480736072864086b996b873957685608498749574807387a185a184a185719640864086b996b86084987481938073975353719640864073956084987480739753607287a184a15371407186407320)) = box27810_7_gram7_run0 := by decide +kernel

private def box27810_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram7_run0.bind (run row27810Orientation.signs 8 0x806480736072864086b996b873957685))).map Grid.toRows)
private def box27810_7_gram7_run32 : Option (Grid 12) := box27810_7_gram7_run32Rows.map Grid.ofRows
private theorem box27810_7_gram7_run32_eq : (box27810_7_gram7_run0.bind (run row27810Orientation.signs 8 0x806480736072864086b996b873957685)) = box27810_7_gram7_run32 := by decide +kernel

private theorem box27810_7_gram7_run : box27810_7_gram5_right.bind (run row27810Orientation.signs 40 0x806480736072864086b996b873957685608498749574807387a185a184a185719640864086b996b86084987481938073975353719640864073956084987480739753607287a184a15371407186407320) = box27810_7_gram7_run32 :=
  run_from_eq row27810Orientation.signs 32 8 0x806480736072864086b996b873957685608498749574807387a185a184a185719640864086b996b86084987481938073975353719640864073956084987480739753607287a184a15371407186407320 box27810_7_gram7_run0_eq (box27810_7_gram7_run32_eq)

def box27810_7_gram7 : Tree 12 := .close 40 0x806480736072864086b996b873957685608498749574807387a185a184a185719640864086b996b86084987481938073975353719640864073956084987480739753607287a184a15371407186407320
private theorem box27810_7_gram7_checked : box27810_7_gram7.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27810_7_gram7_run (by decide +kernel)

def box27810_7_gram5 : Tree 12 := .split 11 0x81939874807387a184a181939874607287a197317320 0 7 (153767275071341) box27810_7_gram6 box27810_7_gram7
private theorem box27810_7_gram5_checked : box27810_7_gram5.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27810_7_gram5_run box27810_7_gram5_left_eq box27810_7_gram5_right_eq box27810_7_gram6_checked box27810_7_gram7_checked

def box27810_7_gram3 : Tree 12 := .split 0 0x0 0 7 (148529704929312) box27810_7_gram4 box27810_7_gram5
private theorem box27810_7_gram3_checked : box27810_7_gram3.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27810_7_gram3_run box27810_7_gram3_left_eq box27810_7_gram3_right_eq box27810_7_gram4_checked box27810_7_gram5_checked

private def box27810_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram2_right.bind (run row27810Orientation.signs 32 0x706276856084864086b996b898748073975387a185a184a1857153719640864086b996b87395608498749574819380739753905360727642537196408640739542756084987495745074527380739753607287a184a15371407132707320))).map Grid.toRows)
private def box27810_7_gram8_run0 : Option (Grid 12) := box27810_7_gram8_run0Rows.map Grid.ofRows
private theorem box27810_7_gram8_run0_eq : (box27810_7_gram2_right.bind (run row27810Orientation.signs 32 0x706276856084864086b996b898748073975387a185a184a1857153719640864086b996b87395608498749574819380739753905360727642537196408640739542756084987495745074527380739753607287a184a15371407132707320)) = box27810_7_gram8_run0 := by decide +kernel

private def box27810_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27810_7_gram8_run0.bind (run row27810Orientation.signs 15 0x706276856084864086b996b898748073975387a185a184a1857153719640))).map Grid.toRows)
private def box27810_7_gram8_run32 : Option (Grid 12) := box27810_7_gram8_run32Rows.map Grid.ofRows
private theorem box27810_7_gram8_run32_eq : (box27810_7_gram8_run0.bind (run row27810Orientation.signs 15 0x706276856084864086b996b898748073975387a185a184a1857153719640)) = box27810_7_gram8_run32 := by decide +kernel

private theorem box27810_7_gram8_run : box27810_7_gram2_right.bind (run row27810Orientation.signs 47 0x706276856084864086b996b898748073975387a185a184a1857153719640864086b996b87395608498749574819380739753905360727642537196408640739542756084987495745074527380739753607287a184a15371407132707320) = box27810_7_gram8_run32 :=
  run_from_eq row27810Orientation.signs 32 15 0x706276856084864086b996b898748073975387a185a184a1857153719640864086b996b87395608498749574819380739753905360727642537196408640739542756084987495745074527380739753607287a184a15371407132707320 box27810_7_gram8_run0_eq (box27810_7_gram8_run32_eq)

def box27810_7_gram8 : Tree 12 := .close 47 0x706276856084864086b996b898748073975387a185a184a1857153719640864086b996b87395608498749574819380739753905360727642537196408640739542756084987495745074527380739753607287a184a15371407132707320
private theorem box27810_7_gram8_checked : box27810_7_gram8.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box27810_7_gram8_run (by decide +kernel)

def box27810_7_gram2 : Tree 12 := .split 29 0x8193987487a184a18193987487a184a18193987487a184a1819373959874764287a184a18193987487a184a15371819370949874407197317320 0 7 (159004845213371) box27810_7_gram3 box27810_7_gram8
private theorem box27810_7_gram2_checked : box27810_7_gram2.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27810_7_gram2_run box27810_7_gram2_left_eq box27810_7_gram2_right_eq box27810_7_gram3_checked box27810_7_gram8_checked

def box27810_7_gram0 : Tree 12 := .split 8 0x7031739587a153717395715484a173a1 0 7 (138054564645253) box27810_7_gram1 box27810_7_gram2
private theorem box27810_7_gram0_checked : box27810_7_gram0.checkToFrom row27810Orientation.signs (fun _ => false) box27810_7_start = true :=
  Tree.checkToFrom_split_eq box27810_7_gram0_run box27810_7_gram0_left_eq box27810_7_gram0_right_eq box27810_7_gram1_checked box27810_7_gram2_checked

def box27810_7 : CoherenceTree 12 := .box box27810_7_gram0

theorem box27810_7_checked : box27810_7.withAngles row27810Pattern row27810Orientation.signs row27810Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27810Pattern) (s := row27810Orientation.signs) (cuts := row27810Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27810_7_gram0)
    box27810_7_start_eq box27810_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
