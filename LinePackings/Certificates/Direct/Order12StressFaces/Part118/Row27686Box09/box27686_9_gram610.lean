module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box09.Bounds

/-! # Gram checks for row 27686 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_9_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram609_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_9_gram610_run0 : Option (Grid 12) := box27686_9_gram610_run0Rows.map Grid.ofRows
private theorem box27686_9_gram610_run0_eq : (box27686_9_gram609_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_9_gram610_run0 := by decide +kernel

private theorem box27686_9_gram610_run : box27686_9_gram609_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_9_gram610_run0 :=
  box27686_9_gram610_run0_eq

private def box27686_9_gram610_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram610_run0 0 0 1 10 (88640651402743) false).map Grid.toRows)
private def box27686_9_gram610_left : Option (Grid 12) := box27686_9_gram610_leftRows.map Grid.ofRows
private theorem box27686_9_gram610_left_eq : splitChild? row27686Orientation.signs box27686_9_gram610_run0 0 0 1 10 (88640651402743) false = box27686_9_gram610_left := by decide +kernel

private def box27686_9_gram610_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram610_run0 0 0 1 10 (88640651402743) true).map Grid.toRows)
private def box27686_9_gram610_right : Option (Grid 12) := box27686_9_gram610_rightRows.map Grid.ofRows
private theorem box27686_9_gram610_right_eq : splitChild? row27686Orientation.signs box27686_9_gram610_run0 0 0 1 10 (88640651402743) true = box27686_9_gram610_right := by decide +kernel

private def box27686_9_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram610_left.bind (run row27686Orientation.signs 32 0x8197917497839173817387a187419731849071849174819397839173807387a184a1a48140819871973190319174819397839173987197318490918091749783983084a7807387a1a471))).map Grid.toRows)
private def box27686_9_gram611_run0 : Option (Grid 12) := box27686_9_gram611_run0Rows.map Grid.ofRows
private theorem box27686_9_gram611_run0_eq : (box27686_9_gram610_left.bind (run row27686Orientation.signs 32 0x8197917497839173817387a187419731849071849174819397839173807387a184a1a48140819871973190319174819397839173987197318490918091749783983084a7807387a1a471)) = box27686_9_gram611_run0 := by decide +kernel

private def box27686_9_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram611_run0.bind (run row27686Orientation.signs 5 0x81979174978391738173))).map Grid.toRows)
private def box27686_9_gram611_run32 : Option (Grid 12) := box27686_9_gram611_run32Rows.map Grid.ofRows
private theorem box27686_9_gram611_run32_eq : (box27686_9_gram611_run0.bind (run row27686Orientation.signs 5 0x81979174978391738173)) = box27686_9_gram611_run32 := by decide +kernel

private theorem box27686_9_gram611_run : box27686_9_gram610_left.bind (run row27686Orientation.signs 37 0x8197917497839173817387a187419731849071849174819397839173807387a184a1a48140819871973190319174819397839173987197318490918091749783983084a7807387a1a471) = box27686_9_gram611_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8197917497839173817387a187419731849071849174819397839173807387a184a1a48140819871973190319174819397839173987197318490918091749783983084a7807387a1a471 box27686_9_gram611_run0_eq (box27686_9_gram611_run32_eq)

def box27686_9_gram611 : Tree 12 := .close 37 0x8197917497839173817387a187419731849071849174819397839173807387a184a1a48140819871973190319174819397839173987197318490918091749783983084a7807387a1a471
private theorem box27686_9_gram611_checked : box27686_9_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram610_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram611_run (by decide +kernel)

private def box27686_9_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram610_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_9_gram612_run0 : Option (Grid 12) := box27686_9_gram612_run0Rows.map Grid.ofRows
private theorem box27686_9_gram612_run0_eq : (box27686_9_gram610_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_9_gram612_run0 := by decide +kernel

private theorem box27686_9_gram612_run : box27686_9_gram610_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_9_gram612_run0 :=
  box27686_9_gram612_run0_eq

private def box27686_9_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram612_run0 0 0 3 7 (73244783899034) false).map Grid.toRows)
private def box27686_9_gram612_left : Option (Grid 12) := box27686_9_gram612_leftRows.map Grid.ofRows
private theorem box27686_9_gram612_left_eq : splitChild? row27686Orientation.signs box27686_9_gram612_run0 0 0 3 7 (73244783899034) false = box27686_9_gram612_left := by decide +kernel

private def box27686_9_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_9_gram612_run0 0 0 3 7 (73244783899034) true).map Grid.toRows)
private def box27686_9_gram612_right : Option (Grid 12) := box27686_9_gram612_rightRows.map Grid.ofRows
private theorem box27686_9_gram612_right_eq : splitChild? row27686Orientation.signs box27686_9_gram612_run0 0 0 3 7 (73244783899034) true = box27686_9_gram612_right := by decide +kernel

private def box27686_9_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram612_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741903184909810b794917497838473807387a1819391739031981091749783807387a1819391739810917497839840849098408473807387a1403187a343717031))).map Grid.toRows)
private def box27686_9_gram613_run0 : Option (Grid 12) := box27686_9_gram613_run0Rows.map Grid.ofRows
private theorem box27686_9_gram613_run0_eq : (box27686_9_gram612_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741903184909810b794917497838473807387a1819391739031981091749783807387a1819391739810917497839840849098408473807387a1403187a343717031)) = box27686_9_gram613_run0 := by decide +kernel

private def box27686_9_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram613_run0.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741))).map Grid.toRows)
private def box27686_9_gram613_run32 : Option (Grid 12) := box27686_9_gram613_run32Rows.map Grid.ofRows
private theorem box27686_9_gram613_run32_eq : (box27686_9_gram613_run0.bind (run row27686Orientation.signs 28 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741)) = box27686_9_gram613_run32 := by decide +kernel

private theorem box27686_9_gram613_run : box27686_9_gram612_left.bind (run row27686Orientation.signs 60 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741903184909810b794917497838473807387a1819391739031981091749783807387a1819391739810917497839840849098408473807387a1403187a343717031) = box27686_9_gram613_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741903184909810b794917497838473807387a1819391739031981091749783807387a1819391739810917497839840849098408473807387a1403187a343717031 box27686_9_gram613_run0_eq (box27686_9_gram613_run32_eq)

def box27686_9_gram613 : Tree 12 := .close 60 0x52b6b573b2735273b7815371874184903270b398b1987184917481939783b18387a175a19840b39871947094b18481939173408184718741903184909810b794917497838473807387a1819391739031981091749783807387a1819391739810917497839840849098408473807387a1403187a343717031
private theorem box27686_9_gram613_checked : box27686_9_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram612_left = true :=
  Tree.checkToFrom_close_eq box27686_9_gram613_run (by decide +kernel)

private def box27686_9_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram612_right.bind (run row27686Orientation.signs 32 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a0849098109174819397839173807387a1a081987197319031917481939783917398409174978384a0849098408473807387a1a051403187a38493a0735073a37143717031))).map Grid.toRows)
private def box27686_9_gram614_run0 : Option (Grid 12) := box27686_9_gram614_run0Rows.map Grid.ofRows
private theorem box27686_9_gram614_run0_eq : (box27686_9_gram612_right.bind (run row27686Orientation.signs 32 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a0849098109174819397839173807387a1a081987197319031917481939783917398409174978384a0849098408473807387a1a051403187a38493a0735073a37143717031)) = box27686_9_gram614_run0 := by decide +kernel

private def box27686_9_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_9_gram614_run0.bind (run row27686Orientation.signs 30 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a084909810))).map Grid.toRows)
private def box27686_9_gram614_run32 : Option (Grid 12) := box27686_9_gram614_run32Rows.map Grid.ofRows
private theorem box27686_9_gram614_run32_eq : (box27686_9_gram614_run0.bind (run row27686Orientation.signs 30 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a084909810)) = box27686_9_gram614_run32 := by decide +kernel

private theorem box27686_9_gram614_run : box27686_9_gram612_right.bind (run row27686Orientation.signs 62 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a0849098109174819397839173807387a1a081987197319031917481939783917398409174978384a0849098408473807387a1a051403187a38493a0735073a37143717031) = box27686_9_gram614_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a0849098109174819397839173807387a1a081987197319031917481939783917398409174978384a0849098408473807387a1a051403187a38493a0735073a37143717031 box27686_9_gram614_run0_eq (box27686_9_gram614_run32_eq)

def box27686_9_gram614 : Tree 12 := .close 62 0xa871874184909840718481748173807387a1408184719031803170318490984071949174819397839173807387a1408184718741903184a0849098109174819397839173807387a1a081987197319031917481939783917398409174978384a0849098408473807387a1a051403187a38493a0735073a37143717031
private theorem box27686_9_gram614_checked : box27686_9_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram612_right = true :=
  Tree.checkToFrom_close_eq box27686_9_gram614_run (by decide +kernel)

def box27686_9_gram612 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (73244783899034) box27686_9_gram613 box27686_9_gram614
private theorem box27686_9_gram612_checked : box27686_9_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram610_right = true :=
  Tree.checkToFrom_split_eq box27686_9_gram612_run box27686_9_gram612_left_eq box27686_9_gram612_right_eq box27686_9_gram613_checked box27686_9_gram614_checked

def box27686_9_gram610 : Tree 12 := .split 2 0x84717031 1 10 (88640651402743) box27686_9_gram611 box27686_9_gram612
theorem box27686_9_gram610_checked : box27686_9_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_9_gram609_left = true :=
  Tree.checkToFrom_split_eq box27686_9_gram610_run box27686_9_gram610_left_eq box27686_9_gram610_right_eq box27686_9_gram611_checked box27686_9_gram612_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
