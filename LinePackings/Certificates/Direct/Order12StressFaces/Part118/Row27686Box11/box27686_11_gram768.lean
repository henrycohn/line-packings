module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_11_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram767_left.bind (run row27686Orientation.signs 5 0x4375a974a47154717031))).map Grid.toRows)
private def box27686_11_gram768_run0 : Option (Grid 12) := box27686_11_gram768_run0Rows.map Grid.ofRows
private theorem box27686_11_gram768_run0_eq : (box27686_11_gram767_left.bind (run row27686Orientation.signs 5 0x4375a974a47154717031)) = box27686_11_gram768_run0 := by decide +kernel

private theorem box27686_11_gram768_run : box27686_11_gram767_left.bind (run row27686Orientation.signs 5 0x4375a974a47154717031) = box27686_11_gram768_run0 :=
  box27686_11_gram768_run0_eq

private def box27686_11_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram768_run0 0 0 1 10 (136074157382387) false).map Grid.toRows)
private def box27686_11_gram768_left : Option (Grid 12) := box27686_11_gram768_leftRows.map Grid.ofRows
private theorem box27686_11_gram768_left_eq : splitChild? row27686Orientation.signs box27686_11_gram768_run0 0 0 1 10 (136074157382387) false = box27686_11_gram768_left := by decide +kernel

private def box27686_11_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram768_run0 0 0 1 10 (136074157382387) true).map Grid.toRows)
private def box27686_11_gram768_right : Option (Grid 12) := box27686_11_gram768_rightRows.map Grid.ofRows
private theorem box27686_11_gram768_right_eq : splitChild? row27686Orientation.signs box27686_11_gram768_run0 0 0 1 10 (136074157382387) true = box27686_11_gram768_right := by decide +kernel

private theorem box27686_11_gram769_run : box27686_11_gram768_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram768_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram768_left

private def box27686_11_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram768_left 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram769_left : Option (Grid 12) := box27686_11_gram769_leftRows.map Grid.ofRows
private theorem box27686_11_gram769_left_eq : splitChild? row27686Orientation.signs box27686_11_gram768_left 0 0 3 7 (25887384663013) false = box27686_11_gram769_left := by decide +kernel

private def box27686_11_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram768_left 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram769_right : Option (Grid 12) := box27686_11_gram769_rightRows.map Grid.ofRows
private theorem box27686_11_gram769_right_eq : splitChild? row27686Orientation.signs box27686_11_gram768_left 0 0 3 7 (25887384663013) true = box27686_11_gram769_right := by decide +kernel

private def box27686_11_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram769_left.bind (run row27686Orientation.signs 3 0x917391434371))).map Grid.toRows)
private def box27686_11_gram770_run0 : Option (Grid 12) := box27686_11_gram770_run0Rows.map Grid.ofRows
private theorem box27686_11_gram770_run0_eq : (box27686_11_gram769_left.bind (run row27686Orientation.signs 3 0x917391434371)) = box27686_11_gram770_run0 := by decide +kernel

private theorem box27686_11_gram770_run : box27686_11_gram769_left.bind (run row27686Orientation.signs 3 0x917391434371) = box27686_11_gram770_run0 :=
  box27686_11_gram770_run0_eq

private def box27686_11_gram770_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram770_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram770_left : Option (Grid 12) := box27686_11_gram770_leftRows.map Grid.ofRows
private theorem box27686_11_gram770_left_eq : splitChild? row27686Orientation.signs box27686_11_gram770_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram770_left := by decide +kernel

private def box27686_11_gram770_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram770_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram770_right : Option (Grid 12) := box27686_11_gram770_rightRows.map Grid.ofRows
private theorem box27686_11_gram770_right_eq : splitChild? row27686Orientation.signs box27686_11_gram770_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram770_right := by decide +kernel

private def box27686_11_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram770_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram771_run0 : Option (Grid 12) := box27686_11_gram771_run0Rows.map Grid.ofRows
private theorem box27686_11_gram771_run0_eq : (box27686_11_gram770_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031)) = box27686_11_gram771_run0 := by decide +kernel

private theorem box27686_11_gram771_run : box27686_11_gram770_left.bind (run row27686Orientation.signs 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031) = box27686_11_gram771_run0 :=
  box27686_11_gram771_run0_eq

def box27686_11_gram771 : Tree 12 := .close 17 0xa094a0848493a9839873a073907380739871a341974087a3a471a371437197417031
private theorem box27686_11_gram771_checked : box27686_11_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram770_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram771_run (by decide +kernel)

private def box27686_11_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram770_right.bind (run row27686Orientation.signs 30 0xa094a0848493a983987390738073809184718741a341a490a9409740917487a38493a9839783a0739871a3419731403187a39143a471a37143717031))).map Grid.toRows)
private def box27686_11_gram772_run0 : Option (Grid 12) := box27686_11_gram772_run0Rows.map Grid.ofRows
private theorem box27686_11_gram772_run0_eq : (box27686_11_gram770_right.bind (run row27686Orientation.signs 30 0xa094a0848493a983987390738073809184718741a341a490a9409740917487a38493a9839783a0739871a3419731403187a39143a471a37143717031)) = box27686_11_gram772_run0 := by decide +kernel

private theorem box27686_11_gram772_run : box27686_11_gram770_right.bind (run row27686Orientation.signs 30 0xa094a0848493a983987390738073809184718741a341a490a9409740917487a38493a9839783a0739871a3419731403187a39143a471a37143717031) = box27686_11_gram772_run0 :=
  box27686_11_gram772_run0_eq

def box27686_11_gram772 : Tree 12 := .close 30 0xa094a0848493a983987390738073809184718741a341a490a9409740917487a38493a9839783a0739871a3419731403187a39143a471a37143717031
private theorem box27686_11_gram772_checked : box27686_11_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram770_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram772_run (by decide +kernel)

def box27686_11_gram770 : Tree 12 := .split 3 0x917391434371 1 7 (-101108986783526) box27686_11_gram771 box27686_11_gram772
private theorem box27686_11_gram770_checked : box27686_11_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram769_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram770_run box27686_11_gram770_left_eq box27686_11_gram770_right_eq box27686_11_gram771_checked box27686_11_gram772_checked

private def box27686_11_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram769_right.bind (run row27686Orientation.signs 4 0x9731403191434371))).map Grid.toRows)
private def box27686_11_gram773_run0 : Option (Grid 12) := box27686_11_gram773_run0Rows.map Grid.ofRows
private theorem box27686_11_gram773_run0_eq : (box27686_11_gram769_right.bind (run row27686Orientation.signs 4 0x9731403191434371)) = box27686_11_gram773_run0 := by decide +kernel

private theorem box27686_11_gram773_run : box27686_11_gram769_right.bind (run row27686Orientation.signs 4 0x9731403191434371) = box27686_11_gram773_run0 :=
  box27686_11_gram773_run0_eq

private def box27686_11_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram773_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram773_left : Option (Grid 12) := box27686_11_gram773_leftRows.map Grid.ofRows
private theorem box27686_11_gram773_left_eq : splitChild? row27686Orientation.signs box27686_11_gram773_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram773_left := by decide +kernel

private def box27686_11_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram773_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram773_right : Option (Grid 12) := box27686_11_gram773_rightRows.map Grid.ofRows
private theorem box27686_11_gram773_right_eq : splitChild? row27686Orientation.signs box27686_11_gram773_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram773_right := by decide +kernel

private def box27686_11_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram773_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031))).map Grid.toRows)
private def box27686_11_gram774_run0 : Option (Grid 12) := box27686_11_gram774_run0Rows.map Grid.ofRows
private theorem box27686_11_gram774_run0_eq : (box27686_11_gram773_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031)) = box27686_11_gram774_run0 := by decide +kernel

private theorem box27686_11_gram774_run : box27686_11_gram773_left.bind (run row27686Orientation.signs 11 0xa094a983a0739871a341974087a3a471a37143717031) = box27686_11_gram774_run0 :=
  box27686_11_gram774_run0_eq

def box27686_11_gram774 : Tree 12 := .close 11 0xa094a983a0739871a341974087a3a471a37143717031
private theorem box27686_11_gram774_checked : box27686_11_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram774_run (by decide +kernel)

private def box27686_11_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram773_right.bind (run row27686Orientation.signs 23 0x10a991a490a4a094a08491748493a9839783a07380739871a3414031a940974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_11_gram775_run0 : Option (Grid 12) := box27686_11_gram775_run0Rows.map Grid.ofRows
private theorem box27686_11_gram775_run0_eq : (box27686_11_gram773_right.bind (run row27686Orientation.signs 23 0x10a991a490a4a094a08491748493a9839783a07380739871a3414031a940974087a3a0739143a471a37143717031)) = box27686_11_gram775_run0 := by decide +kernel

private theorem box27686_11_gram775_run : box27686_11_gram773_right.bind (run row27686Orientation.signs 23 0x10a991a490a4a094a08491748493a9839783a07380739871a3414031a940974087a3a0739143a471a37143717031) = box27686_11_gram775_run0 :=
  box27686_11_gram775_run0_eq

def box27686_11_gram775 : Tree 12 := .close 23 0x10a991a490a4a094a08491748493a9839783a07380739871a3414031a940974087a3a0739143a471a37143717031
private theorem box27686_11_gram775_checked : box27686_11_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram775_run (by decide +kernel)

def box27686_11_gram773 : Tree 12 := .split 4 0x9731403191434371 1 7 (-101108986783526) box27686_11_gram774 box27686_11_gram775
private theorem box27686_11_gram773_checked : box27686_11_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram769_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram773_run box27686_11_gram773_left_eq box27686_11_gram773_right_eq box27686_11_gram774_checked box27686_11_gram775_checked

def box27686_11_gram769 : Tree 12 := .split 0 0x0 3 7 (25887384663013) box27686_11_gram770 box27686_11_gram773
private theorem box27686_11_gram769_checked : box27686_11_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram769_run box27686_11_gram769_left_eq box27686_11_gram769_right_eq box27686_11_gram770_checked box27686_11_gram773_checked

private def box27686_11_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram768_right.bind (run row27686Orientation.signs 4 0xa051a341507375a1))).map Grid.toRows)
private def box27686_11_gram776_run0 : Option (Grid 12) := box27686_11_gram776_run0Rows.map Grid.ofRows
private theorem box27686_11_gram776_run0_eq : (box27686_11_gram768_right.bind (run row27686Orientation.signs 4 0xa051a341507375a1)) = box27686_11_gram776_run0 := by decide +kernel

private theorem box27686_11_gram776_run : box27686_11_gram768_right.bind (run row27686Orientation.signs 4 0xa051a341507375a1) = box27686_11_gram776_run0 :=
  box27686_11_gram776_run0_eq

private def box27686_11_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram776_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram776_left : Option (Grid 12) := box27686_11_gram776_leftRows.map Grid.ofRows
private theorem box27686_11_gram776_left_eq : splitChild? row27686Orientation.signs box27686_11_gram776_run0 0 0 3 7 (25887384663013) false = box27686_11_gram776_left := by decide +kernel

private def box27686_11_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram776_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram776_right : Option (Grid 12) := box27686_11_gram776_rightRows.map Grid.ofRows
private theorem box27686_11_gram776_right_eq : splitChild? row27686Orientation.signs box27686_11_gram776_run0 0 0 3 7 (25887384663013) true = box27686_11_gram776_right := by decide +kernel

private def box27686_11_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram776_left.bind (run row27686Orientation.signs 4 0x403187a391434371))).map Grid.toRows)
private def box27686_11_gram777_run0 : Option (Grid 12) := box27686_11_gram777_run0Rows.map Grid.ofRows
private theorem box27686_11_gram777_run0_eq : (box27686_11_gram776_left.bind (run row27686Orientation.signs 4 0x403187a391434371)) = box27686_11_gram777_run0 := by decide +kernel

private theorem box27686_11_gram777_run : box27686_11_gram776_left.bind (run row27686Orientation.signs 4 0x403187a391434371) = box27686_11_gram777_run0 :=
  box27686_11_gram777_run0_eq

private def box27686_11_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram777_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram777_left : Option (Grid 12) := box27686_11_gram777_leftRows.map Grid.ofRows
private theorem box27686_11_gram777_left_eq : splitChild? row27686Orientation.signs box27686_11_gram777_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram777_left := by decide +kernel

private def box27686_11_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram777_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram777_right : Option (Grid 12) := box27686_11_gram777_rightRows.map Grid.ofRows
private theorem box27686_11_gram777_right_eq : splitChild? row27686Orientation.signs box27686_11_gram777_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram777_right := by decide +kernel

private def box27686_11_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram777_left.bind (run row27686Orientation.signs 22 0xb783987387939840974084a78793849380738091403132709740981087a380739143a471a371437197417031))).map Grid.toRows)
private def box27686_11_gram778_run0 : Option (Grid 12) := box27686_11_gram778_run0Rows.map Grid.ofRows
private theorem box27686_11_gram778_run0_eq : (box27686_11_gram777_left.bind (run row27686Orientation.signs 22 0xb783987387939840974084a78793849380738091403132709740981087a380739143a471a371437197417031)) = box27686_11_gram778_run0 := by decide +kernel

private theorem box27686_11_gram778_run : box27686_11_gram777_left.bind (run row27686Orientation.signs 22 0xb783987387939840974084a78793849380738091403132709740981087a380739143a471a371437197417031) = box27686_11_gram778_run0 :=
  box27686_11_gram778_run0_eq

private def box27686_11_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram778_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram778_left : Option (Grid 12) := box27686_11_gram778_leftRows.map Grid.ofRows
private theorem box27686_11_gram778_left_eq : splitChild? row27686Orientation.signs box27686_11_gram778_run0 0 0 1 10 (147729214248674) false = box27686_11_gram778_left := by decide +kernel

private def box27686_11_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram778_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram778_right : Option (Grid 12) := box27686_11_gram778_rightRows.map Grid.ofRows
private theorem box27686_11_gram778_right_eq : splitChild? row27686Orientation.signs box27686_11_gram778_run0 0 0 1 10 (147729214248674) true = box27686_11_gram778_right := by decide +kernel

private def box27686_11_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram778_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341))).map Grid.toRows)
private def box27686_11_gram779_run0 : Option (Grid 12) := box27686_11_gram779_run0Rows.map Grid.ofRows
private theorem box27686_11_gram779_run0_eq : (box27686_11_gram778_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341)) = box27686_11_gram779_run0 := by decide +kernel

private theorem box27686_11_gram779_run : box27686_11_gram778_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341) = box27686_11_gram779_run0 :=
  box27686_11_gram779_run0_eq

def box27686_11_gram779 : Tree 12 := .close 6 0xa094a983a073a471a051a341
private theorem box27686_11_gram779_checked : box27686_11_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram779_run (by decide +kernel)

private def box27686_11_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram778_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b3a9b398a9839873a341a94087a375a1a471a051a341a041))).map Grid.toRows)
private def box27686_11_gram780_run0 : Option (Grid 12) := box27686_11_gram780_run0Rows.map Grid.ofRows
private theorem box27686_11_gram780_run0_eq : (box27686_11_gram778_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b3a9b398a9839873a341a94087a375a1a471a051a341a041)) = box27686_11_gram780_run0 := by decide +kernel

private theorem box27686_11_gram780_run : box27686_11_gram778_right.bind (run row27686Orientation.signs 17 0x52b6b2a3b573a2735273b3a9b398a9839873a341a94087a375a1a471a051a341a041) = box27686_11_gram780_run0 :=
  box27686_11_gram780_run0_eq

def box27686_11_gram780 : Tree 12 := .close 17 0x52b6b2a3b573a2735273b3a9b398a9839873a341a94087a375a1a471a051a341a041
private theorem box27686_11_gram780_checked : box27686_11_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram778_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram780_run (by decide +kernel)

def box27686_11_gram778 : Tree 12 := .split 22 0xb783987387939840974084a78793849380738091403132709740981087a380739143a471a371437197417031 1 10 (147729214248674) box27686_11_gram779 box27686_11_gram780
private theorem box27686_11_gram778_checked : box27686_11_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram777_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram778_run box27686_11_gram778_left_eq box27686_11_gram778_right_eq box27686_11_gram779_checked box27686_11_gram780_checked

private def box27686_11_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram777_right.bind (run row27686Orientation.signs 19 0x984084a7879384939273807398719740217397314031327087a39143a471a371637143717031))).map Grid.toRows)
private def box27686_11_gram781_run0 : Option (Grid 12) := box27686_11_gram781_run0Rows.map Grid.ofRows
private theorem box27686_11_gram781_run0_eq : (box27686_11_gram777_right.bind (run row27686Orientation.signs 19 0x984084a7879384939273807398719740217397314031327087a39143a471a371637143717031)) = box27686_11_gram781_run0 := by decide +kernel

private theorem box27686_11_gram781_run : box27686_11_gram777_right.bind (run row27686Orientation.signs 19 0x984084a7879384939273807398719740217397314031327087a39143a471a371637143717031) = box27686_11_gram781_run0 :=
  box27686_11_gram781_run0_eq

private def box27686_11_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram781_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram781_left : Option (Grid 12) := box27686_11_gram781_leftRows.map Grid.ofRows
private theorem box27686_11_gram781_left_eq : splitChild? row27686Orientation.signs box27686_11_gram781_run0 0 0 1 10 (147729214248674) false = box27686_11_gram781_left := by decide +kernel

private def box27686_11_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram781_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram781_right : Option (Grid 12) := box27686_11_gram781_rightRows.map Grid.ofRows
private theorem box27686_11_gram781_right_eq : splitChild? row27686Orientation.signs box27686_11_gram781_run0 0 0 1 10 (147729214248674) true = box27686_11_gram781_right := by decide +kernel

private def box27686_11_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram781_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79497a392a3a9839873a273527392a0a94087a3a07375a1a371a341))).map Grid.toRows)
private def box27686_11_gram782_run0 : Option (Grid 12) := box27686_11_gram782_run0Rows.map Grid.ofRows
private theorem box27686_11_gram782_run0_eq : (box27686_11_gram781_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79497a392a3a9839873a273527392a0a94087a3a07375a1a371a341)) = box27686_11_gram782_run0 := by decide +kernel

private theorem box27686_11_gram782_run : box27686_11_gram781_left.bind (run row27686Orientation.signs 19 0x52b6b2a3b573b792b398b79497a392a3a9839873a273527392a0a94087a3a07375a1a371a341) = box27686_11_gram782_run0 :=
  box27686_11_gram782_run0_eq

def box27686_11_gram782 : Tree 12 := .close 19 0x52b6b2a3b573b792b398b79497a392a3a9839873a273527392a0a94087a3a07375a1a371a341
private theorem box27686_11_gram782_checked : box27686_11_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram781_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram782_run (by decide +kernel)

private def box27686_11_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram781_right.bind (run row27686Orientation.signs 32 0x7693967363729762769196719761762196b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a590a38793a0515031a62161a587a3a2735371a341a621a94061a5a675a273a07375a1a471a341))).map Grid.toRows)
private def box27686_11_gram783_run0 : Option (Grid 12) := box27686_11_gram783_run0Rows.map Grid.ofRows
private theorem box27686_11_gram783_run0_eq : (box27686_11_gram781_right.bind (run row27686Orientation.signs 32 0x7693967363729762769196719761762196b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a590a38793a0515031a62161a587a3a2735371a341a621a94061a5a675a273a07375a1a471a341)) = box27686_11_gram783_run0 := by decide +kernel

private def box27686_11_gram783_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram783_run0.bind (run row27686Orientation.signs 11 0x7693967363729762769196719761762196b861a59671))).map Grid.toRows)
private def box27686_11_gram783_run32 : Option (Grid 12) := box27686_11_gram783_run32Rows.map Grid.ofRows
private theorem box27686_11_gram783_run32_eq : (box27686_11_gram783_run0.bind (run row27686Orientation.signs 11 0x7693967363729762769196719761762196b861a59671)) = box27686_11_gram783_run32 := by decide +kernel

private theorem box27686_11_gram783_run : box27686_11_gram781_right.bind (run row27686Orientation.signs 43 0x7693967363729762769196719761762196b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a590a38793a0515031a62161a587a3a2735371a341a621a94061a5a675a273a07375a1a471a341) = box27686_11_gram783_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x7693967363729762769196719761762196b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a590a38793a0515031a62161a587a3a2735371a341a621a94061a5a675a273a07375a1a471a341 box27686_11_gram783_run0_eq (box27686_11_gram783_run32_eq)

def box27686_11_gram783 : Tree 12 := .close 43 0x7693967363729762769196719761762196b861a59671a651a621862161a59873827376a2a62192a0a9409740914061a590a38793a0515031a62161a587a3a2735371a341a621a94061a5a675a273a07375a1a471a341
private theorem box27686_11_gram783_checked : box27686_11_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram781_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram783_run (by decide +kernel)

def box27686_11_gram781 : Tree 12 := .split 19 0x984084a7879384939273807398719740217397314031327087a39143a471a371637143717031 1 10 (147729214248674) box27686_11_gram782 box27686_11_gram783
private theorem box27686_11_gram781_checked : box27686_11_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram781_run box27686_11_gram781_left_eq box27686_11_gram781_right_eq box27686_11_gram782_checked box27686_11_gram783_checked

def box27686_11_gram777 : Tree 12 := .split 4 0x403187a391434371 1 7 (-101108986783526) box27686_11_gram778 box27686_11_gram781
private theorem box27686_11_gram777_checked : box27686_11_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram777_run box27686_11_gram777_left_eq box27686_11_gram777_right_eq box27686_11_gram778_checked box27686_11_gram781_checked

private def box27686_11_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram776_right.bind (run row27686Orientation.signs 5 0x9741403187a391434371))).map Grid.toRows)
private def box27686_11_gram784_run0 : Option (Grid 12) := box27686_11_gram784_run0Rows.map Grid.ofRows
private theorem box27686_11_gram784_run0_eq : (box27686_11_gram776_right.bind (run row27686Orientation.signs 5 0x9741403187a391434371)) = box27686_11_gram784_run0 := by decide +kernel

private theorem box27686_11_gram784_run : box27686_11_gram776_right.bind (run row27686Orientation.signs 5 0x9741403187a391434371) = box27686_11_gram784_run0 :=
  box27686_11_gram784_run0_eq

private def box27686_11_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram784_run0 0 0 1 7 (-101108986783526) false).map Grid.toRows)
private def box27686_11_gram784_left : Option (Grid 12) := box27686_11_gram784_leftRows.map Grid.ofRows
private theorem box27686_11_gram784_left_eq : splitChild? row27686Orientation.signs box27686_11_gram784_run0 0 0 1 7 (-101108986783526) false = box27686_11_gram784_left := by decide +kernel

private def box27686_11_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram784_run0 0 0 1 7 (-101108986783526) true).map Grid.toRows)
private def box27686_11_gram784_right : Option (Grid 12) := box27686_11_gram784_rightRows.map Grid.ofRows
private theorem box27686_11_gram784_right_eq : splitChild? row27686Orientation.signs box27686_11_gram784_run0 0 0 1 7 (-101108986783526) true = box27686_11_gram784_right := by decide +kernel

private def box27686_11_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram784_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341a490a940b3a9b398a983987391739073a9409840974084a787a387938493a2735273a0739073a341403132709740981087a38073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram785_run0 : Option (Grid 12) := box27686_11_gram785_run0Rows.map Grid.ofRows
private theorem box27686_11_gram785_run0_eq : (box27686_11_gram784_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341a490a940b3a9b398a983987391739073a9409840974084a787a387938493a2735273a0739073a341403132709740981087a38073914375a1a471a37143717031)) = box27686_11_gram785_run0 := by decide +kernel

private def box27686_11_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram785_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341))).map Grid.toRows)
private def box27686_11_gram785_run32 : Option (Grid 12) := box27686_11_gram785_run32Rows.map Grid.ofRows
private theorem box27686_11_gram785_run32_eq : (box27686_11_gram785_run0.bind (run row27686Orientation.signs 12 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341)) = box27686_11_gram785_run32 := by decide +kernel

private theorem box27686_11_gram785_run : box27686_11_gram784_left.bind (run row27686Orientation.signs 44 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341a490a940b3a9b398a983987391739073a9409840974084a787a387938493a2735273a0739073a341403132709740981087a38073914375a1a471a37143717031) = box27686_11_gram785_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341a490a940b3a9b398a983987391739073a9409840974084a787a387938493a2735273a0739073a341403132709740981087a38073914375a1a471a37143717031 box27686_11_gram785_run0_eq (box27686_11_gram785_run32_eq)

def box27686_11_gram785 : Tree 12 := .close 44 0x52b6b2a3ba73b573b762b781b3a9b198b2a38793b193a341a490a940b3a9b398a983987391739073a9409840974084a787a387938493a2735273a0739073a341403132709740981087a38073914375a1a471a37143717031
private theorem box27686_11_gram785_checked : box27686_11_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram784_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram785_run (by decide +kernel)

private def box27686_11_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram784_right.bind (run row27686Orientation.signs 15 0x984084a787a3849392732173a34140313270981080739143a47143717031))).map Grid.toRows)
private def box27686_11_gram786_run0 : Option (Grid 12) := box27686_11_gram786_run0Rows.map Grid.ofRows
private theorem box27686_11_gram786_run0_eq : (box27686_11_gram784_right.bind (run row27686Orientation.signs 15 0x984084a787a3849392732173a34140313270981080739143a47143717031)) = box27686_11_gram786_run0 := by decide +kernel

private theorem box27686_11_gram786_run : box27686_11_gram784_right.bind (run row27686Orientation.signs 15 0x984084a787a3849392732173a34140313270981080739143a47143717031) = box27686_11_gram786_run0 :=
  box27686_11_gram786_run0_eq

private def box27686_11_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram786_run0 0 0 1 10 (147729214248674) false).map Grid.toRows)
private def box27686_11_gram786_left : Option (Grid 12) := box27686_11_gram786_leftRows.map Grid.ofRows
private theorem box27686_11_gram786_left_eq : splitChild? row27686Orientation.signs box27686_11_gram786_run0 0 0 1 10 (147729214248674) false = box27686_11_gram786_left := by decide +kernel

private def box27686_11_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram786_run0 0 0 1 10 (147729214248674) true).map Grid.toRows)
private def box27686_11_gram786_right : Option (Grid 12) := box27686_11_gram786_rightRows.map Grid.ofRows
private theorem box27686_11_gram786_right_eq : splitChild? row27686Orientation.signs box27686_11_gram786_run0 0 0 1 10 (147729214248674) true = box27686_11_gram786_right := by decide +kernel

private def box27686_11_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram786_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a940984080a3a073a471a371))).map Grid.toRows)
private def box27686_11_gram787_run0 : Option (Grid 12) := box27686_11_gram787_run0Rows.map Grid.ofRows
private theorem box27686_11_gram787_run0_eq : (box27686_11_gram786_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a940984080a3a073a471a371)) = box27686_11_gram787_run0 := by decide +kernel

private theorem box27686_11_gram787_run : box27686_11_gram786_left.bind (run row27686Orientation.signs 10 0xa09490a3a983a341a940984080a3a073a471a371) = box27686_11_gram787_run0 :=
  box27686_11_gram787_run0_eq

def box27686_11_gram787 : Tree 12 := .close 10 0xa09490a3a983a341a940984080a3a073a471a371
private theorem box27686_11_gram787_checked : box27686_11_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram787_run (by decide +kernel)

private def box27686_11_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram786_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0b3a9b39861a592a39873a273a62132a0a9409840974061a5b79497a387a390a380a3a983a2732173a073a341a62132a0a94061a5a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_11_gram788_run0 : Option (Grid 12) := box27686_11_gram788_run0Rows.map Grid.ofRows
private theorem box27686_11_gram788_run0_eq : (box27686_11_gram786_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0b3a9b39861a592a39873a273a62132a0a9409840974061a5b79497a387a390a380a3a983a2732173a073a341a62132a0a94061a5a273a07375a1a471a051a341)) = box27686_11_gram788_run0 := by decide +kernel

private def box27686_11_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram788_run0.bind (run row27686Orientation.signs 16 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0))).map Grid.toRows)
private def box27686_11_gram788_run32 : Option (Grid 12) := box27686_11_gram788_run32Rows.map Grid.ofRows
private theorem box27686_11_gram788_run32_eq : (box27686_11_gram788_run0.bind (run row27686Orientation.signs 16 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0)) = box27686_11_gram788_run32 := by decide +kernel

private theorem box27686_11_gram788_run : box27686_11_gram786_right.bind (run row27686Orientation.signs 48 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0b3a9b39861a592a39873a273a62132a0a9409840974061a5b79497a387a390a380a3a983a2732173a073a341a62132a0a94061a5a273a07375a1a471a051a341) = box27686_11_gram788_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0b3a9b39861a592a39873a273a62132a0a9409840974061a5b79497a387a390a380a3a983a2732173a073a341a62132a0a94061a5a273a07375a1a471a051a341 box27686_11_gram788_run0_eq (box27686_11_gram788_run32_eq)

def box27686_11_gram788 : Tree 12 := .close 48 0x21b6b1a561a5ba65b2a3b193b573a27391732173b792ba32a651a62192a032a0b3a9b39861a592a39873a273a62132a0a9409840974061a5b79497a387a390a380a3a983a2732173a073a341a62132a0a94061a5a273a07375a1a471a051a341
private theorem box27686_11_gram788_checked : box27686_11_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram788_run (by decide +kernel)

def box27686_11_gram786 : Tree 12 := .split 15 0x984084a787a3849392732173a34140313270981080739143a47143717031 1 10 (147729214248674) box27686_11_gram787 box27686_11_gram788
private theorem box27686_11_gram786_checked : box27686_11_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram784_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram786_run box27686_11_gram786_left_eq box27686_11_gram786_right_eq box27686_11_gram787_checked box27686_11_gram788_checked

def box27686_11_gram784 : Tree 12 := .split 5 0x9741403187a391434371 1 7 (-101108986783526) box27686_11_gram785 box27686_11_gram786
private theorem box27686_11_gram784_checked : box27686_11_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram784_run box27686_11_gram784_left_eq box27686_11_gram784_right_eq box27686_11_gram785_checked box27686_11_gram786_checked

def box27686_11_gram776 : Tree 12 := .split 4 0xa051a341507375a1 3 7 (25887384663013) box27686_11_gram777 box27686_11_gram784
private theorem box27686_11_gram776_checked : box27686_11_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram776_run box27686_11_gram776_left_eq box27686_11_gram776_right_eq box27686_11_gram777_checked box27686_11_gram784_checked

def box27686_11_gram768 : Tree 12 := .split 5 0x4375a974a47154717031 1 10 (136074157382387) box27686_11_gram769 box27686_11_gram776
theorem box27686_11_gram768_checked : box27686_11_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram768_run box27686_11_gram768_left_eq box27686_11_gram768_right_eq box27686_11_gram769_checked box27686_11_gram776_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
