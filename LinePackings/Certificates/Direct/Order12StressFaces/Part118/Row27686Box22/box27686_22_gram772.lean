module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram772_run : box27686_22_gram736_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram736_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram736_right

private def box27686_22_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_right 0 0 3 7 (65826233626562) false).map Grid.toRows)
private def box27686_22_gram772_left : Option (Grid 12) := box27686_22_gram772_leftRows.map Grid.ofRows
private theorem box27686_22_gram772_left_eq : splitChild? row27686Orientation.signs box27686_22_gram736_right 0 0 3 7 (65826233626562) false = box27686_22_gram772_left := by decide +kernel

private def box27686_22_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram736_right 0 0 3 7 (65826233626562) true).map Grid.toRows)
private def box27686_22_gram772_right : Option (Grid 12) := box27686_22_gram772_rightRows.map Grid.ofRows
private theorem box27686_22_gram772_right_eq : splitChild? row27686Orientation.signs box27686_22_gram736_right 0 0 3 7 (65826233626562) true = box27686_22_gram772_right := by decide +kernel

private theorem box27686_22_gram773_run : box27686_22_gram772_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram772_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram772_left

private def box27686_22_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram772_left 0 0 1 10 (162401289652454) false).map Grid.toRows)
private def box27686_22_gram773_left : Option (Grid 12) := box27686_22_gram773_leftRows.map Grid.ofRows
private theorem box27686_22_gram773_left_eq : splitChild? row27686Orientation.signs box27686_22_gram772_left 0 0 1 10 (162401289652454) false = box27686_22_gram773_left := by decide +kernel

private def box27686_22_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram772_left 0 0 1 10 (162401289652454) true).map Grid.toRows)
private def box27686_22_gram773_right : Option (Grid 12) := box27686_22_gram773_rightRows.map Grid.ofRows
private theorem box27686_22_gram773_right_eq : splitChild? row27686Orientation.signs box27686_22_gram772_left 0 0 1 10 (162401289652454) true = box27686_22_gram773_right := by decide +kernel

private theorem box27686_22_gram774_run : box27686_22_gram773_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram773_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram773_left

private def box27686_22_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram773_left 0 0 1 7 (-150586681183653) false).map Grid.toRows)
private def box27686_22_gram774_left : Option (Grid 12) := box27686_22_gram774_leftRows.map Grid.ofRows
private theorem box27686_22_gram774_left_eq : splitChild? row27686Orientation.signs box27686_22_gram773_left 0 0 1 7 (-150586681183653) false = box27686_22_gram774_left := by decide +kernel

private def box27686_22_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram773_left 0 0 1 7 (-150586681183653) true).map Grid.toRows)
private def box27686_22_gram774_right : Option (Grid 12) := box27686_22_gram774_rightRows.map Grid.ofRows
private theorem box27686_22_gram774_right_eq : splitChild? row27686Orientation.signs box27686_22_gram773_left 0 0 1 7 (-150586681183653) true = box27686_22_gram774_right := by decide +kernel

private def box27686_22_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram774_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531))).map Grid.toRows)
private def box27686_22_gram775_run0 : Option (Grid 12) := box27686_22_gram775_run0Rows.map Grid.ofRows
private theorem box27686_22_gram775_run0_eq : (box27686_22_gram774_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531)) = box27686_22_gram775_run0 := by decide +kernel

private theorem box27686_22_gram775_run : box27686_22_gram774_left.bind (run row27686Orientation.signs 5 0x321021a771a532717531) = box27686_22_gram775_run0 :=
  box27686_22_gram775_run0_eq

def box27686_22_gram775 : Tree 12 := .close 5 0x321021a771a532717531
private theorem box27686_22_gram775_checked : box27686_22_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram774_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram775_run (by decide +kernel)

private def box27686_22_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram774_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741))).map Grid.toRows)
private def box27686_22_gram776_run0 : Option (Grid 12) := box27686_22_gram776_run0Rows.map Grid.ofRows
private theorem box27686_22_gram776_run0_eq : (box27686_22_gram774_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741)) = box27686_22_gram776_run0 := by decide +kernel

private theorem box27686_22_gram776_run : box27686_22_gram774_right.bind (run row27686Orientation.signs 6 0xa941954175a154a1a4719741) = box27686_22_gram776_run0 :=
  box27686_22_gram776_run0_eq

private def box27686_22_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram776_run0 0 0 3 7 (42124539886282) false).map Grid.toRows)
private def box27686_22_gram776_left : Option (Grid 12) := box27686_22_gram776_leftRows.map Grid.ofRows
private theorem box27686_22_gram776_left_eq : splitChild? row27686Orientation.signs box27686_22_gram776_run0 0 0 3 7 (42124539886282) false = box27686_22_gram776_left := by decide +kernel

private def box27686_22_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram776_run0 0 0 3 7 (42124539886282) true).map Grid.toRows)
private def box27686_22_gram776_right : Option (Grid 12) := box27686_22_gram776_rightRows.map Grid.ofRows
private theorem box27686_22_gram776_right_eq : splitChild? row27686Orientation.signs box27686_22_gram776_run0 0 0 3 7 (42124539886282) true = box27686_22_gram776_right := by decide +kernel

private def box27686_22_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram776_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram777_run0 : Option (Grid 12) := box27686_22_gram777_run0Rows.map Grid.ofRows
private theorem box27686_22_gram777_run0_eq : (box27686_22_gram776_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram777_run0 := by decide +kernel

private theorem box27686_22_gram777_run : box27686_22_gram776_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram777_run0 :=
  box27686_22_gram777_run0_eq

private def box27686_22_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram777_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram777_left : Option (Grid 12) := box27686_22_gram777_leftRows.map Grid.ofRows
private theorem box27686_22_gram777_left_eq : splitChild? row27686Orientation.signs box27686_22_gram777_run0 0 0 1 10 (139583736444561) false = box27686_22_gram777_left := by decide +kernel

private def box27686_22_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram777_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram777_right : Option (Grid 12) := box27686_22_gram777_rightRows.map Grid.ofRows
private theorem box27686_22_gram777_right_eq : splitChild? row27686Orientation.signs box27686_22_gram777_run0 0 0 1 10 (139583736444561) true = box27686_22_gram777_right := by decide +kernel

private def box27686_22_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram777_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_22_gram778_run0 : Option (Grid 12) := box27686_22_gram778_run0Rows.map Grid.ofRows
private theorem box27686_22_gram778_run0_eq : (box27686_22_gram777_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_22_gram778_run0 := by decide +kernel

private theorem box27686_22_gram778_run : box27686_22_gram777_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_22_gram778_run0 :=
  box27686_22_gram778_run0_eq

private def box27686_22_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram778_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram778_left : Option (Grid 12) := box27686_22_gram778_leftRows.map Grid.ofRows
private theorem box27686_22_gram778_left_eq : splitChild? row27686Orientation.signs box27686_22_gram778_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram778_left := by decide +kernel

private def box27686_22_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram778_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram778_right : Option (Grid 12) := box27686_22_gram778_rightRows.map Grid.ofRows
private theorem box27686_22_gram778_right_eq : splitChild? row27686Orientation.signs box27686_22_gram778_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram778_right := by decide +kernel

private def box27686_22_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram778_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031))).map Grid.toRows)
private def box27686_22_gram779_run0 : Option (Grid 12) := box27686_22_gram779_run0Rows.map Grid.ofRows
private theorem box27686_22_gram779_run0_eq : (box27686_22_gram778_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031)) = box27686_22_gram779_run0 := by decide +kernel

private theorem box27686_22_gram779_run : box27686_22_gram778_left.bind (run row27686Orientation.signs 30 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031) = box27686_22_gram779_run0 :=
  box27686_22_gram779_run0_eq

def box27686_22_gram779 : Tree 12 := .close 30 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a0739073547153714351a34140319740a37575a1a4715471437175317031
private theorem box27686_22_gram779_checked : box27686_22_gram779.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram778_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram779_run (by decide +kernel)

private def box27686_22_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram778_right.bind (run row27686Orientation.signs 14 0xa98398a3a940974087a3a073a3415041403175a154a1a47143717031))).map Grid.toRows)
private def box27686_22_gram780_run0 : Option (Grid 12) := box27686_22_gram780_run0Rows.map Grid.ofRows
private theorem box27686_22_gram780_run0_eq : (box27686_22_gram778_right.bind (run row27686Orientation.signs 14 0xa98398a3a940974087a3a073a3415041403175a154a1a47143717031)) = box27686_22_gram780_run0 := by decide +kernel

private theorem box27686_22_gram780_run : box27686_22_gram778_right.bind (run row27686Orientation.signs 14 0xa98398a3a940974087a3a073a3415041403175a154a1a47143717031) = box27686_22_gram780_run0 :=
  box27686_22_gram780_run0_eq

private def box27686_22_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram780_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram780_left : Option (Grid 12) := box27686_22_gram780_leftRows.map Grid.ofRows
private theorem box27686_22_gram780_left_eq : splitChild? row27686Orientation.signs box27686_22_gram780_run0 0 0 3 7 (30273693016142) false = box27686_22_gram780_left := by decide +kernel

private def box27686_22_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram780_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram780_right : Option (Grid 12) := box27686_22_gram780_rightRows.map Grid.ofRows
private theorem box27686_22_gram780_right_eq : splitChild? row27686Orientation.signs box27686_22_gram780_run0 0 0 3 7 (30273693016142) true = box27686_22_gram780_right := by decide +kernel

private def box27686_22_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram780_left.bind (run row27686Orientation.signs 17 0xa094a983a34198a0a490a983a07390738073a3419870974087a39073807343717031))).map Grid.toRows)
private def box27686_22_gram781_run0 : Option (Grid 12) := box27686_22_gram781_run0Rows.map Grid.ofRows
private theorem box27686_22_gram781_run0_eq : (box27686_22_gram780_left.bind (run row27686Orientation.signs 17 0xa094a983a34198a0a490a983a07390738073a3419870974087a39073807343717031)) = box27686_22_gram781_run0 := by decide +kernel

private theorem box27686_22_gram781_run : box27686_22_gram780_left.bind (run row27686Orientation.signs 17 0xa094a983a34198a0a490a983a07390738073a3419870974087a39073807343717031) = box27686_22_gram781_run0 :=
  box27686_22_gram781_run0_eq

def box27686_22_gram781 : Tree 12 := .close 17 0xa094a983a34198a0a490a983a07390738073a3419870974087a39073807343717031
private theorem box27686_22_gram781_checked : box27686_22_gram781.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram780_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram781_run (by decide +kernel)

private def box27686_22_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram780_right.bind (run row27686Orientation.signs 18 0xa094a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031))).map Grid.toRows)
private def box27686_22_gram782_run0 : Option (Grid 12) := box27686_22_gram782_run0Rows.map Grid.ofRows
private theorem box27686_22_gram782_run0_eq : (box27686_22_gram780_right.bind (run row27686Orientation.signs 18 0xa094a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031)) = box27686_22_gram782_run0 := by decide +kernel

private theorem box27686_22_gram782_run : box27686_22_gram780_right.bind (run row27686Orientation.signs 18 0xa094a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031) = box27686_22_gram782_run0 :=
  box27686_22_gram782_run0_eq

def box27686_22_gram782 : Tree 12 := .close 18 0xa094a983a341a490a983a0739073a34198a09870974087a3907380734371705175317031
private theorem box27686_22_gram782_checked : box27686_22_gram782.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram780_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram782_run (by decide +kernel)

def box27686_22_gram780 : Tree 12 := .split 14 0xa98398a3a940974087a3a073a3415041403175a154a1a47143717031 3 7 (30273693016142) box27686_22_gram781 box27686_22_gram782
private theorem box27686_22_gram780_checked : box27686_22_gram780.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram778_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram780_run box27686_22_gram780_left_eq box27686_22_gram780_right_eq box27686_22_gram781_checked box27686_22_gram782_checked

def box27686_22_gram778 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133676432210161) box27686_22_gram779 box27686_22_gram780
private theorem box27686_22_gram778_checked : box27686_22_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram777_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram778_run box27686_22_gram778_left_eq box27686_22_gram778_right_eq box27686_22_gram779_checked box27686_22_gram780_checked

private def box27686_22_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram777_right.bind (run row27686Orientation.signs 1 0x4351))).map Grid.toRows)
private def box27686_22_gram783_run0 : Option (Grid 12) := box27686_22_gram783_run0Rows.map Grid.ofRows
private theorem box27686_22_gram783_run0_eq : (box27686_22_gram777_right.bind (run row27686Orientation.signs 1 0x4351)) = box27686_22_gram783_run0 := by decide +kernel

private theorem box27686_22_gram783_run : box27686_22_gram777_right.bind (run row27686Orientation.signs 1 0x4351) = box27686_22_gram783_run0 :=
  box27686_22_gram783_run0_eq

private def box27686_22_gram783_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram783_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram783_left : Option (Grid 12) := box27686_22_gram783_leftRows.map Grid.ofRows
private theorem box27686_22_gram783_left_eq : splitChild? row27686Orientation.signs box27686_22_gram783_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram783_left := by decide +kernel

private def box27686_22_gram783_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram783_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram783_right : Option (Grid 12) := box27686_22_gram783_rightRows.map Grid.ofRows
private theorem box27686_22_gram783_right_eq : splitChild? row27686Orientation.signs box27686_22_gram783_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram783_right := by decide +kernel

private def box27686_22_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram783_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_22_gram784_run0 : Option (Grid 12) := box27686_22_gram784_run0Rows.map Grid.ofRows
private theorem box27686_22_gram784_run0_eq : (box27686_22_gram783_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_22_gram784_run0 := by decide +kernel

private theorem box27686_22_gram784_run : box27686_22_gram783_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_22_gram784_run0 :=
  box27686_22_gram784_run0_eq

def box27686_22_gram784 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_22_gram784_checked : box27686_22_gram784.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram783_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram784_run (by decide +kernel)

private def box27686_22_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram783_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a784938073974098a375a390737051a940974087a3a341a0414031a073507375a1a47143717031))).map Grid.toRows)
private def box27686_22_gram785_run0 : Option (Grid 12) := box27686_22_gram785_run0Rows.map Grid.ofRows
private theorem box27686_22_gram785_run0_eq : (box27686_22_gram783_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a784938073974098a375a390737051a940974087a3a341a0414031a073507375a1a47143717031)) = box27686_22_gram785_run0 := by decide +kernel

private theorem box27686_22_gram785_run : box27686_22_gram783_right.bind (run row27686Orientation.signs 32 0x84a787938493984084a787938493984084a787938493984084a784938073974098a375a390737051a940974087a3a341a0414031a073507375a1a47143717031) = box27686_22_gram785_run0 :=
  box27686_22_gram785_run0_eq

private def box27686_22_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram785_run0 0 0 3 7 (30273693016142) false).map Grid.toRows)
private def box27686_22_gram785_left : Option (Grid 12) := box27686_22_gram785_leftRows.map Grid.ofRows
private theorem box27686_22_gram785_left_eq : splitChild? row27686Orientation.signs box27686_22_gram785_run0 0 0 3 7 (30273693016142) false = box27686_22_gram785_left := by decide +kernel

private def box27686_22_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram785_run0 0 0 3 7 (30273693016142) true).map Grid.toRows)
private def box27686_22_gram785_right : Option (Grid 12) := box27686_22_gram785_rightRows.map Grid.ofRows
private theorem box27686_22_gram785_right_eq : splitChild? row27686Orientation.signs box27686_22_gram785_run0 0 0 3 7 (30273693016142) true = box27686_22_gram785_right := by decide +kernel

private def box27686_22_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram785_left.bind (run row27686Orientation.signs 15 0x9173907353717051974075a3907370515031403198409740537143717031))).map Grid.toRows)
private def box27686_22_gram786_run0 : Option (Grid 12) := box27686_22_gram786_run0Rows.map Grid.ofRows
private theorem box27686_22_gram786_run0_eq : (box27686_22_gram785_left.bind (run row27686Orientation.signs 15 0x9173907353717051974075a3907370515031403198409740537143717031)) = box27686_22_gram786_run0 := by decide +kernel

private theorem box27686_22_gram786_run : box27686_22_gram785_left.bind (run row27686Orientation.signs 15 0x9173907353717051974075a3907370515031403198409740537143717031) = box27686_22_gram786_run0 :=
  box27686_22_gram786_run0_eq

private def box27686_22_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram786_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram786_left : Option (Grid 12) := box27686_22_gram786_leftRows.map Grid.ofRows
private theorem box27686_22_gram786_left_eq : splitChild? row27686Orientation.signs box27686_22_gram786_run0 0 0 1 10 (150992513048507) false = box27686_22_gram786_left := by decide +kernel

private def box27686_22_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram786_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram786_right : Option (Grid 12) := box27686_22_gram786_rightRows.map Grid.ofRows
private theorem box27686_22_gram786_right_eq : splitChild? row27686Orientation.signs box27686_22_gram786_run0 0 0 1 10 (150992513048507) true = box27686_22_gram786_right := by decide +kernel

private def box27686_22_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram786_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a341a490a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_22_gram787_run0 : Option (Grid 12) := box27686_22_gram787_run0Rows.map Grid.ofRows
private theorem box27686_22_gram787_run0_eq : (box27686_22_gram786_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a341a490a983a341a490a940a983a073a471a051a341)) = box27686_22_gram787_run0 := by decide +kernel

private theorem box27686_22_gram787_run : box27686_22_gram786_left.bind (run row27686Orientation.signs 14 0xa09490a3a983a341a490a983a341a490a940a983a073a471a051a341) = box27686_22_gram787_run0 :=
  box27686_22_gram787_run0_eq

def box27686_22_gram787 : Tree 12 := .close 14 0xa09490a3a983a341a490a983a341a490a940a983a073a471a051a341
private theorem box27686_22_gram787_checked : box27686_22_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram786_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram787_run (by decide +kernel)

private def box27686_22_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram786_right.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a387939873a273907354715371403132a09740437587a375a370a38793a983a273a07390735371a341403132a092709740437575a370a3a27354a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram788_run0 : Option (Grid 12) := box27686_22_gram788_run0Rows.map Grid.ofRows
private theorem box27686_22_gram788_run0_eq : (box27686_22_gram786_right.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a387939873a273907354715371403132a09740437587a375a370a38793a983a273a07390735371a341403132a092709740437575a370a3a27354a1a471a051a341)) = box27686_22_gram788_run0 := by decide +kernel

private def box27686_22_gram788_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram788_run0.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a3))).map Grid.toRows)
private def box27686_22_gram788_run32 : Option (Grid 12) := box27686_22_gram788_run32Rows.map Grid.ofRows
private theorem box27686_22_gram788_run32_eq : (box27686_22_gram788_run0.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a3)) = box27686_22_gram788_run32 := by decide +kernel

private def box27686_22_gram788_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram788_run32.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793))).map Grid.toRows)
private def box27686_22_gram788_run64 : Option (Grid 12) := box27686_22_gram788_run64Rows.map Grid.ofRows
private theorem box27686_22_gram788_run64_eq : (box27686_22_gram788_run32.bind (run row27686Orientation.signs 32 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793)) = box27686_22_gram788_run64 := by decide +kernel

private def box27686_22_gram788_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram788_run64.bind (run row27686Orientation.signs 20 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792))).map Grid.toRows)
private def box27686_22_gram788_run96 : Option (Grid 12) := box27686_22_gram788_run96Rows.map Grid.ofRows
private theorem box27686_22_gram788_run96_eq : (box27686_22_gram788_run64.bind (run row27686Orientation.signs 20 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792)) = box27686_22_gram788_run96 := by decide +kernel

private theorem box27686_22_gram788_run : box27686_22_gram786_right.bind (run row27686Orientation.signs 116 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a387939873a273907354715371403132a09740437587a375a370a38793a983a273a07390735371a341403132a092709740437575a370a3a27354a1a471a051a341) = box27686_22_gram788_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a387939873a273907354715371403132a09740437587a375a370a38793a983a273a07390735371a341403132a092709740437575a370a3a27354a1a471a051a341 box27686_22_gram788_run0_eq (run_from_eq row27686Orientation.signs 32 52 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a3 box27686_22_gram788_run32_eq (run_from_eq row27686Orientation.signs 32 20 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793 box27686_22_gram788_run64_eq (box27686_22_gram788_run96_eq)))

def box27686_22_gram788 : Tree 12 := .close 116 0xa031a3b9b375b7a3b793b573b3a2ba32b732b261b7a8b198b1a591a561a5ba739873b5732173b792a62192a032a0a9409740b7a861a5a675b2658193ba73b5739573a273927352732173b79253714031a62192a032a0a9409740b7a8b39891a54375b26575a38793ba739873b5739573a273927352732173907361525471537192a032a0a9409740b7a8b3988793ba83b7839873a273527321739073403132a09740b398437575a387939873a273907354715371403132a09740437587a375a370a38793a983a273a07390735371a341403132a092709740437575a370a3a27354a1a471a051a341
private theorem box27686_22_gram788_checked : box27686_22_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram786_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram788_run (by decide +kernel)

def box27686_22_gram786 : Tree 12 := .split 15 0x9173907353717051974075a3907370515031403198409740537143717031 1 10 (150992513048507) box27686_22_gram787 box27686_22_gram788
private theorem box27686_22_gram786_checked : box27686_22_gram786.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram785_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram786_run box27686_22_gram786_left_eq box27686_22_gram786_right_eq box27686_22_gram787_checked box27686_22_gram788_checked

private def box27686_22_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram785_right.bind (run row27686Orientation.signs 19 0xa094907497a3a493a983a471a051a3414031a3754375a17575a3547153714371753170319840))).map Grid.toRows)
private def box27686_22_gram789_run0 : Option (Grid 12) := box27686_22_gram789_run0Rows.map Grid.ofRows
private theorem box27686_22_gram789_run0_eq : (box27686_22_gram785_right.bind (run row27686Orientation.signs 19 0xa094907497a3a493a983a471a051a3414031a3754375a17575a3547153714371753170319840)) = box27686_22_gram789_run0 := by decide +kernel

private theorem box27686_22_gram789_run : box27686_22_gram785_right.bind (run row27686Orientation.signs 19 0xa094907497a3a493a983a471a051a3414031a3754375a17575a3547153714371753170319840) = box27686_22_gram789_run0 :=
  box27686_22_gram789_run0_eq

def box27686_22_gram789 : Tree 12 := .close 19 0xa094907497a3a493a983a471a051a3414031a3754375a17575a3547153714371753170319840
private theorem box27686_22_gram789_checked : box27686_22_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram785_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram789_run (by decide +kernel)

def box27686_22_gram785 : Tree 12 := .split 32 0x84a787938493984084a787938493984084a787938493984084a784938073974098a375a390737051a940974087a3a341a0414031a073507375a1a47143717031 3 7 (30273693016142) box27686_22_gram786 box27686_22_gram789
private theorem box27686_22_gram785_checked : box27686_22_gram785.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram783_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram785_run box27686_22_gram785_left_eq box27686_22_gram785_right_eq box27686_22_gram786_checked box27686_22_gram789_checked

def box27686_22_gram783 : Tree 12 := .split 1 0x4351 1 7 (-133676432210161) box27686_22_gram784 box27686_22_gram785
private theorem box27686_22_gram783_checked : box27686_22_gram783.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram777_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram783_run box27686_22_gram783_left_eq box27686_22_gram783_right_eq box27686_22_gram784_checked box27686_22_gram785_checked

def box27686_22_gram777 : Tree 12 := .split 1 0x7031 1 10 (139583736444561) box27686_22_gram778 box27686_22_gram783
private theorem box27686_22_gram777_checked : box27686_22_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram776_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram777_run box27686_22_gram777_left_eq box27686_22_gram777_right_eq box27686_22_gram778_checked box27686_22_gram783_checked

private def box27686_22_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram776_right.bind (run row27686Orientation.signs 6 0x321021305073327175317031))).map Grid.toRows)
private def box27686_22_gram790_run0 : Option (Grid 12) := box27686_22_gram790_run0Rows.map Grid.ofRows
private theorem box27686_22_gram790_run0_eq : (box27686_22_gram776_right.bind (run row27686Orientation.signs 6 0x321021305073327175317031)) = box27686_22_gram790_run0 := by decide +kernel

private theorem box27686_22_gram790_run : box27686_22_gram776_right.bind (run row27686Orientation.signs 6 0x321021305073327175317031) = box27686_22_gram790_run0 :=
  box27686_22_gram790_run0_eq

private def box27686_22_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram790_run0 0 0 1 10 (139583736444561) false).map Grid.toRows)
private def box27686_22_gram790_left : Option (Grid 12) := box27686_22_gram790_leftRows.map Grid.ofRows
private theorem box27686_22_gram790_left_eq : splitChild? row27686Orientation.signs box27686_22_gram790_run0 0 0 1 10 (139583736444561) false = box27686_22_gram790_left := by decide +kernel

private def box27686_22_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram790_run0 0 0 1 10 (139583736444561) true).map Grid.toRows)
private def box27686_22_gram790_right : Option (Grid 12) := box27686_22_gram790_rightRows.map Grid.ofRows
private theorem box27686_22_gram790_right_eq : splitChild? row27686Orientation.signs box27686_22_gram790_run0 0 0 1 10 (139583736444561) true = box27686_22_gram790_right := by decide +kernel

private def box27686_22_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram790_left.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_22_gram791_run0 : Option (Grid 12) := box27686_22_gram791_run0Rows.map Grid.ofRows
private theorem box27686_22_gram791_run0_eq : (box27686_22_gram790_left.bind (run row27686Orientation.signs 1 0xa051)) = box27686_22_gram791_run0 := by decide +kernel

private theorem box27686_22_gram791_run : box27686_22_gram790_left.bind (run row27686Orientation.signs 1 0xa051) = box27686_22_gram791_run0 :=
  box27686_22_gram791_run0_eq

private def box27686_22_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram791_run0 0 0 1 7 (-133676432210161) false).map Grid.toRows)
private def box27686_22_gram791_left : Option (Grid 12) := box27686_22_gram791_leftRows.map Grid.ofRows
private theorem box27686_22_gram791_left_eq : splitChild? row27686Orientation.signs box27686_22_gram791_run0 0 0 1 7 (-133676432210161) false = box27686_22_gram791_left := by decide +kernel

private def box27686_22_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram791_run0 0 0 1 7 (-133676432210161) true).map Grid.toRows)
private def box27686_22_gram791_right : Option (Grid 12) := box27686_22_gram791_rightRows.map Grid.ofRows
private theorem box27686_22_gram791_right_eq : splitChild? row27686Orientation.signs box27686_22_gram791_run0 0 0 1 7 (-133676432210161) true = box27686_22_gram791_right := by decide +kernel

private def box27686_22_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram791_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_22_gram792_run0 : Option (Grid 12) := box27686_22_gram792_run0Rows.map Grid.ofRows
private theorem box27686_22_gram792_run0_eq : (box27686_22_gram791_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_22_gram792_run0 := by decide +kernel

private theorem box27686_22_gram792_run : box27686_22_gram791_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_22_gram792_run0 :=
  box27686_22_gram792_run0_eq

def box27686_22_gram792 : Tree 12 := .close 2 0xa7517531
private theorem box27686_22_gram792_checked : box27686_22_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram791_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram792_run (by decide +kernel)

private def box27686_22_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram791_right.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a940984084a787a380a38493a983a0734351a3414031a37575a1a471547143714351))).map Grid.toRows)
private def box27686_22_gram793_run0 : Option (Grid 12) := box27686_22_gram793_run0Rows.map Grid.ofRows
private theorem box27686_22_gram793_run0_eq : (box27686_22_gram791_right.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a940984084a787a380a38493a983a0734351a3414031a37575a1a471547143714351)) = box27686_22_gram793_run0 := by decide +kernel

private theorem box27686_22_gram793_run : box27686_22_gram791_right.bind (run row27686Orientation.signs 21 0xa094a983a34198a0a940984084a787a380a38493a983a0734351a3414031a37575a1a471547143714351) = box27686_22_gram793_run0 :=
  box27686_22_gram793_run0_eq

def box27686_22_gram793 : Tree 12 := .close 21 0xa094a983a34198a0a940984084a787a380a38493a983a0734351a3414031a37575a1a471547143714351
private theorem box27686_22_gram793_checked : box27686_22_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram791_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram793_run (by decide +kernel)

def box27686_22_gram791 : Tree 12 := .split 1 0xa051 1 7 (-133676432210161) box27686_22_gram792 box27686_22_gram793
private theorem box27686_22_gram791_checked : box27686_22_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram790_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram791_run box27686_22_gram791_left_eq box27686_22_gram791_right_eq box27686_22_gram792_checked box27686_22_gram793_checked

private def box27686_22_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram790_right.bind (run row27686Orientation.signs 2 0x732171a5))).map Grid.toRows)
private def box27686_22_gram794_run0 : Option (Grid 12) := box27686_22_gram794_run0Rows.map Grid.ofRows
private theorem box27686_22_gram794_run0_eq : (box27686_22_gram790_right.bind (run row27686Orientation.signs 2 0x732171a5)) = box27686_22_gram794_run0 := by decide +kernel

private theorem box27686_22_gram794_run : box27686_22_gram790_right.bind (run row27686Orientation.signs 2 0x732171a5) = box27686_22_gram794_run0 :=
  box27686_22_gram794_run0_eq

def box27686_22_gram794 : Tree 12 := .close 2 0x732171a5
private theorem box27686_22_gram794_checked : box27686_22_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram790_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram794_run (by decide +kernel)

def box27686_22_gram790 : Tree 12 := .split 6 0x321021305073327175317031 1 10 (139583736444561) box27686_22_gram791 box27686_22_gram794
private theorem box27686_22_gram790_checked : box27686_22_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram776_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram790_run box27686_22_gram790_left_eq box27686_22_gram790_right_eq box27686_22_gram791_checked box27686_22_gram794_checked

def box27686_22_gram776 : Tree 12 := .split 6 0xa941954175a154a1a4719741 3 7 (42124539886282) box27686_22_gram777 box27686_22_gram790
private theorem box27686_22_gram776_checked : box27686_22_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram776_run box27686_22_gram776_left_eq box27686_22_gram776_right_eq box27686_22_gram777_checked box27686_22_gram790_checked

def box27686_22_gram774 : Tree 12 := .split 0 0x0 1 7 (-150586681183653) box27686_22_gram775 box27686_22_gram776
private theorem box27686_22_gram774_checked : box27686_22_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram773_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram774_run box27686_22_gram774_left_eq box27686_22_gram774_right_eq box27686_22_gram775_checked box27686_22_gram776_checked

private def box27686_22_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram773_right.bind (run row27686Orientation.signs 32 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371a35175a3507371535371a35173517031403175a371535371a3517351437575a3715354715371a3517153537173519741954175a391737153735175a3a351a931))).map Grid.toRows)
private def box27686_22_gram795_run0 : Option (Grid 12) := box27686_22_gram795_run0Rows.map Grid.ofRows
private theorem box27686_22_gram795_run0_eq : (box27686_22_gram773_right.bind (run row27686Orientation.signs 32 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371a35175a3507371535371a35173517031403175a371535371a3517351437575a3715354715371a3517153537173519741954175a391737153735175a3a351a931)) = box27686_22_gram795_run0 := by decide +kernel

private def box27686_22_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram795_run0.bind (run row27686Orientation.signs 32 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371))).map Grid.toRows)
private def box27686_22_gram795_run32 : Option (Grid 12) := box27686_22_gram795_run32Rows.map Grid.ofRows
private theorem box27686_22_gram795_run32_eq : (box27686_22_gram795_run0.bind (run row27686Orientation.signs 32 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371)) = box27686_22_gram795_run32 := by decide +kernel

private def box27686_22_gram795_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram795_run32.bind (run row27686Orientation.signs 26 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a3517351703150314031))).map Grid.toRows)
private def box27686_22_gram795_run64 : Option (Grid 12) := box27686_22_gram795_run64Rows.map Grid.ofRows
private theorem box27686_22_gram795_run64_eq : (box27686_22_gram795_run32.bind (run row27686Orientation.signs 26 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a3517351703150314031)) = box27686_22_gram795_run64 := by decide +kernel

private theorem box27686_22_gram795_run : box27686_22_gram773_right.bind (run row27686Orientation.signs 90 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371a35175a3507371535371a35173517031403175a371535371a3517351437575a3715354715371a3517153537173519741954175a391737153735175a3a351a931) = box27686_22_gram795_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371a35175a3507371535371a35173517031403175a371535371a3517351437575a3715354715371a3517153537173519741954175a391737153735175a3a351a931 box27686_22_gram795_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371 box27686_22_gram795_run32_eq (box27686_22_gram795_run64_eq))

private def box27686_22_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram795_run64 0 0 1 10 (175460349156690) false).map Grid.toRows)
private def box27686_22_gram795_left : Option (Grid 12) := box27686_22_gram795_leftRows.map Grid.ofRows
private theorem box27686_22_gram795_left_eq : splitChild? row27686Orientation.signs box27686_22_gram795_run64 0 0 1 10 (175460349156690) false = box27686_22_gram795_left := by decide +kernel

private def box27686_22_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram795_run64 0 0 1 10 (175460349156690) true).map Grid.toRows)
private def box27686_22_gram795_right : Option (Grid 12) := box27686_22_gram795_rightRows.map Grid.ofRows
private theorem box27686_22_gram795_right_eq : splitChild? row27686Orientation.signs box27686_22_gram795_run64 0 0 1 10 (175460349156690) true = box27686_22_gram795_right := by decide +kernel

private def box27686_22_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram795_left.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a375a370a387939873a273a0739073715354715371a35173517031403132a09740437587a375a370a38793a273907371535371a3517351a0517031403198409740))).map Grid.toRows)
private def box27686_22_gram796_run0 : Option (Grid 12) := box27686_22_gram796_run0Rows.map Grid.ofRows
private theorem box27686_22_gram796_run0_eq : (box27686_22_gram795_left.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a375a370a387939873a273a0739073715354715371a35173517031403132a09740437587a375a370a38793a273907371535371a3517351a0517031403198409740)) = box27686_22_gram796_run0 := by decide +kernel

private def box27686_22_gram796_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram796_run0.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a3))).map Grid.toRows)
private def box27686_22_gram796_run32 : Option (Grid 12) := box27686_22_gram796_run32Rows.map Grid.ofRows
private theorem box27686_22_gram796_run32_eq : (box27686_22_gram796_run0.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a3)) = box27686_22_gram796_run32 := by decide +kernel

private def box27686_22_gram796_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram796_run32.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a6536352))).map Grid.toRows)
private def box27686_22_gram796_run64 : Option (Grid 12) := box27686_22_gram796_run64Rows.map Grid.ofRows
private theorem box27686_22_gram796_run64_eq : (box27686_22_gram796_run32.bind (run row27686Orientation.signs 32 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a6536352)) = box27686_22_gram796_run64 := by decide +kernel

private def box27686_22_gram796_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram796_run64.bind (run row27686Orientation.signs 8 0xb58686b5b57385738753b3a2ba32b732))).map Grid.toRows)
private def box27686_22_gram796_run96 : Option (Grid 12) := box27686_22_gram796_run96Rows.map Grid.ofRows
private theorem box27686_22_gram796_run96_eq : (box27686_22_gram796_run64.bind (run row27686Orientation.signs 8 0xb58686b5b57385738753b3a2ba32b732)) = box27686_22_gram796_run96 := by decide +kernel

private theorem box27686_22_gram796_run : box27686_22_gram795_left.bind (run row27686Orientation.signs 104 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a375a370a387939873a273a0739073715354715371a35173517031403132a09740437587a375a370a38793a273907371535371a3517351a0517031403198409740) = box27686_22_gram796_run96 :=
  run_from_eq row27686Orientation.signs 32 72 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a375a370a387939873a273a0739073715354715371a35173517031403132a09740437587a375a370a38793a273907371535371a3517351a0517031403198409740 box27686_22_gram796_run0_eq (run_from_eq row27686Orientation.signs 32 40 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a3 box27686_22_gram796_run32_eq (run_from_eq row27686Orientation.signs 32 8 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a6536352 box27686_22_gram796_run64_eq (box27686_22_gram796_run96_eq)))

def box27686_22_gram796 : Tree 12 := .close 104 0xb58686b5b57385738753b3a2ba32b732b2617351862132a085b995b8b7a8b1a8b398b19885a791a561a5a675b26587a375a381a38793b193ba83a9739873b57395738573a273827391732173a65363525371a351735132a097406320b7a8b3a8b398a37587a375a370a38793ba83b7839873a27352735371a3517351605170315031403132a09740b39861a5437587a375a370a387939873a273a0739073715354715371a35173517031403132a09740437587a375a370a38793a273907371535371a3517351a0517031403198409740
private theorem box27686_22_gram796_checked : box27686_22_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram795_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram796_run (by decide +kernel)

private def box27686_22_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram795_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_22_gram797_run0 : Option (Grid 12) := box27686_22_gram797_run0Rows.map Grid.ofRows
private theorem box27686_22_gram797_run0_eq : (box27686_22_gram795_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_22_gram797_run0 := by decide +kernel

private theorem box27686_22_gram797_run : box27686_22_gram795_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_22_gram797_run0 :=
  box27686_22_gram797_run0_eq

def box27686_22_gram797 : Tree 12 := .close 1 0xa031
private theorem box27686_22_gram797_checked : box27686_22_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram795_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram797_run (by decide +kernel)

def box27686_22_gram795 : Tree 12 := .split 90 0x84a7a4754375705487a375a3715380a154715371a3517351a051703175a380a38493a073907371535371a351735170315031403197404375a175705498a375a3715354715371a351735170314031a940a475437575a3715354715371a3517351a051a17575a371535371a351735175a371535371a35175a3507371535371a35173517031403175a371535371a3517351437575a3715354715371a3517153537173519741954175a391737153735175a3a351a931 1 10 (175460349156690) box27686_22_gram796 box27686_22_gram797
private theorem box27686_22_gram795_checked : box27686_22_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram795_run box27686_22_gram795_left_eq box27686_22_gram795_right_eq box27686_22_gram796_checked box27686_22_gram797_checked

def box27686_22_gram773 : Tree 12 := .split 0 0x0 1 10 (162401289652454) box27686_22_gram774 box27686_22_gram795
private theorem box27686_22_gram773_checked : box27686_22_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram772_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram773_run box27686_22_gram773_left_eq box27686_22_gram773_right_eq box27686_22_gram774_checked box27686_22_gram795_checked

private def box27686_22_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram772_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_22_gram798_run0 : Option (Grid 12) := box27686_22_gram798_run0Rows.map Grid.ofRows
private theorem box27686_22_gram798_run0_eq : (box27686_22_gram772_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_22_gram798_run0 := by decide +kernel

private theorem box27686_22_gram798_run : box27686_22_gram772_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_22_gram798_run0 :=
  box27686_22_gram798_run0_eq

def box27686_22_gram798 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_22_gram798_checked : box27686_22_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram772_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram798_run (by decide +kernel)

def box27686_22_gram772 : Tree 12 := .split 0 0x0 3 7 (65826233626562) box27686_22_gram773 box27686_22_gram798
theorem box27686_22_gram772_checked : box27686_22_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram736_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram772_run box27686_22_gram772_left_eq box27686_22_gram772_right_eq box27686_22_gram773_checked box27686_22_gram798_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
