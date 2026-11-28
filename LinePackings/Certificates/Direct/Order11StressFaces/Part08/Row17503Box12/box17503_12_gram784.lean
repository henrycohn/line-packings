module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram752_right.bind (run row17503Orientation.signs 2 0x84a1a041))).map Grid.toRows)
private def box17503_12_gram784_run0 : Option (Grid 11) := box17503_12_gram784_run0Rows.map Grid.ofRows
private theorem box17503_12_gram784_run0_eq : (box17503_12_gram752_right.bind (run row17503Orientation.signs 2 0x84a1a041)) = box17503_12_gram784_run0 := by decide +kernel

private theorem box17503_12_gram784_run : box17503_12_gram752_right.bind (run row17503Orientation.signs 2 0x84a1a041) = box17503_12_gram784_run0 :=
  box17503_12_gram784_run0_eq

private def box17503_12_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram784_run0 0 0 8 10 (-125243122861796) false).map Grid.toRows)
private def box17503_12_gram784_left : Option (Grid 11) := box17503_12_gram784_leftRows.map Grid.ofRows
private theorem box17503_12_gram784_left_eq : splitChild? row17503Orientation.signs box17503_12_gram784_run0 0 0 8 10 (-125243122861796) false = box17503_12_gram784_left := by decide +kernel

private def box17503_12_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram784_run0 0 0 8 10 (-125243122861796) true).map Grid.toRows)
private def box17503_12_gram784_right : Option (Grid 11) := box17503_12_gram784_rightRows.map Grid.ofRows
private theorem box17503_12_gram784_right_eq : splitChild? row17503Orientation.signs box17503_12_gram784_run0 0 0 8 10 (-125243122861796) true = box17503_12_gram784_right := by decide +kernel

private def box17503_12_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram784_left.bind (run row17503Orientation.signs 8 0x91a490a4a981408191a882a5a28591a451a487a184a1))).map Grid.toRows)
private def box17503_12_gram785_run0 : Option (Grid 11) := box17503_12_gram785_run0Rows.map Grid.ofRows
private theorem box17503_12_gram785_run0_eq : (box17503_12_gram784_left.bind (run row17503Orientation.signs 8 0x91a490a4a981408191a882a5a28591a451a487a184a1)) = box17503_12_gram785_run0 := by decide +kernel

private def box17503_12_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram785_run0.bind (run row17503Orientation.signs 3 0x91a490a4a981))).map Grid.toRows)
private def box17503_12_gram785_run8 : Option (Grid 11) := box17503_12_gram785_run8Rows.map Grid.ofRows
private theorem box17503_12_gram785_run8_eq : (box17503_12_gram785_run0.bind (run row17503Orientation.signs 3 0x91a490a4a981)) = box17503_12_gram785_run8 := by decide +kernel

private theorem box17503_12_gram785_run : box17503_12_gram784_left.bind (run row17503Orientation.signs 11 0x91a490a4a981408191a882a5a28591a451a487a184a1) = box17503_12_gram785_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a490a4a981408191a882a5a28591a451a487a184a1 box17503_12_gram785_run0_eq (box17503_12_gram785_run8_eq)

private def box17503_12_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram785_run8 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram785_left : Option (Grid 11) := box17503_12_gram785_leftRows.map Grid.ofRows
private theorem box17503_12_gram785_left_eq : splitChild? row17503Orientation.signs box17503_12_gram785_run8 0 0 1 8 (79149352817838) false = box17503_12_gram785_left := by decide +kernel

private def box17503_12_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram785_run8 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram785_right : Option (Grid 11) := box17503_12_gram785_rightRows.map Grid.ofRows
private theorem box17503_12_gram785_right_eq : splitChild? row17503Orientation.signs box17503_12_gram785_run8 0 0 1 8 (79149352817838) true = box17503_12_gram785_right := by decide +kernel

private def box17503_12_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram785_left.bind (run row17503Orientation.signs 8 0x84909081421091a4a9802180708140818031))).map Grid.toRows)
private def box17503_12_gram786_run0 : Option (Grid 11) := box17503_12_gram786_run0Rows.map Grid.ofRows
private theorem box17503_12_gram786_run0_eq : (box17503_12_gram785_left.bind (run row17503Orientation.signs 8 0x84909081421091a4a9802180708140818031)) = box17503_12_gram786_run0 := by decide +kernel

private def box17503_12_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram786_run0.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_12_gram786_run8 : Option (Grid 11) := box17503_12_gram786_run8Rows.map Grid.ofRows
private theorem box17503_12_gram786_run8_eq : (box17503_12_gram786_run0.bind (run row17503Orientation.signs 1 0x8490)) = box17503_12_gram786_run8 := by decide +kernel

private theorem box17503_12_gram786_run : box17503_12_gram785_left.bind (run row17503Orientation.signs 9 0x84909081421091a4a9802180708140818031) = box17503_12_gram786_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x84909081421091a4a9802180708140818031 box17503_12_gram786_run0_eq (box17503_12_gram786_run8_eq)

private def box17503_12_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram786_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram786_left : Option (Grid 11) := box17503_12_gram786_leftRows.map Grid.ofRows
private theorem box17503_12_gram786_left_eq : splitChild? row17503Orientation.signs box17503_12_gram786_run8 0 0 1 10 (187378836967208) false = box17503_12_gram786_left := by decide +kernel

private def box17503_12_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram786_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram786_right : Option (Grid 11) := box17503_12_gram786_rightRows.map Grid.ofRows
private theorem box17503_12_gram786_right_eq : splitChild? row17503Orientation.signs box17503_12_gram786_run8 0 0 1 10 (187378836967208) true = box17503_12_gram786_right := by decide +kernel

private def box17503_12_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram786_left.bind (run row17503Orientation.signs 8 0x92a1a253321053a860524281408150a884a142a1a381a071))).map Grid.toRows)
private def box17503_12_gram787_run0 : Option (Grid 11) := box17503_12_gram787_run0Rows.map Grid.ofRows
private theorem box17503_12_gram787_run0_eq : (box17503_12_gram786_left.bind (run row17503Orientation.signs 8 0x92a1a253321053a860524281408150a884a142a1a381a071)) = box17503_12_gram787_run0 := by decide +kernel

private def box17503_12_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram787_run0.bind (run row17503Orientation.signs 4 0x92a1a253321053a8))).map Grid.toRows)
private def box17503_12_gram787_run8 : Option (Grid 11) := box17503_12_gram787_run8Rows.map Grid.ofRows
private theorem box17503_12_gram787_run8_eq : (box17503_12_gram787_run0.bind (run row17503Orientation.signs 4 0x92a1a253321053a8)) = box17503_12_gram787_run8 := by decide +kernel

private theorem box17503_12_gram787_run : box17503_12_gram786_left.bind (run row17503Orientation.signs 12 0x92a1a253321053a860524281408150a884a142a1a381a071) = box17503_12_gram787_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x92a1a253321053a860524281408150a884a142a1a381a071 box17503_12_gram787_run0_eq (box17503_12_gram787_run8_eq)

private def box17503_12_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram787_run8 0 0 8 10 (-137670265682879) false).map Grid.toRows)
private def box17503_12_gram787_left : Option (Grid 11) := box17503_12_gram787_leftRows.map Grid.ofRows
private theorem box17503_12_gram787_left_eq : splitChild? row17503Orientation.signs box17503_12_gram787_run8 0 0 8 10 (-137670265682879) false = box17503_12_gram787_left := by decide +kernel

private def box17503_12_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram787_run8 0 0 8 10 (-137670265682879) true).map Grid.toRows)
private def box17503_12_gram787_right : Option (Grid 11) := box17503_12_gram787_rightRows.map Grid.ofRows
private theorem box17503_12_gram787_right_eq : splitChild? row17503Orientation.signs box17503_12_gram787_run8 0 0 8 10 (-137670265682879) true = box17503_12_gram787_right := by decide +kernel

private def box17503_12_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram787_left.bind (run row17503Orientation.signs 8 0x842042964081648086a782a587a184a192a1a980))).map Grid.toRows)
private def box17503_12_gram788_run0 : Option (Grid 11) := box17503_12_gram788_run0Rows.map Grid.ofRows
private theorem box17503_12_gram788_run0_eq : (box17503_12_gram787_left.bind (run row17503Orientation.signs 8 0x842042964081648086a782a587a184a192a1a980)) = box17503_12_gram788_run0 := by decide +kernel

private def box17503_12_gram788_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram788_run0.bind (run row17503Orientation.signs 2 0x84204296))).map Grid.toRows)
private def box17503_12_gram788_run8 : Option (Grid 11) := box17503_12_gram788_run8Rows.map Grid.ofRows
private theorem box17503_12_gram788_run8_eq : (box17503_12_gram788_run0.bind (run row17503Orientation.signs 2 0x84204296)) = box17503_12_gram788_run8 := by decide +kernel

private theorem box17503_12_gram788_run : box17503_12_gram787_left.bind (run row17503Orientation.signs 10 0x842042964081648086a782a587a184a192a1a980) = box17503_12_gram788_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x842042964081648086a782a587a184a192a1a980 box17503_12_gram788_run0_eq (box17503_12_gram788_run8_eq)

def box17503_12_gram788 : Tree 11 := .close 10 0x842042964081648086a782a587a184a192a1a980
private theorem box17503_12_gram788_checked : box17503_12_gram788.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram787_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram788_run (by decide +kernel)

private def box17503_12_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram787_right.bind (run row17503Orientation.signs 8 0xa142218082404296a285928182a0648086a7a081))).map Grid.toRows)
private def box17503_12_gram789_run0 : Option (Grid 11) := box17503_12_gram789_run0Rows.map Grid.ofRows
private theorem box17503_12_gram789_run0_eq : (box17503_12_gram787_right.bind (run row17503Orientation.signs 8 0xa142218082404296a285928182a0648086a7a081)) = box17503_12_gram789_run0 := by decide +kernel

private def box17503_12_gram789_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram789_run0.bind (run row17503Orientation.signs 2 0xa1422180))).map Grid.toRows)
private def box17503_12_gram789_run8 : Option (Grid 11) := box17503_12_gram789_run8Rows.map Grid.ofRows
private theorem box17503_12_gram789_run8_eq : (box17503_12_gram789_run0.bind (run row17503Orientation.signs 2 0xa1422180)) = box17503_12_gram789_run8 := by decide +kernel

private theorem box17503_12_gram789_run : box17503_12_gram787_right.bind (run row17503Orientation.signs 10 0xa142218082404296a285928182a0648086a7a081) = box17503_12_gram789_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa142218082404296a285928182a0648086a7a081 box17503_12_gram789_run0_eq (box17503_12_gram789_run8_eq)

def box17503_12_gram789 : Tree 11 := .close 10 0xa142218082404296a285928182a0648086a7a081
private theorem box17503_12_gram789_checked : box17503_12_gram789.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram787_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram789_run (by decide +kernel)

def box17503_12_gram787 : Tree 11 := .split 12 0x92a1a253321053a860524281408150a884a142a1a381a071 8 10 (-137670265682879) box17503_12_gram788 box17503_12_gram789
private theorem box17503_12_gram787_checked : box17503_12_gram787.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram786_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram787_run box17503_12_gram787_left_eq box17503_12_gram787_right_eq box17503_12_gram788_checked box17503_12_gram789_checked

private def box17503_12_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram786_right.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a897837183867387a184a142a1a271a041a031))).map Grid.toRows)
private def box17503_12_gram790_run0 : Option (Grid 11) := box17503_12_gram790_run0Rows.map Grid.ofRows
private theorem box17503_12_gram790_run0_eq : (box17503_12_gram786_right.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a897837183867387a184a142a1a271a041a031)) = box17503_12_gram790_run0 := by decide +kernel

private def box17503_12_gram790_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram790_run0.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a89783))).map Grid.toRows)
private def box17503_12_gram790_run8 : Option (Grid 11) := box17503_12_gram790_run8Rows.map Grid.ofRows
private theorem box17503_12_gram790_run8_eq : (box17503_12_gram790_run0.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a89783)) = box17503_12_gram790_run8 := by decide +kernel

private def box17503_12_gram790_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram790_run8.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194))).map Grid.toRows)
private def box17503_12_gram790_run16 : Option (Grid 11) := box17503_12_gram790_run16Rows.map Grid.ofRows
private theorem box17503_12_gram790_run16_eq : (box17503_12_gram790_run8.bind (run row17503Orientation.signs 8 0x729197617261618021808240612086a7429691a46194)) = box17503_12_gram790_run16 := by decide +kernel

private def box17503_12_gram790_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram790_run16.bind (run row17503Orientation.signs 3 0x729197617261))).map Grid.toRows)
private def box17503_12_gram790_run24 : Option (Grid 11) := box17503_12_gram790_run24Rows.map Grid.ofRows
private theorem box17503_12_gram790_run24_eq : (box17503_12_gram790_run16.bind (run row17503Orientation.signs 3 0x729197617261)) = box17503_12_gram790_run24 := by decide +kernel

private theorem box17503_12_gram790_run : box17503_12_gram786_right.bind (run row17503Orientation.signs 27 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a897837183867387a184a142a1a271a041a031) = box17503_12_gram790_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a897837183867387a184a142a1a271a041a031 box17503_12_gram790_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a89783 box17503_12_gram790_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x729197617261618021808240612086a7429691a46194 box17503_12_gram790_run16_eq (box17503_12_gram790_run24_eq)))

def box17503_12_gram790 : Tree 11 := .close 27 0x729197617261618021808240612086a7429691a46194608460529271a980648091a850a897837183867387a184a142a1a271a041a031
private theorem box17503_12_gram790_checked : box17503_12_gram790.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram786_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram790_run (by decide +kernel)

def box17503_12_gram786 : Tree 11 := .split 9 0x84909081421091a4a9802180708140818031 1 10 (187378836967208) box17503_12_gram787 box17503_12_gram790
private theorem box17503_12_gram786_checked : box17503_12_gram786.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram785_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram786_run box17503_12_gram786_left_eq box17503_12_gram786_right_eq box17503_12_gram787_checked box17503_12_gram790_checked

private def box17503_12_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram785_right.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4718387a184a1a981a381a08190818031))).map Grid.toRows)
private def box17503_12_gram791_run0 : Option (Grid 11) := box17503_12_gram791_run0Rows.map Grid.ofRows
private theorem box17503_12_gram791_run0_eq : (box17503_12_gram785_right.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4718387a184a1a981a381a08190818031)) = box17503_12_gram791_run0 := by decide +kernel

private def box17503_12_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run0.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4))).map Grid.toRows)
private def box17503_12_gram791_run8 : Option (Grid 11) := box17503_12_gram791_run8Rows.map Grid.ofRows
private theorem box17503_12_gram791_run8_eq : (box17503_12_gram791_run0.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4)) = box17503_12_gram791_run8 := by decide +kernel

private def box17503_12_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run8.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a371))).map Grid.toRows)
private def box17503_12_gram791_run16 : Option (Grid 11) := box17503_12_gram791_run16Rows.map Grid.ofRows
private theorem box17503_12_gram791_run16_eq : (box17503_12_gram791_run8.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a371)) = box17503_12_gram791_run16 := by decide +kernel

private def box17503_12_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run16.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a3))).map Grid.toRows)
private def box17503_12_gram791_run24 : Option (Grid 11) := box17503_12_gram791_run24Rows.map Grid.ofRows
private theorem box17503_12_gram791_run24_eq : (box17503_12_gram791_run16.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a3)) = box17503_12_gram791_run24 := by decide +kernel

private def box17503_12_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run24.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a386719271))).map Grid.toRows)
private def box17503_12_gram791_run32 : Option (Grid 11) := box17503_12_gram791_run32Rows.map Grid.ofRows
private theorem box17503_12_gram791_run32_eq : (box17503_12_gram791_run24.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a386719271)) = box17503_12_gram791_run32 := by decide +kernel

private def box17503_12_gram791_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run32.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480))).map Grid.toRows)
private def box17503_12_gram791_run40 : Option (Grid 11) := box17503_12_gram791_run40Rows.map Grid.ofRows
private theorem box17503_12_gram791_run40_eq : (box17503_12_gram791_run32.bind (run row17503Orientation.signs 8 0xa4212180824021304296a28592a3a253425342516480)) = box17503_12_gram791_run40 := by decide +kernel

private def box17503_12_gram791_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram791_run40.bind (run row17503Orientation.signs 3 0xa42121808240))).map Grid.toRows)
private def box17503_12_gram791_run48 : Option (Grid 11) := box17503_12_gram791_run48Rows.map Grid.ofRows
private theorem box17503_12_gram791_run48_eq : (box17503_12_gram791_run40.bind (run row17503Orientation.signs 3 0xa42121808240)) = box17503_12_gram791_run48 := by decide +kernel

private theorem box17503_12_gram791_run : box17503_12_gram785_right.bind (run row17503Orientation.signs 51 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4718387a184a1a981a381a08190818031) = box17503_12_gram791_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4718387a184a1a981a381a08190818031 box17503_12_gram791_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4 box17503_12_gram791_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a371 box17503_12_gram791_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a3 box17503_12_gram791_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a386719271 box17503_12_gram791_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa4212180824021304296a28592a3a253425342516480 box17503_12_gram791_run40_eq (box17503_12_gram791_run48_eq))))))

def box17503_12_gram791 : Tree 11 := .close 51 0xa4212180824021304296a28592a3a253425342516480824032405198429695a354a3867192714251a980648053a8519891a4619495a354a354a197819381438190814081a3718490a980648053a891a851a886a791a4718387a184a1a981a381a08190818031
private theorem box17503_12_gram791_checked : box17503_12_gram791.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram785_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram791_run (by decide +kernel)

def box17503_12_gram785 : Tree 11 := .split 11 0x91a490a4a981408191a882a5a28591a451a487a184a1 1 8 (79149352817838) box17503_12_gram786 box17503_12_gram791
private theorem box17503_12_gram785_checked : box17503_12_gram785.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram784_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram785_run box17503_12_gram785_left_eq box17503_12_gram785_right_eq box17503_12_gram786_checked box17503_12_gram791_checked

private def box17503_12_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram784_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4))).map Grid.toRows)
private def box17503_12_gram792_run0 : Option (Grid 11) := box17503_12_gram792_run0Rows.map Grid.ofRows
private theorem box17503_12_gram792_run0_eq : (box17503_12_gram784_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4)) = box17503_12_gram792_run0 := by decide +kernel

private theorem box17503_12_gram792_run : box17503_12_gram784_right.bind (run row17503Orientation.signs 5 0x91a4a98191a4a98191a4) = box17503_12_gram792_run0 :=
  box17503_12_gram792_run0_eq

private def box17503_12_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram792_run0 0 0 1 8 (79149352817838) false).map Grid.toRows)
private def box17503_12_gram792_left : Option (Grid 11) := box17503_12_gram792_leftRows.map Grid.ofRows
private theorem box17503_12_gram792_left_eq : splitChild? row17503Orientation.signs box17503_12_gram792_run0 0 0 1 8 (79149352817838) false = box17503_12_gram792_left := by decide +kernel

private def box17503_12_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram792_run0 0 0 1 8 (79149352817838) true).map Grid.toRows)
private def box17503_12_gram792_right : Option (Grid 11) := box17503_12_gram792_rightRows.map Grid.ofRows
private theorem box17503_12_gram792_right_eq : splitChild? row17503Orientation.signs box17503_12_gram792_run0 0 0 1 8 (79149352817838) true = box17503_12_gram792_right := by decide +kernel

private def box17503_12_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram792_left.bind (run row17503Orientation.signs 8 0x9781908191a4a9809081904191a4a9817081408187318031))).map Grid.toRows)
private def box17503_12_gram793_run0 : Option (Grid 11) := box17503_12_gram793_run0Rows.map Grid.ofRows
private theorem box17503_12_gram793_run0_eq : (box17503_12_gram792_left.bind (run row17503Orientation.signs 8 0x9781908191a4a9809081904191a4a9817081408187318031)) = box17503_12_gram793_run0 := by decide +kernel

private def box17503_12_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram793_run0.bind (run row17503Orientation.signs 4 0x9781908191a4a980))).map Grid.toRows)
private def box17503_12_gram793_run8 : Option (Grid 11) := box17503_12_gram793_run8Rows.map Grid.ofRows
private theorem box17503_12_gram793_run8_eq : (box17503_12_gram793_run0.bind (run row17503Orientation.signs 4 0x9781908191a4a980)) = box17503_12_gram793_run8 := by decide +kernel

private theorem box17503_12_gram793_run : box17503_12_gram792_left.bind (run row17503Orientation.signs 12 0x9781908191a4a9809081904191a4a9817081408187318031) = box17503_12_gram793_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9781908191a4a9809081904191a4a9817081408187318031 box17503_12_gram793_run0_eq (box17503_12_gram793_run8_eq)

private def box17503_12_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram793_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram793_left : Option (Grid 11) := box17503_12_gram793_leftRows.map Grid.ofRows
private theorem box17503_12_gram793_left_eq : splitChild? row17503Orientation.signs box17503_12_gram793_run8 0 0 1 10 (187378836967208) false = box17503_12_gram793_left := by decide +kernel

private def box17503_12_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram793_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram793_right : Option (Grid 11) := box17503_12_gram793_rightRows.map Grid.ofRows
private theorem box17503_12_gram793_right_eq : splitChild? row17503Orientation.signs box17503_12_gram793_run8 0 0 1 10 (187378836967208) true = box17503_12_gram793_right := by decide +kernel

private def box17503_12_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram793_left.bind (run row17503Orientation.signs 8 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052908182a0a25050a891a4a081a071a980))).map Grid.toRows)
private def box17503_12_gram794_run0 : Option (Grid 11) := box17503_12_gram794_run0Rows.map Grid.ofRows
private theorem box17503_12_gram794_run0_eq : (box17503_12_gram793_left.bind (run row17503Orientation.signs 8 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052908182a0a25050a891a4a081a071a980)) = box17503_12_gram794_run0 := by decide +kernel

private def box17503_12_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram794_run0.bind (run row17503Orientation.signs 8 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052))).map Grid.toRows)
private def box17503_12_gram794_run8 : Option (Grid 11) := box17503_12_gram794_run8Rows.map Grid.ofRows
private theorem box17503_12_gram794_run8_eq : (box17503_12_gram794_run0.bind (run row17503Orientation.signs 8 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052)) = box17503_12_gram794_run8 := by decide +kernel

private def box17503_12_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram794_run8.bind (run row17503Orientation.signs 7 0x90a292a19081a94191a491a221a0))).map Grid.toRows)
private def box17503_12_gram794_run16 : Option (Grid 11) := box17503_12_gram794_run16Rows.map Grid.ofRows
private theorem box17503_12_gram794_run16_eq : (box17503_12_gram794_run8.bind (run row17503Orientation.signs 7 0x90a292a19081a94191a491a221a0)) = box17503_12_gram794_run16 := by decide +kernel

private theorem box17503_12_gram794_run : box17503_12_gram793_left.bind (run row17503Orientation.signs 23 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052908182a0a25050a891a4a081a071a980) = box17503_12_gram794_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052908182a0a25050a891a4a081a071a980 box17503_12_gram794_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052 box17503_12_gram794_run8_eq (box17503_12_gram794_run16_eq))

def box17503_12_gram794 : Tree 11 := .close 23 0x90a292a19081a94191a491a221a0a920a28592a182a021a09076a2856052908182a0a25050a891a4a081a071a980
private theorem box17503_12_gram794_checked : box17503_12_gram794.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram793_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram794_run (by decide +kernel)

private def box17503_12_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram793_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980a31050a886a787a184a1a081a041a031))).map Grid.toRows)
private def box17503_12_gram795_run0 : Option (Grid 11) := box17503_12_gram795_run0Rows.map Grid.ofRows
private theorem box17503_12_gram795_run0_eq : (box17503_12_gram793_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980a31050a886a787a184a1a081a041a031)) = box17503_12_gram795_run0 := by decide +kernel

private def box17503_12_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram795_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980))).map Grid.toRows)
private def box17503_12_gram795_run8 : Option (Grid 11) := box17503_12_gram795_run8Rows.map Grid.ofRows
private theorem box17503_12_gram795_run8_eq : (box17503_12_gram795_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980)) = box17503_12_gram795_run8 := by decide +kernel

private def box17503_12_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram795_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a28590814081))).map Grid.toRows)
private def box17503_12_gram795_run16 : Option (Grid 11) := box17503_12_gram795_run16Rows.map Grid.ofRows
private theorem box17503_12_gram795_run16_eq : (box17503_12_gram795_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a28590814081)) = box17503_12_gram795_run16 := by decide +kernel

private def box17503_12_gram795_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram795_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a14081))).map Grid.toRows)
private def box17503_12_gram795_run24 : Option (Grid 11) := box17503_12_gram795_run24Rows.map Grid.ofRows
private theorem box17503_12_gram795_run24_eq : (box17503_12_gram795_run16.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a25393816480824032404310429692a14081)) = box17503_12_gram795_run24 := by decide +kernel

private def box17503_12_gram795_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram795_run24.bind (run row17503Orientation.signs 5 0xa2404296a28592a3a253))).map Grid.toRows)
private def box17503_12_gram795_run32 : Option (Grid 11) := box17503_12_gram795_run32Rows.map Grid.ofRows
private theorem box17503_12_gram795_run32_eq : (box17503_12_gram795_run24.bind (run row17503Orientation.signs 5 0xa2404296a28592a3a253)) = box17503_12_gram795_run32 := by decide +kernel

private theorem box17503_12_gram795_run : box17503_12_gram793_right.bind (run row17503Orientation.signs 37 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980a31050a886a787a184a1a081a041a031) = box17503_12_gram795_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980a31050a886a787a184a1a081a041a031 box17503_12_gram795_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980 box17503_12_gram795_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a28590814081 box17503_12_gram795_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa2404296a28592a3a25393816480824032404310429692a14081 box17503_12_gram795_run24_eq (box17503_12_gram795_run32_eq))))

def box17503_12_gram795 : Tree 11 := .close 37 0xa2404296a28592a3a25393816480824032404310429692a1408142a021a08490a9806480a2859081408182a0849053a8a28591a4605282a0a980a31050a886a787a184a1a081a041a031
private theorem box17503_12_gram795_checked : box17503_12_gram795.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram793_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram795_run (by decide +kernel)

def box17503_12_gram793 : Tree 11 := .split 12 0x9781908191a4a9809081904191a4a9817081408187318031 1 10 (187378836967208) box17503_12_gram794 box17503_12_gram795
private theorem box17503_12_gram793_checked : box17503_12_gram793.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram792_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram793_run box17503_12_gram793_left_eq box17503_12_gram793_right_eq box17503_12_gram794_checked box17503_12_gram795_checked

private def box17503_12_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram792_right.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a981904191a891a487a1a98140818031))).map Grid.toRows)
private def box17503_12_gram796_run0 : Option (Grid 11) := box17503_12_gram796_run0Rows.map Grid.ofRows
private theorem box17503_12_gram796_run0_eq : (box17503_12_gram792_right.bind (run row17503Orientation.signs 8 0x908191a4a980908191a4a981904191a891a487a1a98140818031)) = box17503_12_gram796_run0 := by decide +kernel

private def box17503_12_gram796_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram796_run0.bind (run row17503Orientation.signs 5 0x908191a4a980908191a4))).map Grid.toRows)
private def box17503_12_gram796_run8 : Option (Grid 11) := box17503_12_gram796_run8Rows.map Grid.ofRows
private theorem box17503_12_gram796_run8_eq : (box17503_12_gram796_run0.bind (run row17503Orientation.signs 5 0x908191a4a980908191a4)) = box17503_12_gram796_run8 := by decide +kernel

private theorem box17503_12_gram796_run : box17503_12_gram792_right.bind (run row17503Orientation.signs 13 0x908191a4a980908191a4a981904191a891a487a1a98140818031) = box17503_12_gram796_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x908191a4a980908191a4a981904191a891a487a1a98140818031 box17503_12_gram796_run0_eq (box17503_12_gram796_run8_eq)

private def box17503_12_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram796_run8 0 0 1 10 (187378836967208) false).map Grid.toRows)
private def box17503_12_gram796_left : Option (Grid 11) := box17503_12_gram796_leftRows.map Grid.ofRows
private theorem box17503_12_gram796_left_eq : splitChild? row17503Orientation.signs box17503_12_gram796_run8 0 0 1 10 (187378836967208) false = box17503_12_gram796_left := by decide +kernel

private def box17503_12_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram796_run8 0 0 1 10 (187378836967208) true).map Grid.toRows)
private def box17503_12_gram796_right : Option (Grid 11) := box17503_12_gram796_rightRows.map Grid.ofRows
private theorem box17503_12_gram796_right_eq : splitChild? row17503Orientation.signs box17503_12_gram796_run8 0 0 1 10 (187378836967208) true = box17503_12_gram796_right := by decide +kernel

private def box17503_12_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram796_left.bind (run row17503Orientation.signs 5 0xa980908191a4a031a980))).map Grid.toRows)
private def box17503_12_gram797_run0 : Option (Grid 11) := box17503_12_gram797_run0Rows.map Grid.ofRows
private theorem box17503_12_gram797_run0_eq : (box17503_12_gram796_left.bind (run row17503Orientation.signs 5 0xa980908191a4a031a980)) = box17503_12_gram797_run0 := by decide +kernel

private theorem box17503_12_gram797_run : box17503_12_gram796_left.bind (run row17503Orientation.signs 5 0xa980908191a4a031a980) = box17503_12_gram797_run0 :=
  box17503_12_gram797_run0_eq

private def box17503_12_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram797_run0 0 0 8 10 (-112815980040714) false).map Grid.toRows)
private def box17503_12_gram797_left : Option (Grid 11) := box17503_12_gram797_leftRows.map Grid.ofRows
private theorem box17503_12_gram797_left_eq : splitChild? row17503Orientation.signs box17503_12_gram797_run0 0 0 8 10 (-112815980040714) false = box17503_12_gram797_left := by decide +kernel

private def box17503_12_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram797_run0 0 0 8 10 (-112815980040714) true).map Grid.toRows)
private def box17503_12_gram797_right : Option (Grid 11) := box17503_12_gram797_rightRows.map Grid.ofRows
private theorem box17503_12_gram797_right_eq : splitChild? row17503Orientation.signs box17503_12_gram797_run0 0 0 8 10 (-112815980040714) true = box17503_12_gram797_right := by decide +kernel

private def box17503_12_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram797_left.bind (run row17503Orientation.signs 6 0x53a891a886a782a587a184a1))).map Grid.toRows)
private def box17503_12_gram798_run0 : Option (Grid 11) := box17503_12_gram798_run0Rows.map Grid.ofRows
private theorem box17503_12_gram798_run0_eq : (box17503_12_gram797_left.bind (run row17503Orientation.signs 6 0x53a891a886a782a587a184a1)) = box17503_12_gram798_run0 := by decide +kernel

private theorem box17503_12_gram798_run : box17503_12_gram797_left.bind (run row17503Orientation.signs 6 0x53a891a886a782a587a184a1) = box17503_12_gram798_run0 :=
  box17503_12_gram798_run0_eq

private def box17503_12_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram798_run0 0 0 1 8 (91215015514883) false).map Grid.toRows)
private def box17503_12_gram798_left : Option (Grid 11) := box17503_12_gram798_leftRows.map Grid.ofRows
private theorem box17503_12_gram798_left_eq : splitChild? row17503Orientation.signs box17503_12_gram798_run0 0 0 1 8 (91215015514883) false = box17503_12_gram798_left := by decide +kernel

private def box17503_12_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram798_run0 0 0 1 8 (91215015514883) true).map Grid.toRows)
private def box17503_12_gram798_right : Option (Grid 11) := box17503_12_gram798_rightRows.map Grid.ofRows
private theorem box17503_12_gram798_right_eq : splitChild? row17503Orientation.signs box17503_12_gram798_run0 0 0 1 8 (91215015514883) true = box17503_12_gram798_right := by decide +kernel

private def box17503_12_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram798_left.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a384a19781a3819381a081408180318490a980))).map Grid.toRows)
private def box17503_12_gram799_run0 : Option (Grid 11) := box17503_12_gram799_run0Rows.map Grid.ofRows
private theorem box17503_12_gram799_run0_eq : (box17503_12_gram798_left.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a384a19781a3819381a081408180318490a980)) = box17503_12_gram799_run0 := by decide +kernel

private def box17503_12_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram799_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a384a1))).map Grid.toRows)
private def box17503_12_gram799_run8 : Option (Grid 11) := box17503_12_gram799_run8Rows.map Grid.ofRows
private theorem box17503_12_gram799_run8_eq : (box17503_12_gram799_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a384a1)) = box17503_12_gram799_run8 := by decide +kernel

private def box17503_12_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram799_run8.bind (run row17503Orientation.signs 6 0x906260529081927121802150))).map Grid.toRows)
private def box17503_12_gram799_run16 : Option (Grid 11) := box17503_12_gram799_run16Rows.map Grid.ofRows
private theorem box17503_12_gram799_run16_eq : (box17503_12_gram799_run8.bind (run row17503Orientation.signs 6 0x906260529081927121802150)) = box17503_12_gram799_run16 := by decide +kernel

private theorem box17503_12_gram799_run : box17503_12_gram798_left.bind (run row17503Orientation.signs 22 0x906260529081927121802150652051a850a8519891a4608495a384a19781a3819381a081408180318490a980) = box17503_12_gram799_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x906260529081927121802150652051a850a8519891a4608495a384a19781a3819381a081408180318490a980 box17503_12_gram799_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x906260529081927121802150652051a850a8519891a4608495a384a1 box17503_12_gram799_run8_eq (box17503_12_gram799_run16_eq))

def box17503_12_gram799 : Tree 11 := .close 22 0x906260529081927121802150652051a850a8519891a4608495a384a19781a3819381a081408180318490a980
private theorem box17503_12_gram799_checked : box17503_12_gram799.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram798_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram799_run (by decide +kernel)

private def box17503_12_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram798_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a3718384a1a9819781a3819381a08140818031))).map Grid.toRows)
private def box17503_12_gram800_run0 : Option (Grid 11) := box17503_12_gram800_run0Rows.map Grid.ofRows
private theorem box17503_12_gram800_run0_eq : (box17503_12_gram798_right.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a3718384a1a9819781a3819381a08140818031)) = box17503_12_gram800_run0 := by decide +kernel

private def box17503_12_gram800_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram800_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a37183))).map Grid.toRows)
private def box17503_12_gram800_run8 : Option (Grid 11) := box17503_12_gram800_run8Rows.map Grid.ofRows
private theorem box17503_12_gram800_run8_eq : (box17503_12_gram800_run0.bind (run row17503Orientation.signs 8 0x906260529081927121802150652051a850a8519891a4608495a37183)) = box17503_12_gram800_run8 := by decide +kernel

private def box17503_12_gram800_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram800_run8.bind (run row17503Orientation.signs 6 0x906260529081927121802150))).map Grid.toRows)
private def box17503_12_gram800_run16 : Option (Grid 11) := box17503_12_gram800_run16Rows.map Grid.ofRows
private theorem box17503_12_gram800_run16_eq : (box17503_12_gram800_run8.bind (run row17503Orientation.signs 6 0x906260529081927121802150)) = box17503_12_gram800_run16 := by decide +kernel

private theorem box17503_12_gram800_run : box17503_12_gram798_right.bind (run row17503Orientation.signs 22 0x906260529081927121802150652051a850a8519891a4608495a3718384a1a9819781a3819381a08140818031) = box17503_12_gram800_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x906260529081927121802150652051a850a8519891a4608495a3718384a1a9819781a3819381a08140818031 box17503_12_gram800_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x906260529081927121802150652051a850a8519891a4608495a37183 box17503_12_gram800_run8_eq (box17503_12_gram800_run16_eq))

def box17503_12_gram800 : Tree 11 := .close 22 0x906260529081927121802150652051a850a8519891a4608495a3718384a1a9819781a3819381a08140818031
private theorem box17503_12_gram800_checked : box17503_12_gram800.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram798_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram800_run (by decide +kernel)

def box17503_12_gram798 : Tree 11 := .split 6 0x53a891a886a782a587a184a1 1 8 (91215015514883) box17503_12_gram799 box17503_12_gram800
private theorem box17503_12_gram798_checked : box17503_12_gram798.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram797_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram798_run box17503_12_gram798_left_eq box17503_12_gram798_right_eq box17503_12_gram799_checked box17503_12_gram800_checked

private def box17503_12_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram797_right.bind (run row17503Orientation.signs 8 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a2856052408182a091a850a886a784a1a081))).map Grid.toRows)
private def box17503_12_gram801_run0 : Option (Grid 11) := box17503_12_gram801_run0Rows.map Grid.ofRows
private theorem box17503_12_gram801_run0_eq : (box17503_12_gram797_right.bind (run row17503Orientation.signs 8 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a2856052408182a091a850a886a784a1a081)) = box17503_12_gram801_run0 := by decide +kernel

private def box17503_12_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram801_run0.bind (run row17503Orientation.signs 8 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a285))).map Grid.toRows)
private def box17503_12_gram801_run8 : Option (Grid 11) := box17503_12_gram801_run8Rows.map Grid.ofRows
private theorem box17503_12_gram801_run8_eq : (box17503_12_gram801_run0.bind (run row17503Orientation.signs 8 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a285)) = box17503_12_gram801_run8 := by decide +kernel

private def box17503_12_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram801_run8.bind (run row17503Orientation.signs 7 0x20a882a5a042a24082404296a285))).map Grid.toRows)
private def box17503_12_gram801_run16 : Option (Grid 11) := box17503_12_gram801_run16Rows.map Grid.ofRows
private theorem box17503_12_gram801_run16_eq : (box17503_12_gram801_run8.bind (run row17503Orientation.signs 7 0x20a882a5a042a24082404296a285)) = box17503_12_gram801_run16 := by decide +kernel

private theorem box17503_12_gram801_run : box17503_12_gram797_right.bind (run row17503Orientation.signs 23 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a2856052408182a091a850a886a784a1a081) = box17503_12_gram801_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a2856052408182a091a850a886a784a1a081 box17503_12_gram801_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a285 box17503_12_gram801_run8_eq (box17503_12_gram801_run16_eq))

def box17503_12_gram801 : Tree 11 := .close 23 0x20a882a5a042a24082404296a28592a182a042a021a06480a28582a0a2856052408182a091a850a886a784a1a081
private theorem box17503_12_gram801_checked : box17503_12_gram801.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram797_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram801_run (by decide +kernel)

def box17503_12_gram797 : Tree 11 := .split 5 0xa980908191a4a031a980 8 10 (-112815980040714) box17503_12_gram798 box17503_12_gram801
private theorem box17503_12_gram797_checked : box17503_12_gram797.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram796_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram797_run box17503_12_gram797_left_eq box17503_12_gram797_right_eq box17503_12_gram798_checked box17503_12_gram801_checked

private def box17503_12_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram796_right.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a850a886a791a4718387a184a1a041a031))).map Grid.toRows)
private def box17503_12_gram802_run0 : Option (Grid 11) := box17503_12_gram802_run0Rows.map Grid.ofRows
private theorem box17503_12_gram802_run0_eq : (box17503_12_gram796_right.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a850a886a791a4718387a184a1a041a031)) = box17503_12_gram802_run0 := by decide +kernel

private def box17503_12_gram802_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram802_run0.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a8))).map Grid.toRows)
private def box17503_12_gram802_run8 : Option (Grid 11) := box17503_12_gram802_run8Rows.map Grid.ofRows
private theorem box17503_12_gram802_run8_eq : (box17503_12_gram802_run0.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a8)) = box17503_12_gram802_run8 := by decide +kernel

private def box17503_12_gram802_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram802_run8.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084))).map Grid.toRows)
private def box17503_12_gram802_run16 : Option (Grid 11) := box17503_12_gram802_run16Rows.map Grid.ofRows
private theorem box17503_12_gram802_run16_eq : (box17503_12_gram802_run8.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084)) = box17503_12_gram802_run16 := by decide +kernel

private def box17503_12_gram802_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram802_run16.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490))).map Grid.toRows)
private def box17503_12_gram802_run24 : Option (Grid 11) := box17503_12_gram802_run24Rows.map Grid.ofRows
private theorem box17503_12_gram802_run24_eq : (box17503_12_gram802_run16.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490)) = box17503_12_gram802_run24 := by decide +kernel

private def box17503_12_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram802_run24.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a46094))).map Grid.toRows)
private def box17503_12_gram802_run32 : Option (Grid 11) := box17503_12_gram802_run32Rows.map Grid.ofRows
private theorem box17503_12_gram802_run32_eq : (box17503_12_gram802_run24.bind (run row17503Orientation.signs 8 0x9062908192a0a940a24042964096a28591a46094)) = box17503_12_gram802_run32 := by decide +kernel

private def box17503_12_gram802_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram802_run32.bind (run row17503Orientation.signs 2 0x90629081))).map Grid.toRows)
private def box17503_12_gram802_run40 : Option (Grid 11) := box17503_12_gram802_run40Rows.map Grid.ofRows
private theorem box17503_12_gram802_run40_eq : (box17503_12_gram802_run32.bind (run row17503Orientation.signs 2 0x90629081)) = box17503_12_gram802_run40 := by decide +kernel

private theorem box17503_12_gram802_run : box17503_12_gram796_right.bind (run row17503Orientation.signs 42 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a850a886a791a4718387a184a1a041a031) = box17503_12_gram802_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a850a886a791a4718387a184a1a041a031 box17503_12_gram802_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a8 box17503_12_gram802_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084 box17503_12_gram802_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490 box17503_12_gram802_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x9062908192a0a940a24042964096a28591a46094 box17503_12_gram802_run32_eq (box17503_12_gram802_run40_eq)))))

def box17503_12_gram802 : Tree 11 := .close 42 0x9062908192a0a940a24042964096a28591a4609490629081608140819271976182a08490a980648061806120a28591a461946084605297819081408182a0a980648091a850a886a791a4718387a184a1a041a031
private theorem box17503_12_gram802_checked : box17503_12_gram802.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram796_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram802_run (by decide +kernel)

def box17503_12_gram796 : Tree 11 := .split 13 0x908191a4a980908191a4a981904191a891a487a1a98140818031 1 10 (187378836967208) box17503_12_gram797 box17503_12_gram802
private theorem box17503_12_gram796_checked : box17503_12_gram796.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram792_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram796_run box17503_12_gram796_left_eq box17503_12_gram796_right_eq box17503_12_gram797_checked box17503_12_gram802_checked

def box17503_12_gram792 : Tree 11 := .split 5 0x91a4a98191a4a98191a4 1 8 (79149352817838) box17503_12_gram793 box17503_12_gram796
private theorem box17503_12_gram792_checked : box17503_12_gram792.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram784_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram792_run box17503_12_gram792_left_eq box17503_12_gram792_right_eq box17503_12_gram793_checked box17503_12_gram796_checked

def box17503_12_gram784 : Tree 11 := .split 2 0x84a1a041 8 10 (-125243122861796) box17503_12_gram785 box17503_12_gram792
theorem box17503_12_gram784_checked : box17503_12_gram784.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram752_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram784_run box17503_12_gram784_left_eq box17503_12_gram784_right_eq box17503_12_gram785_checked box17503_12_gram792_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
