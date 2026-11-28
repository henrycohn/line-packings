module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073))).map Grid.toRows)
private def box27686_12_gram93_run0 : Option (Grid 12) := box27686_12_gram93_run0Rows.map Grid.ofRows
private theorem box27686_12_gram93_run0_eq : (box27686_12_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073)) = box27686_12_gram93_run0 := by decide +kernel

private theorem box27686_12_gram93_run : box27686_12_gram92_left.bind (run row27686Orientation.signs 2 0x75a3a073) = box27686_12_gram93_run0 :=
  box27686_12_gram93_run0_eq

private def box27686_12_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram93_run0 0 0 1 7 (-159657939421677) false).map Grid.toRows)
private def box27686_12_gram93_left : Option (Grid 12) := box27686_12_gram93_leftRows.map Grid.ofRows
private theorem box27686_12_gram93_left_eq : splitChild? row27686Orientation.signs box27686_12_gram93_run0 0 0 1 7 (-159657939421677) false = box27686_12_gram93_left := by decide +kernel

private def box27686_12_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram93_run0 0 0 1 7 (-159657939421677) true).map Grid.toRows)
private def box27686_12_gram93_right : Option (Grid 12) := box27686_12_gram93_rightRows.map Grid.ofRows
private theorem box27686_12_gram93_right_eq : splitChild? row27686Orientation.signs box27686_12_gram93_run0 0 0 1 7 (-159657939421677) true = box27686_12_gram93_right := by decide +kernel

private def box27686_12_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram93_left.bind (run row27686Orientation.signs 11 0x4391a970a9749174a05150419740a471547175417031))).map Grid.toRows)
private def box27686_12_gram94_run0 : Option (Grid 12) := box27686_12_gram94_run0Rows.map Grid.ofRows
private theorem box27686_12_gram94_run0_eq : (box27686_12_gram93_left.bind (run row27686Orientation.signs 11 0x4391a970a9749174a05150419740a471547175417031)) = box27686_12_gram94_run0 := by decide +kernel

private theorem box27686_12_gram94_run : box27686_12_gram93_left.bind (run row27686Orientation.signs 11 0x4391a970a9749174a05150419740a471547175417031) = box27686_12_gram94_run0 :=
  box27686_12_gram94_run0_eq

private def box27686_12_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram94_run0 0 0 1 10 (159657939421676) false).map Grid.toRows)
private def box27686_12_gram94_left : Option (Grid 12) := box27686_12_gram94_leftRows.map Grid.ofRows
private theorem box27686_12_gram94_left_eq : splitChild? row27686Orientation.signs box27686_12_gram94_run0 0 0 1 10 (159657939421676) false = box27686_12_gram94_left := by decide +kernel

private def box27686_12_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram94_run0 0 0 1 10 (159657939421676) true).map Grid.toRows)
private def box27686_12_gram94_right : Option (Grid 12) := box27686_12_gram94_rightRows.map Grid.ofRows
private theorem box27686_12_gram94_right_eq : splitChild? row27686Orientation.signs box27686_12_gram94_run0 0 0 1 10 (159657939421676) true = box27686_12_gram94_right := by decide +kernel

private theorem box27686_12_gram95_run : box27686_12_gram94_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram94_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram94_left

private def box27686_12_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram94_left 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram95_left : Option (Grid 12) := box27686_12_gram95_leftRows.map Grid.ofRows
private theorem box27686_12_gram95_left_eq : splitChild? row27686Orientation.signs box27686_12_gram94_left 0 0 3 7 (-57675963514456) false = box27686_12_gram95_left := by decide +kernel

private def box27686_12_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram94_left 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram95_right : Option (Grid 12) := box27686_12_gram95_rightRows.map Grid.ofRows
private theorem box27686_12_gram95_right_eq : splitChild? row27686Orientation.signs box27686_12_gram94_left 0 0 3 7 (-57675963514456) true = box27686_12_gram95_right := by decide +kernel

private def box27686_12_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram95_left.bind (run row27686Orientation.signs 32 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041703140319870a4709740713087939173a07390734073809143717341a04198317031974071307341703140317130437173417031713043919173a47170317130))).map Grid.toRows)
private def box27686_12_gram96_run0 : Option (Grid 12) := box27686_12_gram96_run0Rows.map Grid.ofRows
private theorem box27686_12_gram96_run0_eq : (box27686_12_gram95_left.bind (run row27686Orientation.signs 32 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041703140319870a4709740713087939173a07390734073809143717341a04198317031974071307341703140317130437173417031713043919173a47170317130)) = box27686_12_gram96_run0 := by decide +kernel

private def box27686_12_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram96_run0.bind (run row27686Orientation.signs 17 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041))).map Grid.toRows)
private def box27686_12_gram96_run32 : Option (Grid 12) := box27686_12_gram96_run32Rows.map Grid.ofRows
private theorem box27686_12_gram96_run32_eq : (box27686_12_gram96_run0.bind (run row27686Orientation.signs 17 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041)) = box27686_12_gram96_run32 := by decide +kernel

private theorem box27686_12_gram96_run : box27686_12_gram95_left.bind (run row27686Orientation.signs 49 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041703140319870a4709740713087939173a07390734073809143717341a04198317031974071307341703140317130437173417031713043919173a47170317130) = box27686_12_gram96_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041703140319870a4709740713087939173a07390734073809143717341a04198317031974071307341703140317130437173417031713043919173a47170317130 box27686_12_gram96_run0_eq (box27686_12_gram96_run32_eq)

def box27686_12_gram96 : Tree 12 := .close 49 0x73a887939870974087a380a39073407380917341a041a470a370914071307341a041703140319870a4709740713087939173a07390734073809143717341a04198317031974071307341703140317130437173417031713043919173a47170317130
private theorem box27686_12_gram96_checked : box27686_12_gram96.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram95_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram96_run (by decide +kernel)

private def box27686_12_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram95_right.bind (run row27686Orientation.signs 12 0x974090738091703140319173a47143719740713070314370))).map Grid.toRows)
private def box27686_12_gram97_run0 : Option (Grid 12) := box27686_12_gram97_run0Rows.map Grid.ofRows
private theorem box27686_12_gram97_run0_eq : (box27686_12_gram95_right.bind (run row27686Orientation.signs 12 0x974090738091703140319173a47143719740713070314370)) = box27686_12_gram97_run0 := by decide +kernel

private theorem box27686_12_gram97_run : box27686_12_gram95_right.bind (run row27686Orientation.signs 12 0x974090738091703140319173a47143719740713070314370) = box27686_12_gram97_run0 :=
  box27686_12_gram97_run0_eq

private def box27686_12_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram97_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram97_left : Option (Grid 12) := box27686_12_gram97_leftRows.map Grid.ofRows
private theorem box27686_12_gram97_left_eq : splitChild? row27686Orientation.signs box27686_12_gram97_run0 0 0 1 10 (136392300865726) false = box27686_12_gram97_left := by decide +kernel

private def box27686_12_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram97_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram97_right : Option (Grid 12) := box27686_12_gram97_rightRows.map Grid.ofRows
private theorem box27686_12_gram97_right_eq : splitChild? row27686Orientation.signs box27686_12_gram97_run0 0 0 1 10 (136392300865726) true = box27686_12_gram97_right := by decide +kernel

private def box27686_12_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram97_left.bind (run row27686Orientation.signs 3 0xa041a471a341))).map Grid.toRows)
private def box27686_12_gram98_run0 : Option (Grid 12) := box27686_12_gram98_run0Rows.map Grid.ofRows
private theorem box27686_12_gram98_run0_eq : (box27686_12_gram97_left.bind (run row27686Orientation.signs 3 0xa041a471a341)) = box27686_12_gram98_run0 := by decide +kernel

private theorem box27686_12_gram98_run : box27686_12_gram97_left.bind (run row27686Orientation.signs 3 0xa041a471a341) = box27686_12_gram98_run0 :=
  box27686_12_gram98_run0_eq

private def box27686_12_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram98_run0 0 0 1 7 (-178780840360291) false).map Grid.toRows)
private def box27686_12_gram98_left : Option (Grid 12) := box27686_12_gram98_leftRows.map Grid.ofRows
private theorem box27686_12_gram98_left_eq : splitChild? row27686Orientation.signs box27686_12_gram98_run0 0 0 1 7 (-178780840360291) false = box27686_12_gram98_left := by decide +kernel

private def box27686_12_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram98_run0 0 0 1 7 (-178780840360291) true).map Grid.toRows)
private def box27686_12_gram98_right : Option (Grid 12) := box27686_12_gram98_rightRows.map Grid.ofRows
private theorem box27686_12_gram98_right_eq : splitChild? row27686Orientation.signs box27686_12_gram98_run0 0 0 1 7 (-178780840360291) true = box27686_12_gram98_right := by decide +kernel

private def box27686_12_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram98_left.bind (run row27686Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27686_12_gram99_run0 : Option (Grid 12) := box27686_12_gram99_run0Rows.map Grid.ofRows
private theorem box27686_12_gram99_run0_eq : (box27686_12_gram98_left.bind (run row27686Orientation.signs 1 0x7210)) = box27686_12_gram99_run0 := by decide +kernel

private theorem box27686_12_gram99_run : box27686_12_gram98_left.bind (run row27686Orientation.signs 1 0x7210) = box27686_12_gram99_run0 :=
  box27686_12_gram99_run0_eq

def box27686_12_gram99 : Tree 12 := .close 1 0x7210
private theorem box27686_12_gram99_checked : box27686_12_gram99.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram98_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram99_run (by decide +kernel)

private def box27686_12_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram98_right.bind (run row27686Orientation.signs 18 0xa097a094a983a0838091a34140319870974087a380a391739073a471a371437173417031))).map Grid.toRows)
private def box27686_12_gram100_run0 : Option (Grid 12) := box27686_12_gram100_run0Rows.map Grid.ofRows
private theorem box27686_12_gram100_run0_eq : (box27686_12_gram98_right.bind (run row27686Orientation.signs 18 0xa097a094a983a0838091a34140319870974087a380a391739073a471a371437173417031)) = box27686_12_gram100_run0 := by decide +kernel

private theorem box27686_12_gram100_run : box27686_12_gram98_right.bind (run row27686Orientation.signs 18 0xa097a094a983a0838091a34140319870974087a380a391739073a471a371437173417031) = box27686_12_gram100_run0 :=
  box27686_12_gram100_run0_eq

def box27686_12_gram100 : Tree 12 := .close 18 0xa097a094a983a0838091a34140319870974087a380a391739073a471a371437173417031
private theorem box27686_12_gram100_checked : box27686_12_gram100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram98_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram100_run (by decide +kernel)

def box27686_12_gram98 : Tree 12 := .split 3 0xa041a471a341 1 7 (-178780840360291) box27686_12_gram99 box27686_12_gram100
private theorem box27686_12_gram98_checked : box27686_12_gram98.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram97_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram98_run box27686_12_gram98_left_eq box27686_12_gram98_right_eq box27686_12_gram99_checked box27686_12_gram100_checked

private def box27686_12_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram97_right.bind (run row27686Orientation.signs 24 0x73a88793974073a887939073703140319740713073a887939073437170319870713073a88793987087a380a3a351a041))).map Grid.toRows)
private def box27686_12_gram101_run0 : Option (Grid 12) := box27686_12_gram101_run0Rows.map Grid.ofRows
private theorem box27686_12_gram101_run0_eq : (box27686_12_gram97_right.bind (run row27686Orientation.signs 24 0x73a88793974073a887939073703140319740713073a887939073437170319870713073a88793987087a380a3a351a041)) = box27686_12_gram101_run0 := by decide +kernel

private theorem box27686_12_gram101_run : box27686_12_gram97_right.bind (run row27686Orientation.signs 24 0x73a88793974073a887939073703140319740713073a887939073437170319870713073a88793987087a380a3a351a041) = box27686_12_gram101_run0 :=
  box27686_12_gram101_run0_eq

def box27686_12_gram101 : Tree 12 := .close 24 0x73a88793974073a887939073703140319740713073a887939073437170319870713073a88793987087a380a3a351a041
private theorem box27686_12_gram101_checked : box27686_12_gram101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram97_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram101_run (by decide +kernel)

def box27686_12_gram97 : Tree 12 := .split 12 0x974090738091703140319173a47143719740713070314370 1 10 (136392300865726) box27686_12_gram98 box27686_12_gram101
private theorem box27686_12_gram97_checked : box27686_12_gram97.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram95_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram97_run box27686_12_gram97_left_eq box27686_12_gram97_right_eq box27686_12_gram98_checked box27686_12_gram101_checked

def box27686_12_gram95 : Tree 12 := .split 0 0x0 3 7 (-57675963514456) box27686_12_gram96 box27686_12_gram97
private theorem box27686_12_gram95_checked : box27686_12_gram95.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram94_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram95_run box27686_12_gram95_left_eq box27686_12_gram95_right_eq box27686_12_gram96_checked box27686_12_gram97_checked

private def box27686_12_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram94_right.bind (run row27686Orientation.signs 5 0x437575a3a983a451a351))).map Grid.toRows)
private def box27686_12_gram102_run0 : Option (Grid 12) := box27686_12_gram102_run0Rows.map Grid.ofRows
private theorem box27686_12_gram102_run0_eq : (box27686_12_gram94_right.bind (run row27686Orientation.signs 5 0x437575a3a983a451a351)) = box27686_12_gram102_run0 := by decide +kernel

private theorem box27686_12_gram102_run : box27686_12_gram94_right.bind (run row27686Orientation.signs 5 0x437575a3a983a451a351) = box27686_12_gram102_run0 :=
  box27686_12_gram102_run0_eq

private def box27686_12_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram102_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram102_left : Option (Grid 12) := box27686_12_gram102_leftRows.map Grid.ofRows
private theorem box27686_12_gram102_left_eq : splitChild? row27686Orientation.signs box27686_12_gram102_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram102_left := by decide +kernel

private def box27686_12_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram102_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram102_right : Option (Grid 12) := box27686_12_gram102_rightRows.map Grid.ofRows
private theorem box27686_12_gram102_right_eq : splitChild? row27686Orientation.signs box27686_12_gram102_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram102_right := by decide +kernel

private def box27686_12_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram102_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031))).map Grid.toRows)
private def box27686_12_gram103_run0 : Option (Grid 12) := box27686_12_gram103_run0Rows.map Grid.ofRows
private theorem box27686_12_gram103_run0_eq : (box27686_12_gram102_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031)) = box27686_12_gram103_run0 := by decide +kernel

private theorem box27686_12_gram103_run : box27686_12_gram102_left.bind (run row27686Orientation.signs 11 0x73a8a3748793437173419870a470713087a3a0737031) = box27686_12_gram103_run0 :=
  box27686_12_gram103_run0_eq

def box27686_12_gram103 : Tree 12 := .close 11 0x73a8a3748793437173419870a470713087a3a0737031
private theorem box27686_12_gram103_checked : box27686_12_gram103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram102_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram103_run (by decide +kernel)

private def box27686_12_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram102_right.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a973a8b3988793a97398739073703198709740713073a880a387939073a041703140319870a47097407130437587a375a380a3a073907354717031403143707130))).map Grid.toRows)
private def box27686_12_gram104_run0 : Option (Grid 12) := box27686_12_gram104_run0Rows.map Grid.ofRows
private theorem box27686_12_gram104_run0_eq : (box27686_12_gram102_right.bind (run row27686Orientation.signs 32 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a973a8b3988793a97398739073703198709740713073a880a387939073a041703140319870a47097407130437587a375a380a3a073907354717031403143707130)) = box27686_12_gram104_run0 := by decide +kernel

private def box27686_12_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram104_run0.bind (run row27686Orientation.signs 29 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a9))).map Grid.toRows)
private def box27686_12_gram104_run32 : Option (Grid 12) := box27686_12_gram104_run32Rows.map Grid.ofRows
private theorem box27686_12_gram104_run32_eq : (box27686_12_gram104_run0.bind (run row27686Orientation.signs 29 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a9)) = box27686_12_gram104_run32 := by decide +kernel

private theorem box27686_12_gram104_run : box27686_12_gram102_right.bind (run row27686Orientation.signs 61 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a973a8b3988793a97398739073703198709740713073a880a387939073a041703140319870a47097407130437587a375a380a3a073907354717031403143707130) = box27686_12_gram104_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a973a8b3988793a97398739073703198709740713073a880a387939073a041703140319870a47097407130437587a375a380a3a073907354717031403143707130 box27686_12_gram104_run0_eq (box27686_12_gram104_run32_eq)

def box27686_12_gram104 : Tree 12 := .close 61 0xb397b375b7a375a3b7839783b573ba8175419740b3a9b7a873a8b398b198a38787a38793b193ba83b783a973987391739073703197407130b3a973a8b3988793a97398739073703198709740713073a880a387939073a041703140319870a47097407130437587a375a380a3a073907354717031403143707130
private theorem box27686_12_gram104_checked : box27686_12_gram104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram102_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram104_run (by decide +kernel)

def box27686_12_gram102 : Tree 12 := .split 5 0x437575a3a983a451a351 3 7 (-57675963514456) box27686_12_gram103 box27686_12_gram104
private theorem box27686_12_gram102_checked : box27686_12_gram102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram94_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram102_run box27686_12_gram102_left_eq box27686_12_gram102_right_eq box27686_12_gram103_checked box27686_12_gram104_checked

def box27686_12_gram94 : Tree 12 := .split 11 0x4391a970a9749174a05150419740a471547175417031 1 10 (159657939421676) box27686_12_gram95 box27686_12_gram102
private theorem box27686_12_gram94_checked : box27686_12_gram94.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram93_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram94_run box27686_12_gram94_left_eq box27686_12_gram94_right_eq box27686_12_gram95_checked box27686_12_gram102_checked

private theorem box27686_12_gram105_run : box27686_12_gram93_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram93_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram93_right

private def box27686_12_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram93_right 0 0 1 10 (159657939421676) false).map Grid.toRows)
private def box27686_12_gram105_left : Option (Grid 12) := box27686_12_gram105_leftRows.map Grid.ofRows
private theorem box27686_12_gram105_left_eq : splitChild? row27686Orientation.signs box27686_12_gram93_right 0 0 1 10 (159657939421676) false = box27686_12_gram105_left := by decide +kernel

private def box27686_12_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram93_right 0 0 1 10 (159657939421676) true).map Grid.toRows)
private def box27686_12_gram105_right : Option (Grid 12) := box27686_12_gram105_rightRows.map Grid.ofRows
private theorem box27686_12_gram105_right_eq : splitChild? row27686Orientation.signs box27686_12_gram93_right 0 0 1 10 (159657939421676) true = box27686_12_gram105_right := by decide +kernel

private def box27686_12_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram105_left.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471))).map Grid.toRows)
private def box27686_12_gram106_run0 : Option (Grid 12) := box27686_12_gram106_run0Rows.map Grid.ofRows
private theorem box27686_12_gram106_run0_eq : (box27686_12_gram105_left.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471)) = box27686_12_gram106_run0 := by decide +kernel

private theorem box27686_12_gram106_run : box27686_12_gram105_left.bind (run row27686Orientation.signs 6 0x43717341437575a154a1a471) = box27686_12_gram106_run0 :=
  box27686_12_gram106_run0_eq

private def box27686_12_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram106_run0 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram106_left : Option (Grid 12) := box27686_12_gram106_leftRows.map Grid.ofRows
private theorem box27686_12_gram106_left_eq : splitChild? row27686Orientation.signs box27686_12_gram106_run0 0 0 1 7 (-136392300865727) false = box27686_12_gram106_left := by decide +kernel

private def box27686_12_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram106_run0 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram106_right : Option (Grid 12) := box27686_12_gram106_rightRows.map Grid.ofRows
private theorem box27686_12_gram106_right_eq : splitChild? row27686Orientation.signs box27686_12_gram106_run0 0 0 1 7 (-136392300865727) true = box27686_12_gram106_right := by decide +kernel

private def box27686_12_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram106_left.bind (run row27686Orientation.signs 10 0x8793983191739073974070314031a47143717341))).map Grid.toRows)
private def box27686_12_gram107_run0 : Option (Grid 12) := box27686_12_gram107_run0Rows.map Grid.ofRows
private theorem box27686_12_gram107_run0_eq : (box27686_12_gram106_left.bind (run row27686Orientation.signs 10 0x8793983191739073974070314031a47143717341)) = box27686_12_gram107_run0 := by decide +kernel

private theorem box27686_12_gram107_run : box27686_12_gram106_left.bind (run row27686Orientation.signs 10 0x8793983191739073974070314031a47143717341) = box27686_12_gram107_run0 :=
  box27686_12_gram107_run0_eq

private def box27686_12_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram107_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram107_left : Option (Grid 12) := box27686_12_gram107_leftRows.map Grid.ofRows
private theorem box27686_12_gram107_left_eq : splitChild? row27686Orientation.signs box27686_12_gram107_run0 0 0 1 10 (136392300865726) false = box27686_12_gram107_left := by decide +kernel

private def box27686_12_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram107_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram107_right : Option (Grid 12) := box27686_12_gram107_rightRows.map Grid.ofRows
private theorem box27686_12_gram107_right_eq : splitChild? row27686Orientation.signs box27686_12_gram107_run0 0 0 1 10 (136392300865726) true = box27686_12_gram107_right := by decide +kernel

private def box27686_12_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram107_left.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_12_gram108_run0 : Option (Grid 12) := box27686_12_gram108_run0Rows.map Grid.ofRows
private theorem box27686_12_gram108_run0_eq : (box27686_12_gram107_left.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_12_gram108_run0 := by decide +kernel

private theorem box27686_12_gram108_run : box27686_12_gram107_left.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_12_gram108_run0 :=
  box27686_12_gram108_run0_eq

def box27686_12_gram108 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_12_gram108_checked : box27686_12_gram108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram107_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram108_run (by decide +kernel)

private def box27686_12_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram107_right.bind (run row27686Orientation.signs 29 0xa9b8ba98a983a9739873ba81b19887a3b193b398a38787a398739870a38787a3a940a38780a387938091a041987087a380a3a973a471a371a041))).map Grid.toRows)
private def box27686_12_gram109_run0 : Option (Grid 12) := box27686_12_gram109_run0Rows.map Grid.ofRows
private theorem box27686_12_gram109_run0_eq : (box27686_12_gram107_right.bind (run row27686Orientation.signs 29 0xa9b8ba98a983a9739873ba81b19887a3b193b398a38787a398739870a38787a3a940a38780a387938091a041987087a380a3a973a471a371a041)) = box27686_12_gram109_run0 := by decide +kernel

private theorem box27686_12_gram109_run : box27686_12_gram107_right.bind (run row27686Orientation.signs 29 0xa9b8ba98a983a9739873ba81b19887a3b193b398a38787a398739870a38787a3a940a38780a387938091a041987087a380a3a973a471a371a041) = box27686_12_gram109_run0 :=
  box27686_12_gram109_run0_eq

def box27686_12_gram109 : Tree 12 := .close 29 0xa9b8ba98a983a9739873ba81b19887a3b193b398a38787a398739870a38787a3a940a38780a387938091a041987087a380a3a973a471a371a041
private theorem box27686_12_gram109_checked : box27686_12_gram109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram107_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram109_run (by decide +kernel)

def box27686_12_gram107 : Tree 12 := .split 10 0x8793983191739073974070314031a47143717341 1 10 (136392300865726) box27686_12_gram108 box27686_12_gram109
private theorem box27686_12_gram107_checked : box27686_12_gram107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram106_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram107_run box27686_12_gram107_left_eq box27686_12_gram107_right_eq box27686_12_gram108_checked box27686_12_gram109_checked

private def box27686_12_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram106_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_12_gram110_run0 : Option (Grid 12) := box27686_12_gram110_run0Rows.map Grid.ofRows
private theorem box27686_12_gram110_run0_eq : (box27686_12_gram106_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_12_gram110_run0 := by decide +kernel

private theorem box27686_12_gram110_run : box27686_12_gram106_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_12_gram110_run0 :=
  box27686_12_gram110_run0_eq

def box27686_12_gram110 : Tree 12 := .close 2 0x41734371
private theorem box27686_12_gram110_checked : box27686_12_gram110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram106_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram110_run (by decide +kernel)

def box27686_12_gram106 : Tree 12 := .split 6 0x43717341437575a154a1a471 1 7 (-136392300865727) box27686_12_gram107 box27686_12_gram110
private theorem box27686_12_gram106_checked : box27686_12_gram106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram105_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram106_run box27686_12_gram106_left_eq box27686_12_gram106_right_eq box27686_12_gram107_checked box27686_12_gram110_checked

private def box27686_12_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram105_right.bind (run row27686Orientation.signs 19 0x80919173a94097409741a9317031403180a3914343717341a031437575a154a1a471a451a351))).map Grid.toRows)
private def box27686_12_gram111_run0 : Option (Grid 12) := box27686_12_gram111_run0Rows.map Grid.ofRows
private theorem box27686_12_gram111_run0_eq : (box27686_12_gram105_right.bind (run row27686Orientation.signs 19 0x80919173a94097409741a9317031403180a3914343717341a031437575a154a1a471a451a351)) = box27686_12_gram111_run0 := by decide +kernel

private theorem box27686_12_gram111_run : box27686_12_gram105_right.bind (run row27686Orientation.signs 19 0x80919173a94097409741a9317031403180a3914343717341a031437575a154a1a471a451a351) = box27686_12_gram111_run0 :=
  box27686_12_gram111_run0_eq

private def box27686_12_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram111_run0 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram111_left : Option (Grid 12) := box27686_12_gram111_leftRows.map Grid.ofRows
private theorem box27686_12_gram111_left_eq : splitChild? row27686Orientation.signs box27686_12_gram111_run0 0 0 1 7 (-136392300865727) false = box27686_12_gram111_left := by decide +kernel

private def box27686_12_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram111_run0 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram111_right : Option (Grid 12) := box27686_12_gram111_rightRows.map Grid.ofRows
private theorem box27686_12_gram111_right_eq : splitChild? row27686Orientation.signs box27686_12_gram111_run0 0 0 1 7 (-136392300865727) true = box27686_12_gram111_right := by decide +kernel

private def box27686_12_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram111_left.bind (run row27686Orientation.signs 26 0xb783b753b3a9a9b8b7a887a375a3ba83a97398739740b398a387879397839873703140319870974087a390739743437173417031))).map Grid.toRows)
private def box27686_12_gram112_run0 : Option (Grid 12) := box27686_12_gram112_run0Rows.map Grid.ofRows
private theorem box27686_12_gram112_run0_eq : (box27686_12_gram111_left.bind (run row27686Orientation.signs 26 0xb783b753b3a9a9b8b7a887a375a3ba83a97398739740b398a387879397839873703140319870974087a390739743437173417031)) = box27686_12_gram112_run0 := by decide +kernel

private theorem box27686_12_gram112_run : box27686_12_gram111_left.bind (run row27686Orientation.signs 26 0xb783b753b3a9a9b8b7a887a375a3ba83a97398739740b398a387879397839873703140319870974087a390739743437173417031) = box27686_12_gram112_run0 :=
  box27686_12_gram112_run0_eq

def box27686_12_gram112 : Tree 12 := .close 26 0xb783b753b3a9a9b8b7a887a375a3ba83a97398739740b398a387879397839873703140319870974087a390739743437173417031
private theorem box27686_12_gram112_checked : box27686_12_gram112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram111_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram112_run (by decide +kernel)

private def box27686_12_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram111_right.bind (run row27686Orientation.signs 2 0x41734371))).map Grid.toRows)
private def box27686_12_gram113_run0 : Option (Grid 12) := box27686_12_gram113_run0Rows.map Grid.ofRows
private theorem box27686_12_gram113_run0_eq : (box27686_12_gram111_right.bind (run row27686Orientation.signs 2 0x41734371)) = box27686_12_gram113_run0 := by decide +kernel

private theorem box27686_12_gram113_run : box27686_12_gram111_right.bind (run row27686Orientation.signs 2 0x41734371) = box27686_12_gram113_run0 :=
  box27686_12_gram113_run0_eq

def box27686_12_gram113 : Tree 12 := .close 2 0x41734371
private theorem box27686_12_gram113_checked : box27686_12_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram111_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram113_run (by decide +kernel)

def box27686_12_gram111 : Tree 12 := .split 19 0x80919173a94097409741a9317031403180a3914343717341a031437575a154a1a471a451a351 1 7 (-136392300865727) box27686_12_gram112 box27686_12_gram113
private theorem box27686_12_gram111_checked : box27686_12_gram111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram105_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram111_run box27686_12_gram111_left_eq box27686_12_gram111_right_eq box27686_12_gram112_checked box27686_12_gram113_checked

def box27686_12_gram105 : Tree 12 := .split 0 0x0 1 10 (159657939421676) box27686_12_gram106 box27686_12_gram111
private theorem box27686_12_gram105_checked : box27686_12_gram105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram93_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram105_run box27686_12_gram105_left_eq box27686_12_gram105_right_eq box27686_12_gram106_checked box27686_12_gram111_checked

def box27686_12_gram93 : Tree 12 := .split 2 0x75a3a073 1 7 (-159657939421677) box27686_12_gram94 box27686_12_gram105
theorem box27686_12_gram93_checked : box27686_12_gram93.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram92_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram93_run box27686_12_gram93_left_eq box27686_12_gram93_right_eq box27686_12_gram94_checked box27686_12_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
