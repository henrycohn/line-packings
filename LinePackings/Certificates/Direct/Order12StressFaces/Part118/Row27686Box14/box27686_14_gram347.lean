module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram347_run : box27686_14_gram346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram346_left

private def box27686_14_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram346_left 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram347_left : Option (Grid 12) := box27686_14_gram347_leftRows.map Grid.ofRows
private theorem box27686_14_gram347_left_eq : splitChild? row27686Orientation.signs box27686_14_gram346_left 0 0 3 7 (3140040204500) false = box27686_14_gram347_left := by decide +kernel

private def box27686_14_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram346_left 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram347_right : Option (Grid 12) := box27686_14_gram347_rightRows.map Grid.ofRows
private theorem box27686_14_gram347_right_eq : splitChild? row27686Orientation.signs box27686_14_gram346_left 0 0 3 7 (3140040204500) true = box27686_14_gram347_right := by decide +kernel

private def box27686_14_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram347_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_14_gram348_run0 : Option (Grid 12) := box27686_14_gram348_run0Rows.map Grid.ofRows
private theorem box27686_14_gram348_run0_eq : (box27686_14_gram347_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_14_gram348_run0 := by decide +kernel

private theorem box27686_14_gram348_run : box27686_14_gram347_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_14_gram348_run0 :=
  box27686_14_gram348_run0_eq

private def box27686_14_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram348_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram348_left : Option (Grid 12) := box27686_14_gram348_leftRows.map Grid.ofRows
private theorem box27686_14_gram348_left_eq : splitChild? row27686Orientation.signs box27686_14_gram348_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram348_left := by decide +kernel

private def box27686_14_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram348_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram348_right : Option (Grid 12) := box27686_14_gram348_rightRows.map Grid.ofRows
private theorem box27686_14_gram348_right_eq : splitChild? row27686Orientation.signs box27686_14_gram348_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram348_right := by decide +kernel

private def box27686_14_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram348_left.bind (run row27686Orientation.signs 20 0xa094a0848493a9839873a07390738073a37173a8a38787939871974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram349_run0 : Option (Grid 12) := box27686_14_gram349_run0Rows.map Grid.ofRows
private theorem box27686_14_gram349_run0_eq : (box27686_14_gram348_left.bind (run row27686Orientation.signs 20 0xa094a0848493a9839873a07390738073a37173a8a38787939871974087a3a471a371437197417031)) = box27686_14_gram349_run0 := by decide +kernel

private theorem box27686_14_gram349_run : box27686_14_gram348_left.bind (run row27686Orientation.signs 20 0xa094a0848493a9839873a07390738073a37173a8a38787939871974087a3a471a371437197417031) = box27686_14_gram349_run0 :=
  box27686_14_gram349_run0_eq

def box27686_14_gram349 : Tree 12 := .close 20 0xa094a0848493a9839873a07390738073a37173a8a38787939871974087a3a471a371437197417031
private theorem box27686_14_gram349_checked : box27686_14_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram349_run (by decide +kernel)

private def box27686_14_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram348_right.bind (run row27686Orientation.signs 32 0xb398b78398738741a9409740b3989083987381738471537180419740b79475a390a387938493a983978398732173807398715371a04140313270a940974087a3a07375a1a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram350_run0 : Option (Grid 12) := box27686_14_gram350_run0Rows.map Grid.ofRows
private theorem box27686_14_gram350_run0_eq : (box27686_14_gram348_right.bind (run row27686Orientation.signs 32 0xb398b78398738741a9409740b3989083987381738471537180419740b79475a390a387938493a983978398732173807398715371a04140313270a940974087a3a07375a1a471a371437197417031)) = box27686_14_gram350_run0 := by decide +kernel

private def box27686_14_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram350_run0.bind (run row27686Orientation.signs 7 0xb398b78398738741a9409740b398))).map Grid.toRows)
private def box27686_14_gram350_run32 : Option (Grid 12) := box27686_14_gram350_run32Rows.map Grid.ofRows
private theorem box27686_14_gram350_run32_eq : (box27686_14_gram350_run0.bind (run row27686Orientation.signs 7 0xb398b78398738741a9409740b398)) = box27686_14_gram350_run32 := by decide +kernel

private theorem box27686_14_gram350_run : box27686_14_gram348_right.bind (run row27686Orientation.signs 39 0xb398b78398738741a9409740b3989083987381738471537180419740b79475a390a387938493a983978398732173807398715371a04140313270a940974087a3a07375a1a471a371437197417031) = box27686_14_gram350_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb398b78398738741a9409740b3989083987381738471537180419740b79475a390a387938493a983978398732173807398715371a04140313270a940974087a3a07375a1a471a371437197417031 box27686_14_gram350_run0_eq (box27686_14_gram350_run32_eq)

private def box27686_14_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram350_run32 0 0 1 10 (125440880142127) false).map Grid.toRows)
private def box27686_14_gram350_left : Option (Grid 12) := box27686_14_gram350_leftRows.map Grid.ofRows
private theorem box27686_14_gram350_left_eq : splitChild? row27686Orientation.signs box27686_14_gram350_run32 0 0 1 10 (125440880142127) false = box27686_14_gram350_left := by decide +kernel

private def box27686_14_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram350_run32 0 0 1 10 (125440880142127) true).map Grid.toRows)
private def box27686_14_gram350_right : Option (Grid 12) := box27686_14_gram350_rightRows.map Grid.ofRows
private theorem box27686_14_gram350_right_eq : splitChild? row27686Orientation.signs box27686_14_gram350_run32 0 0 1 10 (125440880142127) true = box27686_14_gram350_right := by decide +kernel

private def box27686_14_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram350_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a3718041))).map Grid.toRows)
private def box27686_14_gram351_run0 : Option (Grid 12) := box27686_14_gram351_run0Rows.map Grid.ofRows
private theorem box27686_14_gram351_run0_eq : (box27686_14_gram350_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a3718041)) = box27686_14_gram351_run0 := by decide +kernel

private theorem box27686_14_gram351_run : box27686_14_gram350_left.bind (run row27686Orientation.signs 9 0x80a4a094a983807387a184a1a471a3718041) = box27686_14_gram351_run0 :=
  box27686_14_gram351_run0_eq

def box27686_14_gram351 : Tree 12 := .close 9 0x80a4a094a983807387a184a1a471a3718041
private theorem box27686_14_gram351_checked : box27686_14_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram350_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram351_run (by decide +kernel)

private def box27686_14_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram350_right.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b2a8b198b1a5b265917498a382a397839873b573a273827352738173b792ba3253718741a34192a0a490a94084a7b265b794a09497a387a392a390a3a983b573a2735273817375a1a471a371a041))).map Grid.toRows)
private def box27686_14_gram352_run0 : Option (Grid 12) := box27686_14_gram352_run0Rows.map Grid.ofRows
private theorem box27686_14_gram352_run0_eq : (box27686_14_gram350_right.bind (run row27686Orientation.signs 32 0xb1626152b28121b8b2a8b198b1a5b265917498a382a397839873b573a273827352738173b792ba3253718741a34192a0a490a94084a7b265b794a09497a387a392a390a3a983b573a2735273817375a1a471a371a041)) = box27686_14_gram352_run0 := by decide +kernel

private def box27686_14_gram352_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram352_run0.bind (run row27686Orientation.signs 11 0xb1626152b28121b8b2a8b198b1a5b265917498a382a3))).map Grid.toRows)
private def box27686_14_gram352_run32 : Option (Grid 12) := box27686_14_gram352_run32Rows.map Grid.ofRows
private theorem box27686_14_gram352_run32_eq : (box27686_14_gram352_run0.bind (run row27686Orientation.signs 11 0xb1626152b28121b8b2a8b198b1a5b265917498a382a3)) = box27686_14_gram352_run32 := by decide +kernel

private theorem box27686_14_gram352_run : box27686_14_gram350_right.bind (run row27686Orientation.signs 43 0xb1626152b28121b8b2a8b198b1a5b265917498a382a397839873b573a273827352738173b792ba3253718741a34192a0a490a94084a7b265b794a09497a387a392a390a3a983b573a2735273817375a1a471a371a041) = box27686_14_gram352_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb1626152b28121b8b2a8b198b1a5b265917498a382a397839873b573a273827352738173b792ba3253718741a34192a0a490a94084a7b265b794a09497a387a392a390a3a983b573a2735273817375a1a471a371a041 box27686_14_gram352_run0_eq (box27686_14_gram352_run32_eq)

def box27686_14_gram352 : Tree 12 := .close 43 0xb1626152b28121b8b2a8b198b1a5b265917498a382a397839873b573a273827352738173b792ba3253718741a34192a0a490a94084a7b265b794a09497a387a392a390a3a983b573a2735273817375a1a471a371a041
private theorem box27686_14_gram352_checked : box27686_14_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram350_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram352_run (by decide +kernel)

def box27686_14_gram350 : Tree 12 := .split 39 0xb398b78398738741a9409740b3989083987381738471537180419740b79475a390a387938493a983978398732173807398715371a04140313270a940974087a3a07375a1a471a371437197417031 1 10 (125440880142127) box27686_14_gram351 box27686_14_gram352
private theorem box27686_14_gram350_checked : box27686_14_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram348_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram350_run box27686_14_gram350_left_eq box27686_14_gram350_right_eq box27686_14_gram351_checked box27686_14_gram352_checked

def box27686_14_gram348 : Tree 12 := .split 4 0x9140403191434371 1 7 (-102264373771162) box27686_14_gram349 box27686_14_gram350
private theorem box27686_14_gram348_checked : box27686_14_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram348_run box27686_14_gram348_left_eq box27686_14_gram348_right_eq box27686_14_gram349_checked box27686_14_gram350_checked

private theorem box27686_14_gram353_run : box27686_14_gram347_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram347_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram347_right

private def box27686_14_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram347_right 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram353_left : Option (Grid 12) := box27686_14_gram353_leftRows.map Grid.ofRows
private theorem box27686_14_gram353_left_eq : splitChild? row27686Orientation.signs box27686_14_gram347_right 0 0 1 7 (-102264373771162) false = box27686_14_gram353_left := by decide +kernel

private def box27686_14_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram347_right 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram353_right : Option (Grid 12) := box27686_14_gram353_rightRows.map Grid.ofRows
private theorem box27686_14_gram353_right_eq : splitChild? row27686Orientation.signs box27686_14_gram347_right 0 0 1 7 (-102264373771162) true = box27686_14_gram353_right := by decide +kernel

private def box27686_14_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram353_left.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9839873a073907380739871a3414031974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_14_gram354_run0 : Option (Grid 12) := box27686_14_gram354_run0Rows.map Grid.ofRows
private theorem box27686_14_gram354_run0_eq : (box27686_14_gram353_left.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9839873a073907380739871a3414031974087a3a471a371437197417031)) = box27686_14_gram354_run0 := by decide +kernel

private theorem box27686_14_gram354_run : box27686_14_gram353_left.bind (run row27686Orientation.signs 19 0x40a880a4a0948493a9839873a073907380739871a3414031974087a3a471a371437197417031) = box27686_14_gram354_run0 :=
  box27686_14_gram354_run0_eq

def box27686_14_gram354 : Tree 12 := .close 19 0x40a880a4a0948493a9839873a073907380739871a3414031974087a3a471a371437197417031
private theorem box27686_14_gram354_checked : box27686_14_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram354_run (by decide +kernel)

private def box27686_14_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram353_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490a9409740b198b1938173a0739073b398b794917487938493a983978398739740981087a3527380735371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_14_gram355_run0 : Option (Grid 12) := box27686_14_gram355_run0Rows.map Grid.ofRows
private theorem box27686_14_gram355_run0_eq : (box27686_14_gram353_right.bind (run row27686Orientation.signs 32 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490a9409740b198b1938173a0739073b398b794917487938493a983978398739740981087a3527380735371a34197314031327087a3914375a1a471a37143717031)) = box27686_14_gram355_run0 := by decide +kernel

private def box27686_14_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram355_run0.bind (run row27686Orientation.signs 28 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490))).map Grid.toRows)
private def box27686_14_gram355_run32 : Option (Grid 12) := box27686_14_gram355_run32Rows.map Grid.ofRows
private theorem box27686_14_gram355_run32_eq : (box27686_14_gram355_run0.bind (run row27686Orientation.signs 28 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490)) = box27686_14_gram355_run32 := by decide +kernel

private theorem box27686_14_gram355_run : box27686_14_gram353_right.bind (run row27686Orientation.signs 60 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490a9409740b198b1938173a0739073b398b794917487938493a983978398739740981087a3527380735371a34197314031327087a3914375a1a471a37143717031) = box27686_14_gram355_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490a9409740b198b1938173a0739073b398b794917487938493a983978398739740981087a3527380735371a34197314031327087a3914375a1a471a37143717031 box27686_14_gram355_run0_eq (box27686_14_gram355_run32_eq)

def box27686_14_gram355 : Tree 12 := .close 60 0x52b6b573b732b7818741b7a8b2a8b19882738173ba3287a184718741b398b265917497839873b573a273817387a1b78184718741a341a490a9409740b198b1938173a0739073b398b794917487938493a983978398739740981087a3527380735371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_14_gram355_checked : box27686_14_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram355_run (by decide +kernel)

def box27686_14_gram353 : Tree 12 := .split 0 0x0 1 7 (-102264373771162) box27686_14_gram354 box27686_14_gram355
private theorem box27686_14_gram353_checked : box27686_14_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram353_run box27686_14_gram353_left_eq box27686_14_gram353_right_eq box27686_14_gram354_checked box27686_14_gram355_checked

def box27686_14_gram347 : Tree 12 := .split 0 0x0 3 7 (3140040204500) box27686_14_gram348 box27686_14_gram353
theorem box27686_14_gram347_checked : box27686_14_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram346_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram347_run box27686_14_gram347_left_eq box27686_14_gram347_right_eq box27686_14_gram348_checked box27686_14_gram353_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
