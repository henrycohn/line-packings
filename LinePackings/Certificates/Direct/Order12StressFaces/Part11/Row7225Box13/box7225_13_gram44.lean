module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box13.Bounds

/-! # Gram checks for row 7225 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_13_gram44_run : box7225_13_gram28_right.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram28_right :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram28_right

private def box7225_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram28_right 0 0 3 10 (-69011827155408) false).map Grid.toRows)
private def box7225_13_gram44_left : Option (Grid 12) := box7225_13_gram44_leftRows.map Grid.ofRows
private theorem box7225_13_gram44_left_eq : splitChild? row7225Orientation.signs box7225_13_gram28_right 0 0 3 10 (-69011827155408) false = box7225_13_gram44_left := by decide +kernel

private def box7225_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram28_right 0 0 3 10 (-69011827155408) true).map Grid.toRows)
private def box7225_13_gram44_right : Option (Grid 12) := box7225_13_gram44_rightRows.map Grid.ofRows
private theorem box7225_13_gram44_right_eq : splitChild? row7225Orientation.signs box7225_13_gram28_right 0 0 3 10 (-69011827155408) true = box7225_13_gram44_right := by decide +kernel

private def box7225_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram44_left.bind (run row7225Orientation.signs 31 0xa763a653765365212130321053a651a632a5a365a653a62165212130321051a632a5a261a2516521213051a632a5a261a251a631a1636521517075a3a673))).map Grid.toRows)
private def box7225_13_gram45_run0 : Option (Grid 12) := box7225_13_gram45_run0Rows.map Grid.ofRows
private theorem box7225_13_gram45_run0_eq : (box7225_13_gram44_left.bind (run row7225Orientation.signs 31 0xa763a653765365212130321053a651a632a5a365a653a62165212130321051a632a5a261a2516521213051a632a5a261a251a631a1636521517075a3a673)) = box7225_13_gram45_run0 := by decide +kernel

private theorem box7225_13_gram45_run : box7225_13_gram44_left.bind (run row7225Orientation.signs 31 0xa763a653765365212130321053a651a632a5a365a653a62165212130321051a632a5a261a2516521213051a632a5a261a251a631a1636521517075a3a673) = box7225_13_gram45_run0 :=
  box7225_13_gram45_run0_eq

def box7225_13_gram45 : Tree 12 := .close 31 0xa763a653765365212130321053a651a632a5a365a653a62165212130321051a632a5a261a2516521213051a632a5a261a251a631a1636521517075a3a673
private theorem box7225_13_gram45_checked : box7225_13_gram45.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram45_run (by decide +kernel)

private def box7225_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram44_right.bind (run row7225Orientation.signs 2 0x75a3a853))).map Grid.toRows)
private def box7225_13_gram46_run0 : Option (Grid 12) := box7225_13_gram46_run0Rows.map Grid.ofRows
private theorem box7225_13_gram46_run0_eq : (box7225_13_gram44_right.bind (run row7225Orientation.signs 2 0x75a3a853)) = box7225_13_gram46_run0 := by decide +kernel

private theorem box7225_13_gram46_run : box7225_13_gram44_right.bind (run row7225Orientation.signs 2 0x75a3a853) = box7225_13_gram46_run0 :=
  box7225_13_gram46_run0_eq

private def box7225_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram46_run0 0 0 0 5 (141609507813605) false).map Grid.toRows)
private def box7225_13_gram46_left : Option (Grid 12) := box7225_13_gram46_leftRows.map Grid.ofRows
private theorem box7225_13_gram46_left_eq : splitChild? row7225Orientation.signs box7225_13_gram46_run0 0 0 0 5 (141609507813605) false = box7225_13_gram46_left := by decide +kernel

private def box7225_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram46_run0 0 0 0 5 (141609507813605) true).map Grid.toRows)
private def box7225_13_gram46_right : Option (Grid 12) := box7225_13_gram46_rightRows.map Grid.ofRows
private theorem box7225_13_gram46_right_eq : splitChild? row7225Orientation.signs box7225_13_gram46_run0 0 0 0 5 (141609507813605) true = box7225_13_gram46_right := by decide +kernel

private theorem box7225_13_gram47_run : box7225_13_gram46_left.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram46_left :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram46_left

private def box7225_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram46_left 0 0 3 5 (-50342003818984) false).map Grid.toRows)
private def box7225_13_gram47_left : Option (Grid 12) := box7225_13_gram47_leftRows.map Grid.ofRows
private theorem box7225_13_gram47_left_eq : splitChild? row7225Orientation.signs box7225_13_gram46_left 0 0 3 5 (-50342003818984) false = box7225_13_gram47_left := by decide +kernel

private def box7225_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram46_left 0 0 3 5 (-50342003818984) true).map Grid.toRows)
private def box7225_13_gram47_right : Option (Grid 12) := box7225_13_gram47_rightRows.map Grid.ofRows
private theorem box7225_13_gram47_right_eq : splitChild? row7225Orientation.signs box7225_13_gram46_left 0 0 3 5 (-50342003818984) true = box7225_13_gram47_right := by decide +kernel

private theorem box7225_13_gram48_run : box7225_13_gram47_left.bind (run row7225Orientation.signs 0 0x0) = box7225_13_gram47_left :=
  run_from_zero row7225Orientation.signs 0 box7225_13_gram47_left

private def box7225_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram47_left 0 0 3 10 (-48347059628868) false).map Grid.toRows)
private def box7225_13_gram48_left : Option (Grid 12) := box7225_13_gram48_leftRows.map Grid.ofRows
private theorem box7225_13_gram48_left_eq : splitChild? row7225Orientation.signs box7225_13_gram47_left 0 0 3 10 (-48347059628868) false = box7225_13_gram48_left := by decide +kernel

private def box7225_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram47_left 0 0 3 10 (-48347059628868) true).map Grid.toRows)
private def box7225_13_gram48_right : Option (Grid 12) := box7225_13_gram48_rightRows.map Grid.ofRows
private theorem box7225_13_gram48_right_eq : splitChild? row7225Orientation.signs box7225_13_gram47_left 0 0 3 10 (-48347059628868) true = box7225_13_gram48_right := by decide +kernel

private def box7225_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram48_left.bind (run row7225Orientation.signs 22 0x605260323260321065a3a65360526521217071836083a6738673657372617251a631517087a375a3a183a853))).map Grid.toRows)
private def box7225_13_gram49_run0 : Option (Grid 12) := box7225_13_gram49_run0Rows.map Grid.ofRows
private theorem box7225_13_gram49_run0_eq : (box7225_13_gram48_left.bind (run row7225Orientation.signs 22 0x605260323260321065a3a65360526521217071836083a6738673657372617251a631517087a375a3a183a853)) = box7225_13_gram49_run0 := by decide +kernel

private theorem box7225_13_gram49_run : box7225_13_gram48_left.bind (run row7225Orientation.signs 22 0x605260323260321065a3a65360526521217071836083a6738673657372617251a631517087a375a3a183a853) = box7225_13_gram49_run0 :=
  box7225_13_gram49_run0_eq

def box7225_13_gram49 : Tree 12 := .close 22 0x605260323260321065a3a65360526521217071836083a6738673657372617251a631517087a375a3a183a853
private theorem box7225_13_gram49_checked : box7225_13_gram49.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram48_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram49_run (by decide +kernel)

private def box7225_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673))).map Grid.toRows)
private def box7225_13_gram50_run0 : Option (Grid 12) := box7225_13_gram50_run0Rows.map Grid.ofRows
private theorem box7225_13_gram50_run0_eq : (box7225_13_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673)) = box7225_13_gram50_run0 := by decide +kernel

private theorem box7225_13_gram50_run : box7225_13_gram48_right.bind (run row7225Orientation.signs 2 0x75a3a673) = box7225_13_gram50_run0 :=
  box7225_13_gram50_run0_eq

private def box7225_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram50_run0 0 0 0 5 (122621638528392) false).map Grid.toRows)
private def box7225_13_gram50_left : Option (Grid 12) := box7225_13_gram50_leftRows.map Grid.ofRows
private theorem box7225_13_gram50_left_eq : splitChild? row7225Orientation.signs box7225_13_gram50_run0 0 0 0 5 (122621638528392) false = box7225_13_gram50_left := by decide +kernel

private def box7225_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram50_run0 0 0 0 5 (122621638528392) true).map Grid.toRows)
private def box7225_13_gram50_right : Option (Grid 12) := box7225_13_gram50_rightRows.map Grid.ofRows
private theorem box7225_13_gram50_right_eq : splitChild? row7225Orientation.signs box7225_13_gram50_run0 0 0 0 5 (122621638528392) true = box7225_13_gram50_right := by decide +kernel

private def box7225_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram50_left.bind (run row7225Orientation.signs 1 0x5170))).map Grid.toRows)
private def box7225_13_gram51_run0 : Option (Grid 12) := box7225_13_gram51_run0Rows.map Grid.ofRows
private theorem box7225_13_gram51_run0_eq : (box7225_13_gram50_left.bind (run row7225Orientation.signs 1 0x5170)) = box7225_13_gram51_run0 := by decide +kernel

private theorem box7225_13_gram51_run : box7225_13_gram50_left.bind (run row7225Orientation.signs 1 0x5170) = box7225_13_gram51_run0 :=
  box7225_13_gram51_run0_eq

private def box7225_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram51_run0 0 0 3 5 (-61671859677312) false).map Grid.toRows)
private def box7225_13_gram51_left : Option (Grid 12) := box7225_13_gram51_leftRows.map Grid.ofRows
private theorem box7225_13_gram51_left_eq : splitChild? row7225Orientation.signs box7225_13_gram51_run0 0 0 3 5 (-61671859677312) false = box7225_13_gram51_left := by decide +kernel

private def box7225_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram51_run0 0 0 3 5 (-61671859677312) true).map Grid.toRows)
private def box7225_13_gram51_right : Option (Grid 12) := box7225_13_gram51_rightRows.map Grid.ofRows
private theorem box7225_13_gram51_right_eq : splitChild? row7225Orientation.signs box7225_13_gram51_run0 0 0 3 5 (-61671859677312) true = box7225_13_gram51_right := by decide +kernel

private def box7225_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram51_left.bind (run row7225Orientation.signs 32 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251652121303210b586b16554a3b573865354a1325184316521213043103210b3a8b187a15381536153b172726172513251405165212150513075a351835163a853))).map Grid.toRows)
private def box7225_13_gram52_run0 : Option (Grid 12) := box7225_13_gram52_run0Rows.map Grid.ofRows
private theorem box7225_13_gram52_run0_eq : (box7225_13_gram51_left.bind (run row7225Orientation.signs 32 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251652121303210b586b16554a3b573865354a1325184316521213043103210b3a8b187a15381536153b172726172513251405165212150513075a351835163a853)) = box7225_13_gram52_run0 := by decide +kernel

private def box7225_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram52_run0.bind (run row7225Orientation.signs 22 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251))).map Grid.toRows)
private def box7225_13_gram52_run32 : Option (Grid 12) := box7225_13_gram52_run32Rows.map Grid.ofRows
private theorem box7225_13_gram52_run32_eq : (box7225_13_gram52_run0.bind (run row7225Orientation.signs 22 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251)) = box7225_13_gram52_run32 := by decide +kernel

private theorem box7225_13_gram52_run : box7225_13_gram51_left.bind (run row7225Orientation.signs 54 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251652121303210b586b16554a3b573865354a1325184316521213043103210b3a8b187a15381536153b172726172513251405165212150513075a351835163a853) = box7225_13_gram52_run32 :=
  run_from_eq row7225Orientation.signs 32 22 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251652121303210b586b16554a3b573865354a1325184316521213043103210b3a8b187a15381536153b172726172513251405165212150513075a351835163a853 box7225_13_gram52_run0_eq (box7225_13_gram52_run32_eq)

def box7225_13_gram52 : Tree 12 := .close 54 0xb561b541b5a7b165b1949184ba73b5737563b4538453b5434351652121303210b36554a3b571b35143513251652121303210b586b16554a3b573865354a1325184316521213043103210b3a8b187a15381536153b172726172513251405165212150513075a351835163a853
private theorem box7225_13_gram52_checked : box7225_13_gram52.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram52_run (by decide +kernel)

private def box7225_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram51_right.bind (run row7225Orientation.signs 6 0x205332503210215332515130))).map Grid.toRows)
private def box7225_13_gram53_run0 : Option (Grid 12) := box7225_13_gram53_run0Rows.map Grid.ofRows
private theorem box7225_13_gram53_run0_eq : (box7225_13_gram51_right.bind (run row7225Orientation.signs 6 0x205332503210215332515130)) = box7225_13_gram53_run0 := by decide +kernel

private theorem box7225_13_gram53_run : box7225_13_gram51_right.bind (run row7225Orientation.signs 6 0x205332503210215332515130) = box7225_13_gram53_run0 :=
  box7225_13_gram53_run0_eq

def box7225_13_gram53 : Tree 12 := .close 6 0x205332503210215332515130
private theorem box7225_13_gram53_checked : box7225_13_gram53.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram53_run (by decide +kernel)

def box7225_13_gram51 : Tree 12 := .split 1 0x5170 3 5 (-61671859677312) box7225_13_gram52 box7225_13_gram53
private theorem box7225_13_gram51_checked : box7225_13_gram51.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram51_run box7225_13_gram51_left_eq box7225_13_gram51_right_eq box7225_13_gram52_checked box7225_13_gram53_checked

private def box7225_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram50_right.bind (run row7225Orientation.signs 6 0x873090737063a05360525120))).map Grid.toRows)
private def box7225_13_gram54_run0 : Option (Grid 12) := box7225_13_gram54_run0Rows.map Grid.ofRows
private theorem box7225_13_gram54_run0_eq : (box7225_13_gram50_right.bind (run row7225Orientation.signs 6 0x873090737063a05360525120)) = box7225_13_gram54_run0 := by decide +kernel

private theorem box7225_13_gram54_run : box7225_13_gram50_right.bind (run row7225Orientation.signs 6 0x873090737063a05360525120) = box7225_13_gram54_run0 :=
  box7225_13_gram54_run0_eq

private def box7225_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram54_run0 0 0 3 5 (-61671859677312) false).map Grid.toRows)
private def box7225_13_gram54_left : Option (Grid 12) := box7225_13_gram54_leftRows.map Grid.ofRows
private theorem box7225_13_gram54_left_eq : splitChild? row7225Orientation.signs box7225_13_gram54_run0 0 0 3 5 (-61671859677312) false = box7225_13_gram54_left := by decide +kernel

private def box7225_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram54_run0 0 0 3 5 (-61671859677312) true).map Grid.toRows)
private def box7225_13_gram54_right : Option (Grid 12) := box7225_13_gram54_rightRows.map Grid.ofRows
private theorem box7225_13_gram54_right_eq : splitChild? row7225Orientation.signs box7225_13_gram54_run0 0 0 3 5 (-61671859677312) true = box7225_13_gram54_right := by decide +kernel

private def box7225_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram54_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a09780917021704310b586b16590a47563a063a65386537653725140514031652121704310b187b5735163815372617251405197806130b3a875a3a9835163a853645361536053))).map Grid.toRows)
private def box7225_13_gram55_run0 : Option (Grid 12) := box7225_13_gram55_run0Rows.map Grid.ofRows
private theorem box7225_13_gram55_run0_eq : (box7225_13_gram54_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a09780917021704310b586b16590a47563a063a65386537653725140514031652121704310b187b5735163815372617251405197806130b3a875a3a9835163a853645361536053)) = box7225_13_gram55_run0 := by decide +kernel

private def box7225_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram55_run0.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a0978091702170))).map Grid.toRows)
private def box7225_13_gram55_run32 : Option (Grid 12) := box7225_13_gram55_run32Rows.map Grid.ofRows
private theorem box7225_13_gram55_run32_eq : (box7225_13_gram55_run0.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a0978091702170)) = box7225_13_gram55_run32 := by decide +kernel

private def box7225_13_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram55_run32.bind (run row7225Orientation.signs 3 0x65b4b56454a3))).map Grid.toRows)
private def box7225_13_gram55_run64 : Option (Grid 12) := box7225_13_gram55_run64Rows.map Grid.ofRows
private theorem box7225_13_gram55_run64_eq : (box7225_13_gram55_run32.bind (run row7225Orientation.signs 3 0x65b4b56454a3)) = box7225_13_gram55_run64 := by decide +kernel

private theorem box7225_13_gram55_run : box7225_13_gram54_left.bind (run row7225Orientation.signs 67 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a09780917021704310b586b16590a47563a063a65386537653725140514031652121704310b187b5735163815372617251405197806130b3a875a3a9835163a853645361536053) = box7225_13_gram55_run64 :=
  run_from_eq row7225Orientation.signs 32 35 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a09780917021704310b586b16590a47563a063a65386537653725140514031652121704310b187b5735163815372617251405197806130b3a875a3a9835163a853645361536053 box7225_13_gram55_run0_eq (run_from_eq row7225Orientation.signs 32 3 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a0978091702170 box7225_13_gram55_run32_eq (box7225_13_gram55_run64_eq))

def box7225_13_gram55 : Tree 12 := .close 67 0x65b4b56454a3b571b45164514351b541b465b165b19454a37563b453b57164514351652191702170b365b16554a37563b57172617251904164314031652154a09780917021704310b586b16590a47563a063a65386537653725140514031652121704310b187b5735163815372617251405197806130b3a875a3a9835163a853645361536053
private theorem box7225_13_gram55_checked : box7225_13_gram55.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram55_run (by decide +kernel)

private def box7225_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram54_right.bind (run row7225Orientation.signs 19 0x3210a6b7ba73b365b376b5737563a6537653652121707250b3a8726172514051517075a3a853))).map Grid.toRows)
private def box7225_13_gram56_run0 : Option (Grid 12) := box7225_13_gram56_run0Rows.map Grid.ofRows
private theorem box7225_13_gram56_run0_eq : (box7225_13_gram54_right.bind (run row7225Orientation.signs 19 0x3210a6b7ba73b365b376b5737563a6537653652121707250b3a8726172514051517075a3a853)) = box7225_13_gram56_run0 := by decide +kernel

private theorem box7225_13_gram56_run : box7225_13_gram54_right.bind (run row7225Orientation.signs 19 0x3210a6b7ba73b365b376b5737563a6537653652121707250b3a8726172514051517075a3a853) = box7225_13_gram56_run0 :=
  box7225_13_gram56_run0_eq

private def box7225_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram56_run0 0 0 3 10 (-38014675865598) false).map Grid.toRows)
private def box7225_13_gram56_left : Option (Grid 12) := box7225_13_gram56_leftRows.map Grid.ofRows
private theorem box7225_13_gram56_left_eq : splitChild? row7225Orientation.signs box7225_13_gram56_run0 0 0 3 10 (-38014675865598) false = box7225_13_gram56_left := by decide +kernel

private def box7225_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram56_run0 0 0 3 10 (-38014675865598) true).map Grid.toRows)
private def box7225_13_gram56_right : Option (Grid 12) := box7225_13_gram56_rightRows.map Grid.ofRows
private theorem box7225_13_gram56_right_eq : splitChild? row7225Orientation.signs box7225_13_gram56_run0 0 0 3 10 (-38014675865598) true = box7225_13_gram56_right := by decide +kernel

private def box7225_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram56_left.bind (run row7225Orientation.signs 3 0x605265a3a673))).map Grid.toRows)
private def box7225_13_gram57_run0 : Option (Grid 12) := box7225_13_gram57_run0Rows.map Grid.ofRows
private theorem box7225_13_gram57_run0_eq : (box7225_13_gram56_left.bind (run row7225Orientation.signs 3 0x605265a3a673)) = box7225_13_gram57_run0 := by decide +kernel

private theorem box7225_13_gram57_run : box7225_13_gram56_left.bind (run row7225Orientation.signs 3 0x605265a3a673) = box7225_13_gram57_run0 :=
  box7225_13_gram57_run0_eq

def box7225_13_gram57 : Tree 12 := .close 3 0x605265a3a673
private theorem box7225_13_gram57_checked : box7225_13_gram57.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram57_run (by decide +kernel)

private def box7225_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram56_right.bind (run row7225Orientation.signs 32 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a486a340a3a983b083ba739073b063a063a6538453603272613261403165219780517021707250431093a8a6b7b8a7b3a787a375a340a3ba73a063a85340314310))).map Grid.toRows)
private def box7225_13_gram58_run0 : Option (Grid 12) := box7225_13_gram58_run0Rows.map Grid.ofRows
private theorem box7225_13_gram58_run0_eq : (box7225_13_gram56_right.bind (run row7225Orientation.signs 32 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a486a340a3a983b083ba739073b063a063a6538453603272613261403165219780517021707250431093a8a6b7b8a7b3a787a375a340a3ba73a063a85340314310)) = box7225_13_gram58_run0 := by decide +kernel

private def box7225_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram58_run0.bind (run row7225Orientation.signs 30 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a4))).map Grid.toRows)
private def box7225_13_gram58_run32 : Option (Grid 12) := box7225_13_gram58_run32Rows.map Grid.ofRows
private theorem box7225_13_gram58_run32_eq : (box7225_13_gram58_run0.bind (run row7225Orientation.signs 30 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a4)) = box7225_13_gram58_run32 := by decide +kernel

private theorem box7225_13_gram58_run : box7225_13_gram56_right.bind (run row7225Orientation.signs 62 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a486a340a3a983b083ba739073b063a063a6538453603272613261403165219780517021707250431093a8a6b7b8a7b3a787a375a340a3ba73a063a85340314310) = box7225_13_gram58_run32 :=
  run_from_eq row7225Orientation.signs 32 30 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a486a340a3a983b083ba739073b063a063a6538453603272613261403165219780517021707250431093a8a6b7b8a7b3a787a375a340a3ba73a063a85340314310 box7225_13_gram58_run0_eq (box7225_13_gram58_run32_eq)

def box7225_13_gram58 : Tree 12 := .close 62 0xb651b5416521b5a751b6b58661b5b165b15486a354a3ba738673a653b4534351b19454a3652187b054a0b480917021704310b5a7b586b086b36590a486a340a3a983b083ba739073b063a063a6538453603272613261403165219780517021707250431093a8a6b7b8a7b3a787a375a340a3ba73a063a85340314310
private theorem box7225_13_gram58_checked : box7225_13_gram58.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram58_run (by decide +kernel)

def box7225_13_gram56 : Tree 12 := .split 19 0x3210a6b7ba73b365b376b5737563a6537653652121707250b3a8726172514051517075a3a853 3 10 (-38014675865598) box7225_13_gram57 box7225_13_gram58
private theorem box7225_13_gram56_checked : box7225_13_gram56.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram56_run box7225_13_gram56_left_eq box7225_13_gram56_right_eq box7225_13_gram57_checked box7225_13_gram58_checked

def box7225_13_gram54 : Tree 12 := .split 6 0x873090737063a05360525120 3 5 (-61671859677312) box7225_13_gram55 box7225_13_gram56
private theorem box7225_13_gram54_checked : box7225_13_gram54.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram54_run box7225_13_gram54_left_eq box7225_13_gram54_right_eq box7225_13_gram55_checked box7225_13_gram56_checked

def box7225_13_gram50 : Tree 12 := .split 2 0x75a3a673 0 5 (122621638528392) box7225_13_gram51 box7225_13_gram54
private theorem box7225_13_gram50_checked : box7225_13_gram50.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram50_run box7225_13_gram50_left_eq box7225_13_gram50_right_eq box7225_13_gram51_checked box7225_13_gram54_checked

def box7225_13_gram48 : Tree 12 := .split 0 0x0 3 10 (-48347059628868) box7225_13_gram49 box7225_13_gram50
private theorem box7225_13_gram48_checked : box7225_13_gram48.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram48_run box7225_13_gram48_left_eq box7225_13_gram48_right_eq box7225_13_gram49_checked box7225_13_gram50_checked

private def box7225_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram47_right.bind (run row7225Orientation.signs 2 0x65215183))).map Grid.toRows)
private def box7225_13_gram59_run0 : Option (Grid 12) := box7225_13_gram59_run0Rows.map Grid.ofRows
private theorem box7225_13_gram59_run0_eq : (box7225_13_gram47_right.bind (run row7225Orientation.signs 2 0x65215183)) = box7225_13_gram59_run0 := by decide +kernel

private theorem box7225_13_gram59_run : box7225_13_gram47_right.bind (run row7225Orientation.signs 2 0x65215183) = box7225_13_gram59_run0 :=
  box7225_13_gram59_run0_eq

private def box7225_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram59_run0 0 0 3 10 (-48347059628868) false).map Grid.toRows)
private def box7225_13_gram59_left : Option (Grid 12) := box7225_13_gram59_leftRows.map Grid.ofRows
private theorem box7225_13_gram59_left_eq : splitChild? row7225Orientation.signs box7225_13_gram59_run0 0 0 3 10 (-48347059628868) false = box7225_13_gram59_left := by decide +kernel

private def box7225_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram59_run0 0 0 3 10 (-48347059628868) true).map Grid.toRows)
private def box7225_13_gram59_right : Option (Grid 12) := box7225_13_gram59_rightRows.map Grid.ofRows
private theorem box7225_13_gram59_right_eq : splitChild? row7225Orientation.signs box7225_13_gram59_run0 0 0 3 10 (-48347059628868) true = box7225_13_gram59_right := by decide +kernel

private def box7225_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram59_left.bind (run row7225Orientation.signs 13 0x63203210216565a3a6536052657165215170a68575a3a673a853))).map Grid.toRows)
private def box7225_13_gram60_run0 : Option (Grid 12) := box7225_13_gram60_run0Rows.map Grid.ofRows
private theorem box7225_13_gram60_run0_eq : (box7225_13_gram59_left.bind (run row7225Orientation.signs 13 0x63203210216565a3a6536052657165215170a68575a3a673a853)) = box7225_13_gram60_run0 := by decide +kernel

private theorem box7225_13_gram60_run : box7225_13_gram59_left.bind (run row7225Orientation.signs 13 0x63203210216565a3a6536052657165215170a68575a3a673a853) = box7225_13_gram60_run0 :=
  box7225_13_gram60_run0_eq

def box7225_13_gram60 : Tree 12 := .close 13 0x63203210216565a3a6536052657165215170a68575a3a673a853
private theorem box7225_13_gram60_checked : box7225_13_gram60.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram60_run (by decide +kernel)

private def box7225_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram59_right.bind (run row7225Orientation.signs 2 0x517075a3))).map Grid.toRows)
private def box7225_13_gram61_run0 : Option (Grid 12) := box7225_13_gram61_run0Rows.map Grid.ofRows
private theorem box7225_13_gram61_run0_eq : (box7225_13_gram59_right.bind (run row7225Orientation.signs 2 0x517075a3)) = box7225_13_gram61_run0 := by decide +kernel

private theorem box7225_13_gram61_run : box7225_13_gram59_right.bind (run row7225Orientation.signs 2 0x517075a3) = box7225_13_gram61_run0 :=
  box7225_13_gram61_run0_eq

private def box7225_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram61_run0 0 0 0 5 (122621638528392) false).map Grid.toRows)
private def box7225_13_gram61_left : Option (Grid 12) := box7225_13_gram61_leftRows.map Grid.ofRows
private theorem box7225_13_gram61_left_eq : splitChild? row7225Orientation.signs box7225_13_gram61_run0 0 0 0 5 (122621638528392) false = box7225_13_gram61_left := by decide +kernel

private def box7225_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_13_gram61_run0 0 0 0 5 (122621638528392) true).map Grid.toRows)
private def box7225_13_gram61_right : Option (Grid 12) := box7225_13_gram61_rightRows.map Grid.ofRows
private theorem box7225_13_gram61_right_eq : splitChild? row7225Orientation.signs box7225_13_gram61_run0 0 0 0 5 (122621638528392) true = box7225_13_gram61_right := by decide +kernel

private def box7225_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram61_left.bind (run row7225Orientation.signs 5 0x20535032325121505130))).map Grid.toRows)
private def box7225_13_gram62_run0 : Option (Grid 12) := box7225_13_gram62_run0Rows.map Grid.ofRows
private theorem box7225_13_gram62_run0_eq : (box7225_13_gram61_left.bind (run row7225Orientation.signs 5 0x20535032325121505130)) = box7225_13_gram62_run0 := by decide +kernel

private theorem box7225_13_gram62_run : box7225_13_gram61_left.bind (run row7225Orientation.signs 5 0x20535032325121505130) = box7225_13_gram62_run0 :=
  box7225_13_gram62_run0_eq

def box7225_13_gram62 : Tree 12 := .close 5 0x20535032325121505130
private theorem box7225_13_gram62_checked : box7225_13_gram62.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box7225_13_gram62_run (by decide +kernel)

private def box7225_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram61_right.bind (run row7225Orientation.signs 26 0x54b354a3b5737563b543435165215130213053203210b36554a3b573756365213250213054104310321032514051215051305120))).map Grid.toRows)
private def box7225_13_gram63_run0 : Option (Grid 12) := box7225_13_gram63_run0Rows.map Grid.ofRows
private theorem box7225_13_gram63_run0_eq : (box7225_13_gram61_right.bind (run row7225Orientation.signs 26 0x54b354a3b5737563b543435165215130213053203210b36554a3b573756365213250213054104310321032514051215051305120)) = box7225_13_gram63_run0 := by decide +kernel

private theorem box7225_13_gram63_run : box7225_13_gram61_right.bind (run row7225Orientation.signs 26 0x54b354a3b5737563b543435165215130213053203210b36554a3b573756365213250213054104310321032514051215051305120) = box7225_13_gram63_run0 :=
  box7225_13_gram63_run0_eq

def box7225_13_gram63 : Tree 12 := .close 26 0x54b354a3b5737563b543435165215130213053203210b36554a3b573756365213250213054104310321032514051215051305120
private theorem box7225_13_gram63_checked : box7225_13_gram63.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram63_run (by decide +kernel)

def box7225_13_gram61 : Tree 12 := .split 2 0x517075a3 0 5 (122621638528392) box7225_13_gram62 box7225_13_gram63
private theorem box7225_13_gram61_checked : box7225_13_gram61.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram61_run box7225_13_gram61_left_eq box7225_13_gram61_right_eq box7225_13_gram62_checked box7225_13_gram63_checked

def box7225_13_gram59 : Tree 12 := .split 2 0x65215183 3 10 (-48347059628868) box7225_13_gram60 box7225_13_gram61
private theorem box7225_13_gram59_checked : box7225_13_gram59.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram59_run box7225_13_gram59_left_eq box7225_13_gram59_right_eq box7225_13_gram60_checked box7225_13_gram61_checked

def box7225_13_gram47 : Tree 12 := .split 0 0x0 3 5 (-50342003818984) box7225_13_gram48 box7225_13_gram59
private theorem box7225_13_gram47_checked : box7225_13_gram47.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box7225_13_gram47_run box7225_13_gram47_left_eq box7225_13_gram47_right_eq box7225_13_gram48_checked box7225_13_gram59_checked

private def box7225_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram46_right.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b87043707230213061203210b165a153726140316521b57043707530213076b8b187b086a68581635163506340316521b8704370326051608730613080637063b062a05260525120))).map Grid.toRows)
private def box7225_13_gram64_run0 : Option (Grid 12) := box7225_13_gram64_run0Rows.map Grid.ofRows
private theorem box7225_13_gram64_run0_eq : (box7225_13_gram46_right.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b87043707230213061203210b165a153726140316521b57043707530213076b8b187b086a68581635163506340316521b8704370326051608730613080637063b062a05260525120)) = box7225_13_gram64_run0 := by decide +kernel

private def box7225_13_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram64_run0.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b870437072302130))).map Grid.toRows)
private def box7225_13_gram64_run32 : Option (Grid 12) := box7225_13_gram64_run32Rows.map Grid.ofRows
private theorem box7225_13_gram64_run32_eq : (box7225_13_gram64_run0.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b870437072302130)) = box7225_13_gram64_run32 := by decide +kernel

private def box7225_13_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram64_run32.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b870))).map Grid.toRows)
private def box7225_13_gram64_run64 : Option (Grid 12) := box7225_13_gram64_run64Rows.map Grid.ofRows
private theorem box7225_13_gram64_run64_eq : (box7225_13_gram64_run32.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b870)) = box7225_13_gram64_run64 := by decide +kernel

private def box7225_13_gram64_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_13_gram64_run64.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0))).map Grid.toRows)
private def box7225_13_gram64_run96 : Option (Grid 12) := box7225_13_gram64_run96Rows.map Grid.ofRows
private theorem box7225_13_gram64_run96_eq : (box7225_13_gram64_run64.bind (run row7225Orientation.signs 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0)) = box7225_13_gram64_run96 := by decide +kernel

private theorem box7225_13_gram64_run : box7225_13_gram46_right.bind (run row7225Orientation.signs 128 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b87043707230213061203210b165a153726140316521b57043707530213076b8b187b086a68581635163506340316521b8704370326051608730613080637063b062a05260525120) = box7225_13_gram64_run96 :=
  run_from_eq row7225Orientation.signs 32 96 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b87043707230213061203210b165a153726140316521b57043707530213076b8b187b086a68581635163506340316521b8704370326051608730613080637063b062a05260525120 box7225_13_gram64_run0_eq (run_from_eq row7225Orientation.signs 32 64 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b870437072302130 box7225_13_gram64_run32_eq (run_from_eq row7225Orientation.signs 32 32 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b870 box7225_13_gram64_run64_eq (box7225_13_gram64_run96_eq)))

def box7225_13_gram64 : Tree 12 := .close 128 0xb541b52154a0b480b27072302130321040b851b6b0868465b165a065b1a4a163a063a65353625062603254b1ba71b57164516431403175216521432154a042a0b480b87032605160a250723061302130532043103210a6b7b086a285a8658265b165a165a063ba53a653b17250626032b571725142514051403175216521b8704370b270326051608730723071306130213076103210a6b7b286b086b365b1655163706350626032ba71b571726132618231403175216521b87043707230213061203210b165a153726140316521b57043707530213076b8b187b086a68581635163506340316521b8704370326051608730613080637063b062a05260525120
private theorem box7225_13_gram64_checked : box7225_13_gram64.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box7225_13_gram64_run (by decide +kernel)

def box7225_13_gram46 : Tree 12 := .split 2 0x75a3a853 0 5 (141609507813605) box7225_13_gram47 box7225_13_gram64
private theorem box7225_13_gram46_checked : box7225_13_gram46.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram46_run box7225_13_gram46_left_eq box7225_13_gram46_right_eq box7225_13_gram47_checked box7225_13_gram64_checked

def box7225_13_gram44 : Tree 12 := .split 0 0x0 3 10 (-69011827155408) box7225_13_gram45 box7225_13_gram46
theorem box7225_13_gram44_checked : box7225_13_gram44.checkToFrom row7225Orientation.signs (fun _ => false) box7225_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_13_gram44_run box7225_13_gram44_left_eq box7225_13_gram44_right_eq box7225_13_gram45_checked box7225_13_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
