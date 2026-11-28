module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram390_right.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_5_gram412_run0 : Option (Grid 11) := box36647_5_gram412_run0Rows.map Grid.ofRows
private theorem box36647_5_gram412_run0_eq : (box36647_5_gram390_right.bind (run row36647Orientation.signs 1 0xa964)) = box36647_5_gram412_run0 := by decide +kernel

private theorem box36647_5_gram412_run : box36647_5_gram390_right.bind (run row36647Orientation.signs 1 0xa964) = box36647_5_gram412_run0 :=
  box36647_5_gram412_run0_eq

private def box36647_5_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram412_run0 0 0 5 6 (43582074770383) false).map Grid.toRows)
private def box36647_5_gram412_left : Option (Grid 11) := box36647_5_gram412_leftRows.map Grid.ofRows
private theorem box36647_5_gram412_left_eq : splitChild? row36647Orientation.signs box36647_5_gram412_run0 0 0 5 6 (43582074770383) false = box36647_5_gram412_left := by decide +kernel

private def box36647_5_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram412_run0 0 0 5 6 (43582074770383) true).map Grid.toRows)
private def box36647_5_gram412_right : Option (Grid 11) := box36647_5_gram412_rightRows.map Grid.ofRows
private theorem box36647_5_gram412_right_eq : splitChild? row36647Orientation.signs box36647_5_gram412_run0 0 0 5 6 (43582074770383) true = box36647_5_gram412_right := by decide +kernel

private def box36647_5_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram412_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5))).map Grid.toRows)
private def box36647_5_gram413_run0 : Option (Grid 11) := box36647_5_gram413_run0Rows.map Grid.ofRows
private theorem box36647_5_gram413_run0_eq : (box36647_5_gram412_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5)) = box36647_5_gram413_run0 := by decide +kernel

private theorem box36647_5_gram413_run : box36647_5_gram412_left.bind (run row36647Orientation.signs 3 0x65a2a26561a5) = box36647_5_gram413_run0 :=
  box36647_5_gram413_run0_eq

private def box36647_5_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram413_run0 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram413_left : Option (Grid 11) := box36647_5_gram413_leftRows.map Grid.ofRows
private theorem box36647_5_gram413_left_eq : splitChild? row36647Orientation.signs box36647_5_gram413_run0 0 0 4 5 (171261116067000) false = box36647_5_gram413_left := by decide +kernel

private def box36647_5_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram413_run0 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram413_right : Option (Grid 11) := box36647_5_gram413_rightRows.map Grid.ofRows
private theorem box36647_5_gram413_right_eq : splitChild? row36647Orientation.signs box36647_5_gram413_run0 0 0 4 5 (171261116067000) true = box36647_5_gram413_right := by decide +kernel

private def box36647_5_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram413_left.bind (run row36647Orientation.signs 3 0x619491546154))).map Grid.toRows)
private def box36647_5_gram414_run0 : Option (Grid 11) := box36647_5_gram414_run0Rows.map Grid.ofRows
private theorem box36647_5_gram414_run0_eq : (box36647_5_gram413_left.bind (run row36647Orientation.signs 3 0x619491546154)) = box36647_5_gram414_run0 := by decide +kernel

private theorem box36647_5_gram414_run : box36647_5_gram413_left.bind (run row36647Orientation.signs 3 0x619491546154) = box36647_5_gram414_run0 :=
  box36647_5_gram414_run0_eq

def box36647_5_gram414 : Tree 11 := .close 3 0x619491546154
private theorem box36647_5_gram414_checked : box36647_5_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram413_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram414_run (by decide +kernel)

private def box36647_5_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram413_right.bind (run row36647Orientation.signs 6 0x6154546161a4619491a4a451))).map Grid.toRows)
private def box36647_5_gram415_run0 : Option (Grid 11) := box36647_5_gram415_run0Rows.map Grid.ofRows
private theorem box36647_5_gram415_run0_eq : (box36647_5_gram413_right.bind (run row36647Orientation.signs 6 0x6154546161a4619491a4a451)) = box36647_5_gram415_run0 := by decide +kernel

private theorem box36647_5_gram415_run : box36647_5_gram413_right.bind (run row36647Orientation.signs 6 0x6154546161a4619491a4a451) = box36647_5_gram415_run0 :=
  box36647_5_gram415_run0_eq

def box36647_5_gram415 : Tree 11 := .close 6 0x6154546161a4619491a4a451
private theorem box36647_5_gram415_checked : box36647_5_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram413_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram415_run (by decide +kernel)

def box36647_5_gram413 : Tree 11 := .split 3 0x65a2a26561a5 4 5 (171261116067000) box36647_5_gram414 box36647_5_gram415
private theorem box36647_5_gram413_checked : box36647_5_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram413_run box36647_5_gram413_left_eq box36647_5_gram413_right_eq box36647_5_gram414_checked box36647_5_gram415_checked

private def box36647_5_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram412_right.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_5_gram416_run0 : Option (Grid 11) := box36647_5_gram416_run0Rows.map Grid.ofRows
private theorem box36647_5_gram416_run0_eq : (box36647_5_gram412_right.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_5_gram416_run0 := by decide +kernel

private theorem box36647_5_gram416_run : box36647_5_gram412_right.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_5_gram416_run0 :=
  box36647_5_gram416_run0_eq

private def box36647_5_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram416_run0 0 0 4 5 (171261116067000) false).map Grid.toRows)
private def box36647_5_gram416_left : Option (Grid 11) := box36647_5_gram416_leftRows.map Grid.ofRows
private theorem box36647_5_gram416_left_eq : splitChild? row36647Orientation.signs box36647_5_gram416_run0 0 0 4 5 (171261116067000) false = box36647_5_gram416_left := by decide +kernel

private def box36647_5_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram416_run0 0 0 4 5 (171261116067000) true).map Grid.toRows)
private def box36647_5_gram416_right : Option (Grid 11) := box36647_5_gram416_rightRows.map Grid.ofRows
private theorem box36647_5_gram416_right_eq : splitChild? row36647Orientation.signs box36647_5_gram416_run0 0 0 4 5 (171261116067000) true = box36647_5_gram416_right := by decide +kernel

private def box36647_5_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram416_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164715421546152425121a6769461949154))).map Grid.toRows)
private def box36647_5_gram417_run0 : Option (Grid 11) := box36647_5_gram417_run0Rows.map Grid.ofRows
private theorem box36647_5_gram417_run0_eq : (box36647_5_gram416_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164715421546152425121a6769461949154)) = box36647_5_gram417_run0 := by decide +kernel

private def box36647_5_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram417_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164))).map Grid.toRows)
private def box36647_5_gram417_run8 : Option (Grid 11) := box36647_5_gram417_run8Rows.map Grid.ofRows
private theorem box36647_5_gram417_run8_eq : (box36647_5_gram417_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164)) = box36647_5_gram417_run8 := by decide +kernel

private def box36647_5_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram417_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a4))).map Grid.toRows)
private def box36647_5_gram417_run16 : Option (Grid 11) := box36647_5_gram417_run16Rows.map Grid.ofRows
private theorem box36647_5_gram417_run16_eq : (box36647_5_gram417_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a4)) = box36647_5_gram417_run16 := by decide +kernel

private def box36647_5_gram417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram417_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a961645142516541))).map Grid.toRows)
private def box36647_5_gram417_run24 : Option (Grid 11) := box36647_5_gram417_run24Rows.map Grid.ofRows
private theorem box36647_5_gram417_run24_eq : (box36647_5_gram417_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642654293a1a7917691a961645142516541)) = box36647_5_gram417_run24 := by decide +kernel

private def box36647_5_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram417_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642))).map Grid.toRows)
private def box36647_5_gram417_run32 : Option (Grid 11) := box36647_5_gram417_run32Rows.map Grid.ofRows
private theorem box36647_5_gram417_run32_eq : (box36647_5_gram417_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a26571657642)) = box36647_5_gram417_run32 := by decide +kernel

private theorem box36647_5_gram417_run : box36647_5_gram416_left.bind (run row36647Orientation.signs 40 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164715421546152425121a6769461949154) = box36647_5_gram417_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164715421546152425121a6769461949154 box36647_5_gram417_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164 box36647_5_gram417_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a4 box36647_5_gram417_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x321032973197927672a5a26571657642654293a1a7917691a961645142516541 box36647_5_gram417_run24_eq (box36647_5_gram417_run32_eq))))

def box36647_5_gram417 : Tree 11 := .close 40 0x321032973197927672a5a26571657642654293a1a7917691a9616451425165413120321021a64296927692a491a461a47154a4626152a9617451425131209164715421546152425121a6769461949154
private theorem box36647_5_gram417_checked : box36647_5_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram416_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram417_run (by decide +kernel)

private def box36647_5_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram416_right.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541))).map Grid.toRows)
private def box36647_5_gram418_run0 : Option (Grid 11) := box36647_5_gram418_run0Rows.map Grid.ofRows
private theorem box36647_5_gram418_run0_eq : (box36647_5_gram416_right.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541)) = box36647_5_gram418_run0 := by decide +kernel

private def box36647_5_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run0.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a6))).map Grid.toRows)
private def box36647_5_gram418_run8 : Option (Grid 11) := box36647_5_gram418_run8Rows.map Grid.ofRows
private theorem box36647_5_gram418_run8_eq : (box36647_5_gram418_run0.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a6)) = box36647_5_gram418_run8 := by decide +kernel

private def box36647_5_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run8.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a6))).map Grid.toRows)
private def box36647_5_gram418_run16 : Option (Grid 11) := box36647_5_gram418_run16Rows.map Grid.ofRows
private theorem box36647_5_gram418_run16_eq : (box36647_5_gram418_run8.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a6)) = box36647_5_gram418_run16 := by decide +kernel

private def box36647_5_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run16.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254))).map Grid.toRows)
private def box36647_5_gram418_run24 : Option (Grid 11) := box36647_5_gram418_run24Rows.map Grid.ofRows
private theorem box36647_5_gram418_run24_eq : (box36647_5_gram418_run16.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254)) = box36647_5_gram418_run24 := by decide +kernel

private def box36647_5_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run24.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a4618541312032103197))).map Grid.toRows)
private def box36647_5_gram418_run32 : Option (Grid 11) := box36647_5_gram418_run32Rows.map Grid.ofRows
private theorem box36647_5_gram418_run32_eq : (box36647_5_gram418_run24.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a49372873293a17691a961a4618541312032103197)) = box36647_5_gram418_run32 := by decide +kernel

private def box36647_5_gram418_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run32.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a493728732))).map Grid.toRows)
private def box36647_5_gram418_run40 : Option (Grid 11) := box36647_5_gram418_run40Rows.map Grid.ofRows
private theorem box36647_5_gram418_run40_eq : (box36647_5_gram418_run32.bind (run row36647Orientation.signs 8 0x3120321031973287827621768765716561a493728732)) = box36647_5_gram418_run40 := by decide +kernel

private def box36647_5_gram418_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram418_run40.bind (run row36647Orientation.signs 3 0x312032103197))).map Grid.toRows)
private def box36647_5_gram418_run48 : Option (Grid 11) := box36647_5_gram418_run48Rows.map Grid.ofRows
private theorem box36647_5_gram418_run48_eq : (box36647_5_gram418_run40.bind (run row36647Orientation.signs 3 0x312032103197)) = box36647_5_gram418_run48 := by decide +kernel

private theorem box36647_5_gram418_run : box36647_5_gram416_right.bind (run row36647Orientation.signs 51 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541) = box36647_5_gram418_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541 box36647_5_gram418_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a6 box36647_5_gram418_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a6 box36647_5_gram418_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254 box36647_5_gram418_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x3120321031973287827621768765716561a49372873293a17691a961a4618541312032103197 box36647_5_gram418_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x3120321031973287827621768765716561a493728732 box36647_5_gram418_run40_eq (box36647_5_gram418_run48_eq))))))

def box36647_5_gram418 : Tree 11 := .close 51 0x3120321031973287827621768765716561a49372873293a17691a961a461854131203210319782a681a621a6716586a491a461a48254615293a17691a961a4614251312021a691a461a4619471546152a961745121a691a46194a96491547154a45174519541
private theorem box36647_5_gram418_checked : box36647_5_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram416_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram418_run (by decide +kernel)

def box36647_5_gram416 : Tree 11 := .split 3 0x42a6a2656152 4 5 (171261116067000) box36647_5_gram417 box36647_5_gram418
private theorem box36647_5_gram416_checked : box36647_5_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram412_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram416_run box36647_5_gram416_left_eq box36647_5_gram416_right_eq box36647_5_gram417_checked box36647_5_gram418_checked

def box36647_5_gram412 : Tree 11 := .split 1 0xa964 5 6 (43582074770383) box36647_5_gram413 box36647_5_gram416
theorem box36647_5_gram412_checked : box36647_5_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram390_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram412_run box36647_5_gram412_left_eq box36647_5_gram412_right_eq box36647_5_gram413_checked box36647_5_gram416_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
