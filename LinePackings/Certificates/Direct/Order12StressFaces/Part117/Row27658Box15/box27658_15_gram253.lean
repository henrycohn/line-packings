module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box15.Bounds

/-! # Gram checks for row 27658 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram227_right.bind (run row27658Orientation.signs 12 0xb290b740b083925390535341b38443718071507132707310))).map Grid.toRows)
private def box27658_15_gram253_run0 : Option (Grid 12) := box27658_15_gram253_run0Rows.map Grid.ofRows
private theorem box27658_15_gram253_run0_eq : (box27658_15_gram227_right.bind (run row27658Orientation.signs 12 0xb290b740b083925390535341b38443718071507132707310)) = box27658_15_gram253_run0 := by decide +kernel

private theorem box27658_15_gram253_run : box27658_15_gram227_right.bind (run row27658Orientation.signs 12 0xb290b740b083925390535341b38443718071507132707310) = box27658_15_gram253_run0 :=
  box27658_15_gram253_run0_eq

private def box27658_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram253_run0 0 0 1 7 (-79547936508862) false).map Grid.toRows)
private def box27658_15_gram253_left : Option (Grid 12) := box27658_15_gram253_leftRows.map Grid.ofRows
private theorem box27658_15_gram253_left_eq : splitChild? row27658Orientation.signs box27658_15_gram253_run0 0 0 1 7 (-79547936508862) false = box27658_15_gram253_left := by decide +kernel

private def box27658_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram253_run0 0 0 1 7 (-79547936508862) true).map Grid.toRows)
private def box27658_15_gram253_right : Option (Grid 12) := box27658_15_gram253_rightRows.map Grid.ofRows
private theorem box27658_15_gram253_right_eq : splitChild? row27658Orientation.signs box27658_15_gram253_run0 0 0 1 7 (-79547936508862) true = box27658_15_gram253_right := by decide +kernel

private def box27658_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram253_left.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_15_gram254_run0 : Option (Grid 12) := box27658_15_gram254_run0Rows.map Grid.ofRows
private theorem box27658_15_gram254_run0_eq : (box27658_15_gram253_left.bind (run row27658Orientation.signs 1 0x7210)) = box27658_15_gram254_run0 := by decide +kernel

private theorem box27658_15_gram254_run : box27658_15_gram253_left.bind (run row27658Orientation.signs 1 0x7210) = box27658_15_gram254_run0 :=
  box27658_15_gram254_run0_eq

def box27658_15_gram254 : Tree 12 := .close 1 0x7210
private theorem box27658_15_gram254_checked : box27658_15_gram254.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram253_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram254_run (by decide +kernel)

private def box27658_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram253_right.bind (run row27658Orientation.signs 3 0x853054715071))).map Grid.toRows)
private def box27658_15_gram255_run0 : Option (Grid 12) := box27658_15_gram255_run0Rows.map Grid.ofRows
private theorem box27658_15_gram255_run0_eq : (box27658_15_gram253_right.bind (run row27658Orientation.signs 3 0x853054715071)) = box27658_15_gram255_run0 := by decide +kernel

private theorem box27658_15_gram255_run : box27658_15_gram253_right.bind (run row27658Orientation.signs 3 0x853054715071) = box27658_15_gram255_run0 :=
  box27658_15_gram255_run0_eq

private def box27658_15_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram255_run0 0 0 0 7 (128318409322217) false).map Grid.toRows)
private def box27658_15_gram255_left : Option (Grid 12) := box27658_15_gram255_leftRows.map Grid.ofRows
private theorem box27658_15_gram255_left_eq : splitChild? row27658Orientation.signs box27658_15_gram255_run0 0 0 0 7 (128318409322217) false = box27658_15_gram255_left := by decide +kernel

private def box27658_15_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram255_run0 0 0 0 7 (128318409322217) true).map Grid.toRows)
private def box27658_15_gram255_right : Option (Grid 12) := box27658_15_gram255_rightRows.map Grid.ofRows
private theorem box27658_15_gram255_right_eq : splitChild? row27658Orientation.signs box27658_15_gram255_run0 0 0 0 7 (128318409322217) true = box27658_15_gram255_right := by decide +kernel

private def box27658_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram255_left.bind (run row27658Orientation.signs 20 0xb19365bab6959174b5939740954090539540657353414031b3846173217376324371827032707310))).map Grid.toRows)
private def box27658_15_gram256_run0 : Option (Grid 12) := box27658_15_gram256_run0Rows.map Grid.ofRows
private theorem box27658_15_gram256_run0_eq : (box27658_15_gram255_left.bind (run row27658Orientation.signs 20 0xb19365bab6959174b5939740954090539540657353414031b3846173217376324371827032707310)) = box27658_15_gram256_run0 := by decide +kernel

private theorem box27658_15_gram256_run : box27658_15_gram255_left.bind (run row27658Orientation.signs 20 0xb19365bab6959174b5939740954090539540657353414031b3846173217376324371827032707310) = box27658_15_gram256_run0 :=
  box27658_15_gram256_run0_eq

private def box27658_15_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram256_run0 0 0 1 7 (-75840822351621) false).map Grid.toRows)
private def box27658_15_gram256_left : Option (Grid 12) := box27658_15_gram256_leftRows.map Grid.ofRows
private theorem box27658_15_gram256_left_eq : splitChild? row27658Orientation.signs box27658_15_gram256_run0 0 0 1 7 (-75840822351621) false = box27658_15_gram256_left := by decide +kernel

private def box27658_15_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_15_gram256_run0 0 0 1 7 (-75840822351621) true).map Grid.toRows)
private def box27658_15_gram256_right : Option (Grid 12) := box27658_15_gram256_rightRows.map Grid.ofRows
private theorem box27658_15_gram256_right_eq : splitChild? row27658Orientation.signs box27658_15_gram256_run0 0 0 1 7 (-75840822351621) true = box27658_15_gram256_right := by decide +kernel

private def box27658_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram256_left.bind (run row27658Orientation.signs 32 0xa653a3b2a35263526532b2815341827065baa3b963b9b6a5b2a5b695a265b384b184b593b1936573847352738173217380739143763253714371327021707310))).map Grid.toRows)
private def box27658_15_gram257_run0 : Option (Grid 12) := box27658_15_gram257_run0Rows.map Grid.ofRows
private theorem box27658_15_gram257_run0_eq : (box27658_15_gram256_left.bind (run row27658Orientation.signs 32 0xa653a3b2a35263526532b2815341827065baa3b963b9b6a5b2a5b695a265b384b184b593b1936573847352738173217380739143763253714371327021707310)) = box27658_15_gram257_run0 := by decide +kernel

private theorem box27658_15_gram257_run : box27658_15_gram256_left.bind (run row27658Orientation.signs 32 0xa653a3b2a35263526532b2815341827065baa3b963b9b6a5b2a5b695a265b384b184b593b1936573847352738173217380739143763253714371327021707310) = box27658_15_gram257_run0 :=
  box27658_15_gram257_run0_eq

def box27658_15_gram257 : Tree 12 := .close 32 0xa653a3b2a35263526532b2815341827065baa3b963b9b6a5b2a5b695a265b384b184b593b1936573847352738173217380739143763253714371327021707310
private theorem box27658_15_gram257_checked : box27658_15_gram257.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram256_left = true :=
  Tree.checkToFrom_close_eq box27658_15_gram257_run (by decide +kernel)

private def box27658_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram256_right.bind (run row27658Orientation.signs 32 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b19386739253905365325031b59097409540914065bab695b0849174b593657352739053b78153415041403197409540b384b18490536132b2818571847154714371827150712170))).map Grid.toRows)
private def box27658_15_gram258_run0 : Option (Grid 12) := box27658_15_gram258_run0Rows.map Grid.ofRows
private theorem box27658_15_gram258_run0_eq : (box27658_15_gram256_right.bind (run row27658Orientation.signs 32 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b19386739253905365325031b59097409540914065bab695b0849174b593657352739053b78153415041403197409540b384b18490536132b2818571847154714371827150712170)) = box27658_15_gram258_run0 := by decide +kernel

private def box27658_15_gram258_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram258_run0.bind (run row27658Orientation.signs 32 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b193867392539053))).map Grid.toRows)
private def box27658_15_gram258_run32 : Option (Grid 12) := box27658_15_gram258_run32Rows.map Grid.ofRows
private theorem box27658_15_gram258_run32_eq : (box27658_15_gram258_run0.bind (run row27658Orientation.signs 32 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b193867392539053)) = box27658_15_gram258_run32 := by decide +kernel

private def box27658_15_gram258_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram258_run32.bind (run row27658Orientation.signs 12 0x653265ba63b95297b6a5329597659265b593b683b3526352))).map Grid.toRows)
private def box27658_15_gram258_run64 : Option (Grid 12) := box27658_15_gram258_run64Rows.map Grid.ofRows
private theorem box27658_15_gram258_run64_eq : (box27658_15_gram258_run32.bind (run row27658Orientation.signs 12 0x653265ba63b95297b6a5329597659265b593b683b3526352)) = box27658_15_gram258_run64 := by decide +kernel

private theorem box27658_15_gram258_run : box27658_15_gram256_right.bind (run row27658Orientation.signs 76 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b19386739253905365325031b59097409540914065bab695b0849174b593657352739053b78153415041403197409540b384b18490536132b2818571847154714371827150712170) = box27658_15_gram258_run64 :=
  run_from_eq row27658Orientation.signs 32 44 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b19386739253905365325031b59097409540914065bab695b0849174b593657352739053b78153415041403197409540b384b18490536132b2818571847154714371827150712170 box27658_15_gram258_run0_eq (run_from_eq row27658Orientation.signs 32 12 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b193867392539053 box27658_15_gram258_run32_eq (box27658_15_gram258_run64_eq))

def box27658_15_gram258 : Tree 12 := .close 76 0x653265ba63b95297b6a5329597659265b593b683b3526352763286b1b6718671b590974065ba86b9b296b6a56395987561759265b593b1939853b092b671954065bab296b6a5b695617592659174b593b19386739253905365325031b59097409540914065bab695b0849174b593657352739053b78153415041403197409540b384b18490536132b2818571847154714371827150712170
private theorem box27658_15_gram258_checked : box27658_15_gram258.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram256_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram258_run (by decide +kernel)

def box27658_15_gram256 : Tree 12 := .split 20 0xb19365bab6959174b5939740954090539540657353414031b3846173217376324371827032707310 1 7 (-75840822351621) box27658_15_gram257 box27658_15_gram258
private theorem box27658_15_gram256_checked : box27658_15_gram256.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram255_left = true :=
  Tree.checkToFrom_split_eq box27658_15_gram256_run box27658_15_gram256_left_eq box27658_15_gram256_right_eq box27658_15_gram257_checked box27658_15_gram258_checked

private def box27658_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_15_gram255_right.bind (run row27658Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27658_15_gram259_run0 : Option (Grid 12) := box27658_15_gram259_run0Rows.map Grid.ofRows
private theorem box27658_15_gram259_run0_eq : (box27658_15_gram255_right.bind (run row27658Orientation.signs 1 0x7210)) = box27658_15_gram259_run0 := by decide +kernel

private theorem box27658_15_gram259_run : box27658_15_gram255_right.bind (run row27658Orientation.signs 1 0x7210) = box27658_15_gram259_run0 :=
  box27658_15_gram259_run0_eq

def box27658_15_gram259 : Tree 12 := .close 1 0x7210
private theorem box27658_15_gram259_checked : box27658_15_gram259.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram255_right = true :=
  Tree.checkToFrom_close_eq box27658_15_gram259_run (by decide +kernel)

def box27658_15_gram255 : Tree 12 := .split 3 0x853054715071 0 7 (128318409322217) box27658_15_gram256 box27658_15_gram259
private theorem box27658_15_gram255_checked : box27658_15_gram255.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram253_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram255_run box27658_15_gram255_left_eq box27658_15_gram255_right_eq box27658_15_gram256_checked box27658_15_gram259_checked

def box27658_15_gram253 : Tree 12 := .split 12 0xb290b740b083925390535341b38443718071507132707310 1 7 (-79547936508862) box27658_15_gram254 box27658_15_gram255
theorem box27658_15_gram253_checked : box27658_15_gram253.checkToFrom row27658Orientation.signs (fun _ => false) box27658_15_gram227_right = true :=
  Tree.checkToFrom_split_eq box27658_15_gram253_run box27658_15_gram253_left_eq box27658_15_gram253_right_eq box27658_15_gram254_checked box27658_15_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
