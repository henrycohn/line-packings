module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box11.Bounds

/-! # Gram checks for row 13231 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031))).map Grid.toRows)
private def box13231_11_gram23_run0 : Option (Grid 12) := box13231_11_gram23_run0Rows.map Grid.ofRows
private theorem box13231_11_gram23_run0_eq : (box13231_11_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031)) = box13231_11_gram23_run0 := by decide +kernel

private theorem box13231_11_gram23_run : box13231_11_gram22_left.bind (run row13231Orientation.signs 4 0xb054504354b34031) = box13231_11_gram23_run0 :=
  box13231_11_gram23_run0_eq

private def box13231_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram23_run0 0 0 4 7 (-93393977152715) false).map Grid.toRows)
private def box13231_11_gram23_left : Option (Grid 12) := box13231_11_gram23_leftRows.map Grid.ofRows
private theorem box13231_11_gram23_left_eq : splitChild? row13231Orientation.signs box13231_11_gram23_run0 0 0 4 7 (-93393977152715) false = box13231_11_gram23_left := by decide +kernel

private def box13231_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram23_run0 0 0 4 7 (-93393977152715) true).map Grid.toRows)
private def box13231_11_gram23_right : Option (Grid 12) := box13231_11_gram23_rightRows.map Grid.ofRows
private theorem box13231_11_gram23_right_eq : splitChild? row13231Orientation.signs box13231_11_gram23_run0 0 0 4 7 (-93393977152715) true = box13231_11_gram23_right := by decide +kernel

private def box13231_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174))).map Grid.toRows)
private def box13231_11_gram24_run0 : Option (Grid 12) := box13231_11_gram24_run0Rows.map Grid.ofRows
private theorem box13231_11_gram24_run0_eq : (box13231_11_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174)) = box13231_11_gram24_run0 := by decide +kernel

private theorem box13231_11_gram24_run : box13231_11_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174) = box13231_11_gram24_run0 :=
  box13231_11_gram24_run0_eq

private def box13231_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram24_run0 0 0 3 4 (47528003576964) false).map Grid.toRows)
private def box13231_11_gram24_left : Option (Grid 12) := box13231_11_gram24_leftRows.map Grid.ofRows
private theorem box13231_11_gram24_left_eq : splitChild? row13231Orientation.signs box13231_11_gram24_run0 0 0 3 4 (47528003576964) false = box13231_11_gram24_left := by decide +kernel

private def box13231_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram24_run0 0 0 3 4 (47528003576964) true).map Grid.toRows)
private def box13231_11_gram24_right : Option (Grid 12) := box13231_11_gram24_rightRows.map Grid.ofRows
private theorem box13231_11_gram24_right_eq : splitChild? row13231Orientation.signs box13231_11_gram24_run0 0 0 3 4 (47528003576964) true = box13231_11_gram24_right := by decide +kernel

private def box13231_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram24_left.bind (run row13231Orientation.signs 15 0x7043504354b370b3b043b3a7a374a354b05454b3a5b77543504390414031))).map Grid.toRows)
private def box13231_11_gram25_run0 : Option (Grid 12) := box13231_11_gram25_run0Rows.map Grid.ofRows
private theorem box13231_11_gram25_run0_eq : (box13231_11_gram24_left.bind (run row13231Orientation.signs 15 0x7043504354b370b3b043b3a7a374a354b05454b3a5b77543504390414031)) = box13231_11_gram25_run0 := by decide +kernel

private theorem box13231_11_gram25_run : box13231_11_gram24_left.bind (run row13231Orientation.signs 15 0x7043504354b370b3b043b3a7a374a354b05454b3a5b77543504390414031) = box13231_11_gram25_run0 :=
  box13231_11_gram25_run0_eq

private def box13231_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram25_run0 0 0 4 7 (-104710311610651) false).map Grid.toRows)
private def box13231_11_gram25_left : Option (Grid 12) := box13231_11_gram25_leftRows.map Grid.ofRows
private theorem box13231_11_gram25_left_eq : splitChild? row13231Orientation.signs box13231_11_gram25_run0 0 0 4 7 (-104710311610651) false = box13231_11_gram25_left := by decide +kernel

private def box13231_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram25_run0 0 0 4 7 (-104710311610651) true).map Grid.toRows)
private def box13231_11_gram25_right : Option (Grid 12) := box13231_11_gram25_rightRows.map Grid.ofRows
private theorem box13231_11_gram25_right_eq : splitChild? row13231Orientation.signs box13231_11_gram25_run0 0 0 4 7 (-104710311610651) true = box13231_11_gram25_right := by decide +kernel

private def box13231_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram25_left.bind (run row13231Orientation.signs 32 0x7096605276a165a1904197806170512040986197609790765143605276a191706170612090a650436052a071a1b4a0b476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b4ba74a374a17484737543))).map Grid.toRows)
private def box13231_11_gram26_run0 : Option (Grid 12) := box13231_11_gram26_run0Rows.map Grid.ofRows
private theorem box13231_11_gram26_run0_eq : (box13231_11_gram25_left.bind (run row13231Orientation.signs 32 0x7096605276a165a1904197806170512040986197609790765143605276a191706170612090a650436052a071a1b4a0b476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b4ba74a374a17484737543)) = box13231_11_gram26_run0 := by decide +kernel

private def box13231_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram26_run0.bind (run row13231Orientation.signs 10 0x7096605276a165a1904197806170512040986197))).map Grid.toRows)
private def box13231_11_gram26_run32 : Option (Grid 12) := box13231_11_gram26_run32Rows.map Grid.ofRows
private theorem box13231_11_gram26_run32_eq : (box13231_11_gram26_run0.bind (run row13231Orientation.signs 10 0x7096605276a165a1904197806170512040986197)) = box13231_11_gram26_run32 := by decide +kernel

private theorem box13231_11_gram26_run : box13231_11_gram25_left.bind (run row13231Orientation.signs 42 0x7096605276a165a1904197806170512040986197609790765143605276a191706170612090a650436052a071a1b4a0b476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b4ba74a374a17484737543) = box13231_11_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x7096605276a165a1904197806170512040986197609790765143605276a191706170612090a650436052a071a1b4a0b476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b4ba74a374a17484737543 box13231_11_gram26_run0_eq (box13231_11_gram26_run32_eq)

def box13231_11_gram26 : Tree 12 := .close 42 0x7096605276a165a1904197806170512040986197609790765143605276a191706170612090a650436052a071a1b4a0b476a465a46194a974b17454b39071a9b7a5b7b3a7b1a76497a3b4ba74a374a17484737543
private theorem box13231_11_gram26_checked : box13231_11_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram26_run (by decide +kernel)

private def box13231_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram25_right.bind (run row13231Orientation.signs 30 0x90a66052a0b465a454b3b0435043a071a5b7b3a7a3b4a1b4a0b4b9a45384a974b17454b3a9b7b3a7b1a7a3b4b6a476a4ba7451748473754370435120))).map Grid.toRows)
private def box13231_11_gram27_run0 : Option (Grid 12) := box13231_11_gram27_run0Rows.map Grid.ofRows
private theorem box13231_11_gram27_run0_eq : (box13231_11_gram25_right.bind (run row13231Orientation.signs 30 0x90a66052a0b465a454b3b0435043a071a5b7b3a7a3b4a1b4a0b4b9a45384a974b17454b3a9b7b3a7b1a7a3b4b6a476a4ba7451748473754370435120)) = box13231_11_gram27_run0 := by decide +kernel

private theorem box13231_11_gram27_run : box13231_11_gram25_right.bind (run row13231Orientation.signs 30 0x90a66052a0b465a454b3b0435043a071a5b7b3a7a3b4a1b4a0b4b9a45384a974b17454b3a9b7b3a7b1a7a3b4b6a476a4ba7451748473754370435120) = box13231_11_gram27_run0 :=
  box13231_11_gram27_run0_eq

private def box13231_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram27_run0 0 0 3 4 (36511986991031) false).map Grid.toRows)
private def box13231_11_gram27_left : Option (Grid 12) := box13231_11_gram27_leftRows.map Grid.ofRows
private theorem box13231_11_gram27_left_eq : splitChild? row13231Orientation.signs box13231_11_gram27_run0 0 0 3 4 (36511986991031) false = box13231_11_gram27_left := by decide +kernel

private def box13231_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram27_run0 0 0 3 4 (36511986991031) true).map Grid.toRows)
private def box13231_11_gram27_right : Option (Grid 12) := box13231_11_gram27_rightRows.map Grid.ofRows
private theorem box13231_11_gram27_right_eq : splitChild? row13231Orientation.signs box13231_11_gram27_run0 0 0 3 4 (36511986991031) true = box13231_11_gram27_right := by decide +kernel

private def box13231_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram27_left.bind (run row13231Orientation.signs 25 0x409890a6a096605265a1a0716170612060b9a5b7b0a790a6a1b4a0b46194908484737543b143914371435143704350434031))).map Grid.toRows)
private def box13231_11_gram28_run0 : Option (Grid 12) := box13231_11_gram28_run0Rows.map Grid.ofRows
private theorem box13231_11_gram28_run0_eq : (box13231_11_gram27_left.bind (run row13231Orientation.signs 25 0x409890a6a096605265a1a0716170612060b9a5b7b0a790a6a1b4a0b46194908484737543b143914371435143704350434031)) = box13231_11_gram28_run0 := by decide +kernel

private theorem box13231_11_gram28_run : box13231_11_gram27_left.bind (run row13231Orientation.signs 25 0x409890a6a096605265a1a0716170612060b9a5b7b0a790a6a1b4a0b46194908484737543b143914371435143704350434031) = box13231_11_gram28_run0 :=
  box13231_11_gram28_run0_eq

def box13231_11_gram28 : Tree 12 := .close 25 0x409890a6a096605265a1a0716170612060b9a5b7b0a790a6a1b4a0b46194908484737543b143914371435143704350434031
private theorem box13231_11_gram28_checked : box13231_11_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram28_run (by decide +kernel)

private def box13231_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram27_right.bind (run row13231Orientation.signs 11 0x409890a6a09660949084a07460748473804370434031))).map Grid.toRows)
private def box13231_11_gram29_run0 : Option (Grid 12) := box13231_11_gram29_run0Rows.map Grid.ofRows
private theorem box13231_11_gram29_run0_eq : (box13231_11_gram27_right.bind (run row13231Orientation.signs 11 0x409890a6a09660949084a07460748473804370434031)) = box13231_11_gram29_run0 := by decide +kernel

private theorem box13231_11_gram29_run : box13231_11_gram27_right.bind (run row13231Orientation.signs 11 0x409890a6a09660949084a07460748473804370434031) = box13231_11_gram29_run0 :=
  box13231_11_gram29_run0_eq

def box13231_11_gram29 : Tree 12 := .close 11 0x409890a6a09660949084a07460748473804370434031
private theorem box13231_11_gram29_checked : box13231_11_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram29_run (by decide +kernel)

def box13231_11_gram27 : Tree 12 := .split 30 0x90a66052a0b465a454b3b0435043a071a5b7b3a7a3b4a1b4a0b4b9a45384a974b17454b3a9b7b3a7b1a7a3b4b6a476a4ba7451748473754370435120 3 4 (36511986991031) box13231_11_gram28 box13231_11_gram29
private theorem box13231_11_gram27_checked : box13231_11_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram27_run box13231_11_gram27_left_eq box13231_11_gram27_right_eq box13231_11_gram28_checked box13231_11_gram29_checked

def box13231_11_gram25 : Tree 12 := .split 15 0x7043504354b370b3b043b3a7a374a354b05454b3a5b77543504390414031 4 7 (-104710311610651) box13231_11_gram26 box13231_11_gram27
private theorem box13231_11_gram25_checked : box13231_11_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram25_run box13231_11_gram25_left_eq box13231_11_gram25_right_eq box13231_11_gram26_checked box13231_11_gram27_checked

private def box13231_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram24_right.bind (run row13231Orientation.signs 13 0x9071b14070435140708380435043a3b454b38473b04390414031))).map Grid.toRows)
private def box13231_11_gram30_run0 : Option (Grid 12) := box13231_11_gram30_run0Rows.map Grid.ofRows
private theorem box13231_11_gram30_run0_eq : (box13231_11_gram24_right.bind (run row13231Orientation.signs 13 0x9071b14070435140708380435043a3b454b38473b04390414031)) = box13231_11_gram30_run0 := by decide +kernel

private theorem box13231_11_gram30_run : box13231_11_gram24_right.bind (run row13231Orientation.signs 13 0x9071b14070435140708380435043a3b454b38473b04390414031) = box13231_11_gram30_run0 :=
  box13231_11_gram30_run0_eq

private def box13231_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram30_run0 0 0 4 7 (-104710311610651) false).map Grid.toRows)
private def box13231_11_gram30_left : Option (Grid 12) := box13231_11_gram30_leftRows.map Grid.ofRows
private theorem box13231_11_gram30_left_eq : splitChild? row13231Orientation.signs box13231_11_gram30_run0 0 0 4 7 (-104710311610651) false = box13231_11_gram30_left := by decide +kernel

private def box13231_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram30_run0 0 0 4 7 (-104710311610651) true).map Grid.toRows)
private def box13231_11_gram30_right : Option (Grid 12) := box13231_11_gram30_rightRows.map Grid.ofRows
private theorem box13231_11_gram30_right_eq : splitChild? row13231Orientation.signs box13231_11_gram30_run0 0 0 4 7 (-104710311610651) true = box13231_11_gram30_right := by decide +kernel

private def box13231_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram30_left.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a46074a5b354b3b143b04350436052b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3a9b7a5b7b3a7b1a76497a3b4ba74b974b374a374a174917490747043))).map Grid.toRows)
private def box13231_11_gram31_run0 : Option (Grid 12) := box13231_11_gram31_run0Rows.map Grid.ofRows
private theorem box13231_11_gram31_run0_eq : (box13231_11_gram30_left.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a46074a5b354b3b143b04350436052b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3a9b7a5b7b3a7b1a76497a3b4ba74b974b374a374a174917490747043)) = box13231_11_gram31_run0 := by decide +kernel

private def box13231_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram31_run0.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a4))).map Grid.toRows)
private def box13231_11_gram31_run32 : Option (Grid 12) := box13231_11_gram31_run32Rows.map Grid.ofRows
private theorem box13231_11_gram31_run32_eq : (box13231_11_gram31_run0.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a4)) = box13231_11_gram31_run32 := by decide +kernel

private def box13231_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram31_run32.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b3))).map Grid.toRows)
private def box13231_11_gram31_run64 : Option (Grid 12) := box13231_11_gram31_run64Rows.map Grid.ofRows
private theorem box13231_11_gram31_run64_eq : (box13231_11_gram31_run32.bind (run row13231Orientation.signs 32 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b3)) = box13231_11_gram31_run64 := by decide +kernel

private def box13231_11_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram31_run64.bind (run row13231Orientation.signs 5 0x605265a16071a5616170))).map Grid.toRows)
private def box13231_11_gram31_run96 : Option (Grid 12) := box13231_11_gram31_run96Rows.map Grid.ofRows
private theorem box13231_11_gram31_run96_eq : (box13231_11_gram31_run64.bind (run row13231Orientation.signs 5 0x605265a16071a5616170)) = box13231_11_gram31_run96 := by decide +kernel

private theorem box13231_11_gram31_run : box13231_11_gram30_left.bind (run row13231Orientation.signs 101 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a46074a5b354b3b143b04350436052b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3a9b7a5b7b3a7b1a76497a3b4ba74b974b374a374a174917490747043) = box13231_11_gram31_run96 :=
  run_from_eq row13231Orientation.signs 32 69 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a46074a5b354b3b143b04350436052b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3a9b7a5b7b3a7b1a76497a3b4ba74b974b374a374a174917490747043 box13231_11_gram31_run0_eq (run_from_eq row13231Orientation.signs 32 37 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a4 box13231_11_gram31_run32_eq (run_from_eq row13231Orientation.signs 32 5 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b3 box13231_11_gram31_run64_eq (box13231_11_gram31_run96_eq)))

def box13231_11_gram31 : Tree 12 := .close 101 0x605265a16071a5616170652051a8a8b7a5b7619791a6758470845084b874607454b37183b84375438143514380435043605276a184906170b3a790a6a3b4a0b4619475845384508465b354b371838143b0438043605276a163a084906470612060b9b3a790a6a3b465b37183814380435043605276a163a0849060b9b3a763a790a6a3b4a1b4a0b465a46074a5b354b3b143b04350436052b3a7a3b4b9a4b6a476a465a46194a974b174a5b354b3a9b7a5b7b3a7b1a76497a3b4ba74b974b374a374a174917490747043
private theorem box13231_11_gram31_checked : box13231_11_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram31_run (by decide +kernel)

private def box13231_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b6a4ba74a374b1747143))).map Grid.toRows)
private def box13231_11_gram32_run0 : Option (Grid 12) := box13231_11_gram32_run0Rows.map Grid.ofRows
private theorem box13231_11_gram32_run0_eq : (box13231_11_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b6a4ba74a374b1747143)) = box13231_11_gram32_run0 := by decide +kernel

private theorem box13231_11_gram32_run : box13231_11_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b6a4ba74a374b1747143) = box13231_11_gram32_run0 :=
  box13231_11_gram32_run0_eq

private def box13231_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram32_run0 0 0 3 4 (58544020162897) false).map Grid.toRows)
private def box13231_11_gram32_left : Option (Grid 12) := box13231_11_gram32_leftRows.map Grid.ofRows
private theorem box13231_11_gram32_left_eq : splitChild? row13231Orientation.signs box13231_11_gram32_run0 0 0 3 4 (58544020162897) false = box13231_11_gram32_left := by decide +kernel

private def box13231_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram32_run0 0 0 3 4 (58544020162897) true).map Grid.toRows)
private def box13231_11_gram32_right : Option (Grid 12) := box13231_11_gram32_rightRows.map Grid.ofRows
private theorem box13231_11_gram32_right_eq : splitChild? row13231Orientation.signs box13231_11_gram32_run0 0 0 3 4 (58544020162897) true = box13231_11_gram32_right := by decide +kernel

private def box13231_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram32_left.bind (run row13231Orientation.signs 31 0x9240423032b992a642a690a6a2966052a25192b042b032b0b250215060b9a5b7b3a7a3b4a1b4a0b49384908484737543b1435143b0439043804350434031))).map Grid.toRows)
private def box13231_11_gram33_run0 : Option (Grid 12) := box13231_11_gram33_run0Rows.map Grid.ofRows
private theorem box13231_11_gram33_run0_eq : (box13231_11_gram32_left.bind (run row13231Orientation.signs 31 0x9240423032b992a642a690a6a2966052a25192b042b032b0b250215060b9a5b7b3a7a3b4a1b4a0b49384908484737543b1435143b0439043804350434031)) = box13231_11_gram33_run0 := by decide +kernel

private theorem box13231_11_gram33_run : box13231_11_gram32_left.bind (run row13231Orientation.signs 31 0x9240423032b992a642a690a6a2966052a25192b042b032b0b250215060b9a5b7b3a7a3b4a1b4a0b49384908484737543b1435143b0439043804350434031) = box13231_11_gram33_run0 :=
  box13231_11_gram33_run0_eq

def box13231_11_gram33 : Tree 12 := .close 31 0x9240423032b992a642a690a6a2966052a25192b042b032b0b250215060b9a5b7b3a7a3b4a1b4a0b49384908484737543b1435143b0439043804350434031
private theorem box13231_11_gram33_checked : box13231_11_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram32_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram33_run (by decide +kernel)

private def box13231_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram32_right.bind (run row13231Orientation.signs 17 0x32bab2a992a6a296a3b4a2b392b3b25332b0b250b3a79384a3748473b04350434031))).map Grid.toRows)
private def box13231_11_gram34_run0 : Option (Grid 12) := box13231_11_gram34_run0Rows.map Grid.ofRows
private theorem box13231_11_gram34_run0_eq : (box13231_11_gram32_right.bind (run row13231Orientation.signs 17 0x32bab2a992a6a296a3b4a2b392b3b25332b0b250b3a79384a3748473b04350434031)) = box13231_11_gram34_run0 := by decide +kernel

private theorem box13231_11_gram34_run : box13231_11_gram32_right.bind (run row13231Orientation.signs 17 0x32bab2a992a6a296a3b4a2b392b3b25332b0b250b3a79384a3748473b04350434031) = box13231_11_gram34_run0 :=
  box13231_11_gram34_run0_eq

def box13231_11_gram34 : Tree 12 := .close 17 0x32bab2a992a6a296a3b4a2b392b3b25332b0b250b3a79384a3748473b04350434031
private theorem box13231_11_gram34_checked : box13231_11_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram34_run (by decide +kernel)

def box13231_11_gram32 : Tree 12 := .split 10 0xb9a4a97454b3a9b7b3a7b6a4ba74a374b1747143 3 4 (58544020162897) box13231_11_gram33 box13231_11_gram34
private theorem box13231_11_gram32_checked : box13231_11_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram32_run box13231_11_gram32_left_eq box13231_11_gram32_right_eq box13231_11_gram33_checked box13231_11_gram34_checked

def box13231_11_gram30 : Tree 12 := .split 13 0x9071b14070435140708380435043a3b454b38473b04390414031 4 7 (-104710311610651) box13231_11_gram31 box13231_11_gram32
private theorem box13231_11_gram30_checked : box13231_11_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram30_run box13231_11_gram30_left_eq box13231_11_gram30_right_eq box13231_11_gram31_checked box13231_11_gram32_checked

def box13231_11_gram24 : Tree 12 := .split 3 0x6497ba749174 3 4 (47528003576964) box13231_11_gram25 box13231_11_gram30
private theorem box13231_11_gram24_checked : box13231_11_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram24_run box13231_11_gram24_left_eq box13231_11_gram24_right_eq box13231_11_gram25_checked box13231_11_gram30_checked

private def box13231_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram23_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174))).map Grid.toRows)
private def box13231_11_gram35_run0 : Option (Grid 12) := box13231_11_gram35_run0Rows.map Grid.ofRows
private theorem box13231_11_gram35_run0_eq : (box13231_11_gram23_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174)) = box13231_11_gram35_run0 := by decide +kernel

private theorem box13231_11_gram35_run : box13231_11_gram23_right.bind (run row13231Orientation.signs 4 0xa9b7a3b4ba749174) = box13231_11_gram35_run0 :=
  box13231_11_gram35_run0_eq

private def box13231_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram35_run0 0 0 3 4 (47528003576964) false).map Grid.toRows)
private def box13231_11_gram35_left : Option (Grid 12) := box13231_11_gram35_leftRows.map Grid.ofRows
private theorem box13231_11_gram35_left_eq : splitChild? row13231Orientation.signs box13231_11_gram35_run0 0 0 3 4 (47528003576964) false = box13231_11_gram35_left := by decide +kernel

private def box13231_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram35_run0 0 0 3 4 (47528003576964) true).map Grid.toRows)
private def box13231_11_gram35_right : Option (Grid 12) := box13231_11_gram35_rightRows.map Grid.ofRows
private theorem box13231_11_gram35_right_eq : splitChild? row13231Orientation.signs box13231_11_gram35_run0 0 0 3 4 (47528003576964) true = box13231_11_gram35_right := by decide +kernel

private def box13231_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram35_left.bind (run row13231Orientation.signs 24 0xb3a75384a35454b384537043a5b7b3a7b1a770547183a073754381435043512093845384a37454b38473504390414031))).map Grid.toRows)
private def box13231_11_gram36_run0 : Option (Grid 12) := box13231_11_gram36_run0Rows.map Grid.ofRows
private theorem box13231_11_gram36_run0_eq : (box13231_11_gram35_left.bind (run row13231Orientation.signs 24 0xb3a75384a35454b384537043a5b7b3a7b1a770547183a073754381435043512093845384a37454b38473504390414031)) = box13231_11_gram36_run0 := by decide +kernel

private theorem box13231_11_gram36_run : box13231_11_gram35_left.bind (run row13231Orientation.signs 24 0xb3a75384a35454b384537043a5b7b3a7b1a770547183a073754381435043512093845384a37454b38473504390414031) = box13231_11_gram36_run0 :=
  box13231_11_gram36_run0_eq

private def box13231_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram36_run0 0 0 4 7 (-82077642694779) false).map Grid.toRows)
private def box13231_11_gram36_left : Option (Grid 12) := box13231_11_gram36_leftRows.map Grid.ofRows
private theorem box13231_11_gram36_left_eq : splitChild? row13231Orientation.signs box13231_11_gram36_run0 0 0 4 7 (-82077642694779) false = box13231_11_gram36_left := by decide +kernel

private def box13231_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram36_run0 0 0 4 7 (-82077642694779) true).map Grid.toRows)
private def box13231_11_gram36_right : Option (Grid 12) := box13231_11_gram36_rightRows.map Grid.ofRows
private theorem box13231_11_gram36_right_eq : splitChild? row13231Orientation.signs box13231_11_gram36_run0 0 0 4 7 (-82077642694779) true = box13231_11_gram36_right := by decide +kernel

private def box13231_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram36_left.bind (run row13231Orientation.signs 10 0x538454b3b3a792a6ba74a974a374517454b37543))).map Grid.toRows)
private def box13231_11_gram37_run0 : Option (Grid 12) := box13231_11_gram37_run0Rows.map Grid.ofRows
private theorem box13231_11_gram37_run0_eq : (box13231_11_gram36_left.bind (run row13231Orientation.signs 10 0x538454b3b3a792a6ba74a974a374517454b37543)) = box13231_11_gram37_run0 := by decide +kernel

private theorem box13231_11_gram37_run : box13231_11_gram36_left.bind (run row13231Orientation.signs 10 0x538454b3b3a792a6ba74a974a374517454b37543) = box13231_11_gram37_run0 :=
  box13231_11_gram37_run0_eq

private def box13231_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram37_run0 0 0 3 4 (36511986991031) false).map Grid.toRows)
private def box13231_11_gram37_left : Option (Grid 12) := box13231_11_gram37_leftRows.map Grid.ofRows
private theorem box13231_11_gram37_left_eq : splitChild? row13231Orientation.signs box13231_11_gram37_run0 0 0 3 4 (36511986991031) false = box13231_11_gram37_left := by decide +kernel

private def box13231_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram37_run0 0 0 3 4 (36511986991031) true).map Grid.toRows)
private def box13231_11_gram37_right : Option (Grid 12) := box13231_11_gram37_rightRows.map Grid.ofRows
private theorem box13231_11_gram37_right_eq : splitChild? row13231Orientation.signs box13231_11_gram37_run0 0 0 3 4 (36511986991031) true = box13231_11_gram37_right := by decide +kernel

private def box13231_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram37_left.bind (run row13231Orientation.signs 32 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183b8538453b943b8439543754391438143b0439043504372a140714251215064a8a5b7b3a7508793845384a37454b3518384738453754381438043704350434031))).map Grid.toRows)
private def box13231_11_gram38_run0 : Option (Grid 12) := box13231_11_gram38_run0Rows.map Grid.ofRows
private theorem box13231_11_gram38_run0_eq : (box13231_11_gram37_left.bind (run row13231Orientation.signs 32 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183b8538453b943b8439543754391438143b0439043504372a140714251215064a8a5b7b3a7508793845384a37454b3518384738453754381438043704350434031)) = box13231_11_gram38_run0 := by decide +kernel

private def box13231_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram38_run0.bind (run row13231Orientation.signs 29 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183))).map Grid.toRows)
private def box13231_11_gram38_run32 : Option (Grid 12) := box13231_11_gram38_run32Rows.map Grid.ofRows
private theorem box13231_11_gram38_run32_eq : (box13231_11_gram38_run0.bind (run row13231Orientation.signs 29 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183)) = box13231_11_gram38_run32 := by decide +kernel

private theorem box13231_11_gram38_run : box13231_11_gram37_left.bind (run row13231Orientation.signs 61 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183b8538453b943b8439543754391438143b0439043504372a140714251215064a8a5b7b3a7508793845384a37454b3518384738453754381438043704350434031) = box13231_11_gram38_run32 :=
  run_from_eq row13231Orientation.signs 32 29 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183b8538453b943b8439543754391438143b0439043504372a140714251215064a8a5b7b3a7508793845384a37454b3518384738453754381438043704350434031 box13231_11_gram38_run0_eq (box13231_11_gram38_run32_eq)

def box13231_11_gram38 : Tree 12 := .close 61 0x20a6a296a096928560948254954390439052605265a19271a071407172514250215060b961a85198a8b7a5b7b6a461949384a15454b371835183b8538453b943b8439543754391438143b0439043504372a140714251215064a8a5b7b3a7508793845384a37454b3518384738453754381438043704350434031
private theorem box13231_11_gram38_checked : box13231_11_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram38_run (by decide +kernel)

private def box13231_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram37_right.bind (run row13231Orientation.signs 29 0x432032b992a642a6a296b943a25192b042b0b250215064a8a5b7b3a7a1b493849084a374b17484737543b14371435143b0439043804350434031))).map Grid.toRows)
private def box13231_11_gram39_run0 : Option (Grid 12) := box13231_11_gram39_run0Rows.map Grid.ofRows
private theorem box13231_11_gram39_run0_eq : (box13231_11_gram37_right.bind (run row13231Orientation.signs 29 0x432032b992a642a6a296b943a25192b042b0b250215064a8a5b7b3a7a1b493849084a374b17484737543b14371435143b0439043804350434031)) = box13231_11_gram39_run0 := by decide +kernel

private theorem box13231_11_gram39_run : box13231_11_gram37_right.bind (run row13231Orientation.signs 29 0x432032b992a642a6a296b943a25192b042b0b250215064a8a5b7b3a7a1b493849084a374b17484737543b14371435143b0439043804350434031) = box13231_11_gram39_run0 :=
  box13231_11_gram39_run0_eq

def box13231_11_gram39 : Tree 12 := .close 29 0x432032b992a642a6a296b943a25192b042b0b250215064a8a5b7b3a7a1b493849084a374b17484737543b14371435143b0439043804350434031
private theorem box13231_11_gram39_checked : box13231_11_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram39_run (by decide +kernel)

def box13231_11_gram37 : Tree 12 := .split 10 0x538454b3b3a792a6ba74a974a374517454b37543 3 4 (36511986991031) box13231_11_gram38 box13231_11_gram39
private theorem box13231_11_gram37_checked : box13231_11_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram37_run box13231_11_gram37_left_eq box13231_11_gram37_right_eq box13231_11_gram38_checked box13231_11_gram39_checked

private def box13231_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram36_right.bind (run row13231Orientation.signs 32 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251425121505198a5b78295a1b45384b174917451745483718384538153974395437543914381435043407192a65384a97493745374517454838473845370434071))).map Grid.toRows)
private def box13231_11_gram40_run0 : Option (Grid 12) := box13231_11_gram40_run0Rows.map Grid.ofRows
private theorem box13231_11_gram40_run0_eq : (box13231_11_gram36_right.bind (run row13231Orientation.signs 32 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251425121505198a5b78295a1b45384b174917451745483718384538153974395437543914381435043407192a65384a97493745374517454838473845370434071)) = box13231_11_gram40_run0 := by decide +kernel

private def box13231_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram40_run0.bind (run row13231Orientation.signs 32 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251))).map Grid.toRows)
private def box13231_11_gram40_run32 : Option (Grid 12) := box13231_11_gram40_run32Rows.map Grid.ofRows
private theorem box13231_11_gram40_run32_eq : (box13231_11_gram40_run0.bind (run row13231Orientation.signs 32 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251)) = box13231_11_gram40_run32 := by decide +kernel

private def box13231_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram40_run32.bind (run row13231Orientation.signs 9 0x542042104098219792a69285728580949174))).map Grid.toRows)
private def box13231_11_gram40_run64 : Option (Grid 12) := box13231_11_gram40_run64Rows.map Grid.ofRows
private theorem box13231_11_gram40_run64_eq : (box13231_11_gram40_run32.bind (run row13231Orientation.signs 9 0x542042104098219792a69285728580949174)) = box13231_11_gram40_run64 := by decide +kernel

private theorem box13231_11_gram40_run : box13231_11_gram36_right.bind (run row13231Orientation.signs 73 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251425121505198a5b78295a1b45384b174917451745483718384538153974395437543914381435043407192a65384a97493745374517454838473845370434071) = box13231_11_gram40_run64 :=
  run_from_eq row13231Orientation.signs 32 41 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251425121505198a5b78295a1b45384b174917451745483718384538153974395437543914381435043407192a65384a97493745374517454838473845370434071 box13231_11_gram40_run0_eq (run_from_eq row13231Orientation.signs 32 9 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251 box13231_11_gram40_run32_eq (box13231_11_gram40_run64_eq))

def box13231_11_gram40 : Tree 12 := .close 73 0x542042104098219792a692857285809491748254729340935483718381535043905292714071a2514250215032105198a5b792a682957285a1b4b1749174517482547183845381539543754350434071a251425121505198a5b78295a1b45384b174917451745483718384538153974395437543914381435043407192a65384a97493745374517454838473845370434071
private theorem box13231_11_gram40_checked : box13231_11_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram40_run (by decide +kernel)

def box13231_11_gram36 : Tree 12 := .split 24 0xb3a75384a35454b384537043a5b7b3a7b1a770547183a073754381435043512093845384a37454b38473504390414031 4 7 (-82077642694779) box13231_11_gram37 box13231_11_gram40
private theorem box13231_11_gram36_checked : box13231_11_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram36_run box13231_11_gram36_left_eq box13231_11_gram36_right_eq box13231_11_gram37_checked box13231_11_gram40_checked

private def box13231_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram35_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031))).map Grid.toRows)
private def box13231_11_gram41_run0 : Option (Grid 12) := box13231_11_gram41_run0Rows.map Grid.ofRows
private theorem box13231_11_gram41_run0_eq : (box13231_11_gram35_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031)) = box13231_11_gram41_run0 := by decide +kernel

private theorem box13231_11_gram41_run : box13231_11_gram35_right.bind (run row13231Orientation.signs 6 0x5140b1a75043a04190414031) = box13231_11_gram41_run0 :=
  box13231_11_gram41_run0_eq

private def box13231_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram41_run0 0 0 4 7 (-82077642694779) false).map Grid.toRows)
private def box13231_11_gram41_left : Option (Grid 12) := box13231_11_gram41_leftRows.map Grid.ofRows
private theorem box13231_11_gram41_left_eq : splitChild? row13231Orientation.signs box13231_11_gram41_run0 0 0 4 7 (-82077642694779) false = box13231_11_gram41_left := by decide +kernel

private def box13231_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram41_run0 0 0 4 7 (-82077642694779) true).map Grid.toRows)
private def box13231_11_gram41_right : Option (Grid 12) := box13231_11_gram41_rightRows.map Grid.ofRows
private theorem box13231_11_gram41_right_eq : splitChild? row13231Orientation.signs box13231_11_gram41_run0 0 0 4 7 (-82077642694779) true = box13231_11_gram41_right := by decide +kernel

private def box13231_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram41_left.bind (run row13231Orientation.signs 9 0x6052504354b3b3a7b9a4ba74a974a3748473))).map Grid.toRows)
private def box13231_11_gram42_run0 : Option (Grid 12) := box13231_11_gram42_run0Rows.map Grid.ofRows
private theorem box13231_11_gram42_run0_eq : (box13231_11_gram41_left.bind (run row13231Orientation.signs 9 0x6052504354b3b3a7b9a4ba74a974a3748473)) = box13231_11_gram42_run0 := by decide +kernel

private theorem box13231_11_gram42_run : box13231_11_gram41_left.bind (run row13231Orientation.signs 9 0x6052504354b3b3a7b9a4ba74a974a3748473) = box13231_11_gram42_run0 :=
  box13231_11_gram42_run0_eq

private def box13231_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram42_run0 0 0 3 4 (58544020162897) false).map Grid.toRows)
private def box13231_11_gram42_left : Option (Grid 12) := box13231_11_gram42_leftRows.map Grid.ofRows
private theorem box13231_11_gram42_left_eq : splitChild? row13231Orientation.signs box13231_11_gram42_run0 0 0 3 4 (58544020162897) false = box13231_11_gram42_left := by decide +kernel

private def box13231_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram42_run0 0 0 3 4 (58544020162897) true).map Grid.toRows)
private def box13231_11_gram42_right : Option (Grid 12) := box13231_11_gram42_rightRows.map Grid.ofRows
private theorem box13231_11_gram42_right_eq : splitChild? row13231Orientation.signs box13231_11_gram42_run0 0 0 3 4 (58544020162897) true = box13231_11_gram42_right := by decide +kernel

private def box13231_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram42_left.bind (run row13231Orientation.signs 32 0x504354a253a250a2a071a251a5214250215032405198a5b742a6a296718395437543914381435143504392b042b0b25090a6a1b4938453849084a374b174b074a07454b38473b1437143b0438043704350434031))).map Grid.toRows)
private def box13231_11_gram43_run0 : Option (Grid 12) := box13231_11_gram43_run0Rows.map Grid.ofRows
private theorem box13231_11_gram43_run0_eq : (box13231_11_gram42_left.bind (run row13231Orientation.signs 32 0x504354a253a250a2a071a251a5214250215032405198a5b742a6a296718395437543914381435143504392b042b0b25090a6a1b4938453849084a374b174b074a07454b38473b1437143b0438043704350434031)) = box13231_11_gram43_run0 := by decide +kernel

private def box13231_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram43_run0.bind (run row13231Orientation.signs 10 0x504354a253a250a2a071a251a521425021503240))).map Grid.toRows)
private def box13231_11_gram43_run32 : Option (Grid 12) := box13231_11_gram43_run32Rows.map Grid.ofRows
private theorem box13231_11_gram43_run32_eq : (box13231_11_gram43_run0.bind (run row13231Orientation.signs 10 0x504354a253a250a2a071a251a521425021503240)) = box13231_11_gram43_run32 := by decide +kernel

private theorem box13231_11_gram43_run : box13231_11_gram42_left.bind (run row13231Orientation.signs 42 0x504354a253a250a2a071a251a5214250215032405198a5b742a6a296718395437543914381435143504392b042b0b25090a6a1b4938453849084a374b174b074a07454b38473b1437143b0438043704350434031) = box13231_11_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0x504354a253a250a2a071a251a5214250215032405198a5b742a6a296718395437543914381435143504392b042b0b25090a6a1b4938453849084a374b174b074a07454b38473b1437143b0438043704350434031 box13231_11_gram43_run0_eq (box13231_11_gram43_run32_eq)

def box13231_11_gram43 : Tree 12 := .close 42 0x504354a253a250a2a071a251a5214250215032405198a5b742a6a296718395437543914381435143504392b042b0b25090a6a1b4938453849084a374b174b074a07454b38473b1437143b0438043704350434031
private theorem box13231_11_gram43_checked : box13231_11_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram43_run (by decide +kernel)

private def box13231_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram42_right.bind (run row13231Orientation.signs 31 0x51a2a152a5323240213051a842a6a29692b3a873b25342b032b08170b250a5b7b3a7a1b49384a374b174b0748473754371435143b0438043704350434031))).map Grid.toRows)
private def box13231_11_gram44_run0 : Option (Grid 12) := box13231_11_gram44_run0Rows.map Grid.ofRows
private theorem box13231_11_gram44_run0_eq : (box13231_11_gram42_right.bind (run row13231Orientation.signs 31 0x51a2a152a5323240213051a842a6a29692b3a873b25342b032b08170b250a5b7b3a7a1b49384a374b174b0748473754371435143b0438043704350434031)) = box13231_11_gram44_run0 := by decide +kernel

private theorem box13231_11_gram44_run : box13231_11_gram42_right.bind (run row13231Orientation.signs 31 0x51a2a152a5323240213051a842a6a29692b3a873b25342b032b08170b250a5b7b3a7a1b49384a374b174b0748473754371435143b0438043704350434031) = box13231_11_gram44_run0 :=
  box13231_11_gram44_run0_eq

def box13231_11_gram44 : Tree 12 := .close 31 0x51a2a152a5323240213051a842a6a29692b3a873b25342b032b08170b250a5b7b3a7a1b49384a374b174b0748473754371435143b0438043704350434031
private theorem box13231_11_gram44_checked : box13231_11_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram44_run (by decide +kernel)

def box13231_11_gram42 : Tree 12 := .split 9 0x6052504354b3b3a7b9a4ba74a974a3748473 3 4 (58544020162897) box13231_11_gram43 box13231_11_gram44
private theorem box13231_11_gram42_checked : box13231_11_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram42_run box13231_11_gram42_left_eq box13231_11_gram42_right_eq box13231_11_gram43_checked box13231_11_gram44_checked

private def box13231_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram41_right.bind (run row13231Orientation.signs 16 0x60525043b6a476a454b364a964a8a5b7b3a792a6ba74b974a974a37484737543))).map Grid.toRows)
private def box13231_11_gram45_run0 : Option (Grid 12) := box13231_11_gram45_run0Rows.map Grid.ofRows
private theorem box13231_11_gram45_run0_eq : (box13231_11_gram41_right.bind (run row13231Orientation.signs 16 0x60525043b6a476a454b364a964a8a5b7b3a792a6ba74b974a974a37484737543)) = box13231_11_gram45_run0 := by decide +kernel

private theorem box13231_11_gram45_run : box13231_11_gram41_right.bind (run row13231Orientation.signs 16 0x60525043b6a476a454b364a964a8a5b7b3a792a6ba74b974a974a37484737543) = box13231_11_gram45_run0 :=
  box13231_11_gram45_run0_eq

private def box13231_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram45_run0 0 0 3 4 (58544020162897) false).map Grid.toRows)
private def box13231_11_gram45_left : Option (Grid 12) := box13231_11_gram45_leftRows.map Grid.ofRows
private theorem box13231_11_gram45_left_eq : splitChild? row13231Orientation.signs box13231_11_gram45_run0 0 0 3 4 (58544020162897) false = box13231_11_gram45_left := by decide +kernel

private def box13231_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_11_gram45_run0 0 0 3 4 (58544020162897) true).map Grid.toRows)
private def box13231_11_gram45_right : Option (Grid 12) := box13231_11_gram45_rightRows.map Grid.ofRows
private theorem box13231_11_gram45_right_eq : splitChild? row13231Orientation.signs box13231_11_gram45_run0 0 0 3 4 (58544020162897) true = box13231_11_gram45_right := by decide +kernel

private def box13231_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram45_left.bind (run row13231Orientation.signs 21 0x409890a6609480439052605292b0b25060b964a890a695a4a0749074607454b38473b043704350434031))).map Grid.toRows)
private def box13231_11_gram46_run0 : Option (Grid 12) := box13231_11_gram46_run0Rows.map Grid.ofRows
private theorem box13231_11_gram46_run0_eq : (box13231_11_gram45_left.bind (run row13231Orientation.signs 21 0x409890a6609480439052605292b0b25060b964a890a695a4a0749074607454b38473b043704350434031)) = box13231_11_gram46_run0 := by decide +kernel

private theorem box13231_11_gram46_run : box13231_11_gram45_left.bind (run row13231Orientation.signs 21 0x409890a6609480439052605292b0b25060b964a890a695a4a0749074607454b38473b043704350434031) = box13231_11_gram46_run0 :=
  box13231_11_gram46_run0_eq

def box13231_11_gram46 : Tree 12 := .close 21 0x409890a6609480439052605292b0b25060b964a890a695a4a0749074607454b38473b043704350434031
private theorem box13231_11_gram46_checked : box13231_11_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box13231_11_gram46_run (by decide +kernel)

private def box13231_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_11_gram45_right.bind (run row13231Orientation.signs 17 0x409890a6609490438043605260b964a890a693849084b074a0748473704350434031))).map Grid.toRows)
private def box13231_11_gram47_run0 : Option (Grid 12) := box13231_11_gram47_run0Rows.map Grid.ofRows
private theorem box13231_11_gram47_run0_eq : (box13231_11_gram45_right.bind (run row13231Orientation.signs 17 0x409890a6609490438043605260b964a890a693849084b074a0748473704350434031)) = box13231_11_gram47_run0 := by decide +kernel

private theorem box13231_11_gram47_run : box13231_11_gram45_right.bind (run row13231Orientation.signs 17 0x409890a6609490438043605260b964a890a693849084b074a0748473704350434031) = box13231_11_gram47_run0 :=
  box13231_11_gram47_run0_eq

def box13231_11_gram47 : Tree 12 := .close 17 0x409890a6609490438043605260b964a890a693849084b074a0748473704350434031
private theorem box13231_11_gram47_checked : box13231_11_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_11_gram47_run (by decide +kernel)

def box13231_11_gram45 : Tree 12 := .split 16 0x60525043b6a476a454b364a964a8a5b7b3a792a6ba74b974a974a37484737543 3 4 (58544020162897) box13231_11_gram46 box13231_11_gram47
private theorem box13231_11_gram45_checked : box13231_11_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram45_run box13231_11_gram45_left_eq box13231_11_gram45_right_eq box13231_11_gram46_checked box13231_11_gram47_checked

def box13231_11_gram41 : Tree 12 := .split 6 0x5140b1a75043a04190414031 4 7 (-82077642694779) box13231_11_gram42 box13231_11_gram45
private theorem box13231_11_gram41_checked : box13231_11_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram41_run box13231_11_gram41_left_eq box13231_11_gram41_right_eq box13231_11_gram42_checked box13231_11_gram45_checked

def box13231_11_gram35 : Tree 12 := .split 4 0xa9b7a3b4ba749174 3 4 (47528003576964) box13231_11_gram36 box13231_11_gram41
private theorem box13231_11_gram35_checked : box13231_11_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_11_gram35_run box13231_11_gram35_left_eq box13231_11_gram35_right_eq box13231_11_gram36_checked box13231_11_gram41_checked

def box13231_11_gram23 : Tree 12 := .split 4 0xb054504354b34031 4 7 (-93393977152715) box13231_11_gram24 box13231_11_gram35
theorem box13231_11_gram23_checked : box13231_11_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_11_gram23_run box13231_11_gram23_left_eq box13231_11_gram23_right_eq box13231_11_gram24_checked box13231_11_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
