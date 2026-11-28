module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13231Box12.Bounds

/-! # Gram checks for row 13231 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13231_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483))).map Grid.toRows)
private def box13231_12_gram23_run0 : Option (Grid 12) := box13231_12_gram23_run0Rows.map Grid.ofRows
private theorem box13231_12_gram23_run0_eq : (box13231_12_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483)) = box13231_12_gram23_run0 := by decide +kernel

private theorem box13231_12_gram23_run : box13231_12_gram22_left.bind (run row13231Orientation.signs 2 0x54b35483) = box13231_12_gram23_run0 :=
  box13231_12_gram23_run0_eq

private def box13231_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram23_run0 0 0 4 7 (-93368128789781) false).map Grid.toRows)
private def box13231_12_gram23_left : Option (Grid 12) := box13231_12_gram23_leftRows.map Grid.ofRows
private theorem box13231_12_gram23_left_eq : splitChild? row13231Orientation.signs box13231_12_gram23_run0 0 0 4 7 (-93368128789781) false = box13231_12_gram23_left := by decide +kernel

private def box13231_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram23_run0 0 0 4 7 (-93368128789781) true).map Grid.toRows)
private def box13231_12_gram23_right : Option (Grid 12) := box13231_12_gram23_rightRows.map Grid.ofRows
private theorem box13231_12_gram23_right_eq : splitChild? row13231Orientation.signs box13231_12_gram23_run0 0 0 4 7 (-93368128789781) true = box13231_12_gram23_right := by decide +kernel

private def box13231_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174))).map Grid.toRows)
private def box13231_12_gram24_run0 : Option (Grid 12) := box13231_12_gram24_run0Rows.map Grid.ofRows
private theorem box13231_12_gram24_run0_eq : (box13231_12_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174)) = box13231_12_gram24_run0 := by decide +kernel

private theorem box13231_12_gram24_run : box13231_12_gram23_left.bind (run row13231Orientation.signs 3 0x6497ba749174) = box13231_12_gram24_run0 :=
  box13231_12_gram24_run0_eq

private def box13231_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram24_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box13231_12_gram24_left : Option (Grid 12) := box13231_12_gram24_leftRows.map Grid.ofRows
private theorem box13231_12_gram24_left_eq : splitChild? row13231Orientation.signs box13231_12_gram24_run0 0 0 3 4 (48370867256456) false = box13231_12_gram24_left := by decide +kernel

private def box13231_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram24_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box13231_12_gram24_right : Option (Grid 12) := box13231_12_gram24_rightRows.map Grid.ofRows
private theorem box13231_12_gram24_right_eq : splitChild? row13231Orientation.signs box13231_12_gram24_run0 0 0 3 4 (48370867256456) true = box13231_12_gram24_right := by decide +kernel

private def box13231_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram24_left.bind (run row13231Orientation.signs 15 0x7043512070b3b0435043b3a7a3b4b05454b3a0735043b3a7a3b490414031))).map Grid.toRows)
private def box13231_12_gram25_run0 : Option (Grid 12) := box13231_12_gram25_run0Rows.map Grid.ofRows
private theorem box13231_12_gram25_run0_eq : (box13231_12_gram24_left.bind (run row13231Orientation.signs 15 0x7043512070b3b0435043b3a7a3b4b05454b3a0735043b3a7a3b490414031)) = box13231_12_gram25_run0 := by decide +kernel

private theorem box13231_12_gram25_run : box13231_12_gram24_left.bind (run row13231Orientation.signs 15 0x7043512070b3b0435043b3a7a3b4b05454b3a0735043b3a7a3b490414031) = box13231_12_gram25_run0 :=
  box13231_12_gram25_run0_eq

private def box13231_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram25_run0 0 0 4 7 (-104498123340668) false).map Grid.toRows)
private def box13231_12_gram25_left : Option (Grid 12) := box13231_12_gram25_leftRows.map Grid.ofRows
private theorem box13231_12_gram25_left_eq : splitChild? row13231Orientation.signs box13231_12_gram25_run0 0 0 4 7 (-104498123340668) false = box13231_12_gram25_left := by decide +kernel

private def box13231_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram25_run0 0 0 4 7 (-104498123340668) true).map Grid.toRows)
private def box13231_12_gram25_right : Option (Grid 12) := box13231_12_gram25_rightRows.map Grid.ofRows
private theorem box13231_12_gram25_right_eq : splitChild? row13231Orientation.signs box13231_12_gram25_run0 0 0 4 7 (-104498123340668) true = box13231_12_gram25_right := by decide +kernel

private def box13231_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram25_left.bind (run row13231Orientation.signs 32 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a19170617090a6a1b4a0b465a4a974b17454b350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74a3749174a07484737543))).map Grid.toRows)
private def box13231_12_gram26_run0 : Option (Grid 12) := box13231_12_gram26_run0Rows.map Grid.ofRows
private theorem box13231_12_gram26_run0_eq : (box13231_12_gram25_left.bind (run row13231Orientation.signs 32 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a19170617090a6a1b4a0b465a4a974b17454b350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74a3749174a07484737543)) = box13231_12_gram26_run0 := by decide +kernel

private def box13231_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram26_run0.bind (run row13231Orientation.signs 32 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a191706170))).map Grid.toRows)
private def box13231_12_gram26_run32 : Option (Grid 12) := box13231_12_gram26_run32Rows.map Grid.ofRows
private theorem box13231_12_gram26_run32_eq : (box13231_12_gram26_run0.bind (run row13231Orientation.signs 32 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a191706170)) = box13231_12_gram26_run32 := by decide +kernel

private theorem box13231_12_gram26_run : box13231_12_gram25_left.bind (run row13231Orientation.signs 64 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a19170617090a6a1b4a0b465a4a974b17454b350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74a3749174a07484737543) = box13231_12_gram26_run32 :=
  run_from_eq row13231Orientation.signs 32 32 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a19170617090a6a1b4a0b465a4a974b17454b350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74a3749174a07484737543 box13231_12_gram26_run0_eq (box13231_12_gram26_run32_eq)

def box13231_12_gram26 : Tree 12 := .close 64 0x90767043605276a190419780617040986197907665a470435043605276a165a1907164709170617051204098a5b761976097907675435143605276a19170617090a6a1b4a0b465a4a974b17454b350436052a9b7b3a7b1a7a3b4a1b4b9a476a465a4619454b39071a9b7a5b7b3a7b1a76497a3b4ba74a3749174a07484737543
private theorem box13231_12_gram26_checked : box13231_12_gram26.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram26_run (by decide +kernel)

private def box13231_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram25_right.bind (run row13231Orientation.signs 22 0xa5b7b3a7a3b475436052b9a465a45384a974b174517454b3a9b7a5b7b3a7b1a7b6a476a4ba74a37484737543))).map Grid.toRows)
private def box13231_12_gram27_run0 : Option (Grid 12) := box13231_12_gram27_run0Rows.map Grid.ofRows
private theorem box13231_12_gram27_run0_eq : (box13231_12_gram25_right.bind (run row13231Orientation.signs 22 0xa5b7b3a7a3b475436052b9a465a45384a974b174517454b3a9b7a5b7b3a7b1a7b6a476a4ba74a37484737543)) = box13231_12_gram27_run0 := by decide +kernel

private theorem box13231_12_gram27_run : box13231_12_gram25_right.bind (run row13231Orientation.signs 22 0xa5b7b3a7a3b475436052b9a465a45384a974b174517454b3a9b7a5b7b3a7b1a7b6a476a4ba74a37484737543) = box13231_12_gram27_run0 :=
  box13231_12_gram27_run0_eq

private def box13231_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram27_run0 0 0 3 4 (37479514370457) false).map Grid.toRows)
private def box13231_12_gram27_left : Option (Grid 12) := box13231_12_gram27_leftRows.map Grid.ofRows
private theorem box13231_12_gram27_left_eq : splitChild? row13231Orientation.signs box13231_12_gram27_run0 0 0 3 4 (37479514370457) false = box13231_12_gram27_left := by decide +kernel

private def box13231_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram27_run0 0 0 3 4 (37479514370457) true).map Grid.toRows)
private def box13231_12_gram27_right : Option (Grid 12) := box13231_12_gram27_rightRows.map Grid.ofRows
private theorem box13231_12_gram27_right_eq : splitChild? row13231Orientation.signs box13231_12_gram27_run0 0 0 3 4 (37479514370457) true = box13231_12_gram27_right := by decide +kernel

private def box13231_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram27_left.bind (run row13231Orientation.signs 32 0x70a6a0967096a974605276a165a19780617060b9a5b7b0a790a6a0b475435143b043904380435043605276a1a07161a8a1b465a461949384538454b38473b143914381437143704350434031))).map Grid.toRows)
private def box13231_12_gram28_run0 : Option (Grid 12) := box13231_12_gram28_run0Rows.map Grid.ofRows
private theorem box13231_12_gram28_run0_eq : (box13231_12_gram27_left.bind (run row13231Orientation.signs 32 0x70a6a0967096a974605276a165a19780617060b9a5b7b0a790a6a0b475435143b043904380435043605276a1a07161a8a1b465a461949384538454b38473b143914381437143704350434031)) = box13231_12_gram28_run0 := by decide +kernel

private def box13231_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram28_run0.bind (run row13231Orientation.signs 6 0x70a6a0967096a974605276a1))).map Grid.toRows)
private def box13231_12_gram28_run32 : Option (Grid 12) := box13231_12_gram28_run32Rows.map Grid.ofRows
private theorem box13231_12_gram28_run32_eq : (box13231_12_gram28_run0.bind (run row13231Orientation.signs 6 0x70a6a0967096a974605276a1)) = box13231_12_gram28_run32 := by decide +kernel

private theorem box13231_12_gram28_run : box13231_12_gram27_left.bind (run row13231Orientation.signs 38 0x70a6a0967096a974605276a165a19780617060b9a5b7b0a790a6a0b475435143b043904380435043605276a1a07161a8a1b465a461949384538454b38473b143914381437143704350434031) = box13231_12_gram28_run32 :=
  run_from_eq row13231Orientation.signs 32 6 0x70a6a0967096a974605276a165a19780617060b9a5b7b0a790a6a0b475435143b043904380435043605276a1a07161a8a1b465a461949384538454b38473b143914381437143704350434031 box13231_12_gram28_run0_eq (box13231_12_gram28_run32_eq)

def box13231_12_gram28 : Tree 12 := .close 38 0x70a6a0967096a974605276a165a19780617060b9a5b7b0a790a6a0b475435143b043904380435043605276a1a07161a8a1b465a461949384538454b38473b143914381437143704350434031
private theorem box13231_12_gram28_checked : box13231_12_gram28.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram28_run (by decide +kernel)

private def box13231_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram27_right.bind (run row13231Orientation.signs 26 0x907690848043605276a165a184909780617060b990a6a1b4a0b461949084917451748473b14371435143b0438043704350434031))).map Grid.toRows)
private def box13231_12_gram29_run0 : Option (Grid 12) := box13231_12_gram29_run0Rows.map Grid.ofRows
private theorem box13231_12_gram29_run0_eq : (box13231_12_gram27_right.bind (run row13231Orientation.signs 26 0x907690848043605276a165a184909780617060b990a6a1b4a0b461949084917451748473b14371435143b0438043704350434031)) = box13231_12_gram29_run0 := by decide +kernel

private theorem box13231_12_gram29_run : box13231_12_gram27_right.bind (run row13231Orientation.signs 26 0x907690848043605276a165a184909780617060b990a6a1b4a0b461949084917451748473b14371435143b0438043704350434031) = box13231_12_gram29_run0 :=
  box13231_12_gram29_run0_eq

def box13231_12_gram29 : Tree 12 := .close 26 0x907690848043605276a165a184909780617060b990a6a1b4a0b461949084917451748473b14371435143b0438043704350434031
private theorem box13231_12_gram29_checked : box13231_12_gram29.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram29_run (by decide +kernel)

def box13231_12_gram27 : Tree 12 := .split 22 0xa5b7b3a7a3b475436052b9a465a45384a974b174517454b3a9b7a5b7b3a7b1a7b6a476a4ba74a37484737543 3 4 (37479514370457) box13231_12_gram28 box13231_12_gram29
private theorem box13231_12_gram27_checked : box13231_12_gram27.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram27_run box13231_12_gram27_left_eq box13231_12_gram27_right_eq box13231_12_gram28_checked box13231_12_gram29_checked

def box13231_12_gram25 : Tree 12 := .split 15 0x7043512070b3b0435043b3a7a3b4b05454b3a0735043b3a7a3b490414031 4 7 (-104498123340668) box13231_12_gram26 box13231_12_gram27
private theorem box13231_12_gram25_checked : box13231_12_gram25.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram25_run box13231_12_gram25_left_eq box13231_12_gram25_right_eq box13231_12_gram26_checked box13231_12_gram27_checked

private def box13231_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram24_right.bind (run row13231Orientation.signs 11 0x90717043514070838043a3b48473b053504390414031))).map Grid.toRows)
private def box13231_12_gram30_run0 : Option (Grid 12) := box13231_12_gram30_run0Rows.map Grid.ofRows
private theorem box13231_12_gram30_run0_eq : (box13231_12_gram24_right.bind (run row13231Orientation.signs 11 0x90717043514070838043a3b48473b053504390414031)) = box13231_12_gram30_run0 := by decide +kernel

private theorem box13231_12_gram30_run : box13231_12_gram24_right.bind (run row13231Orientation.signs 11 0x90717043514070838043a3b48473b053504390414031) = box13231_12_gram30_run0 :=
  box13231_12_gram30_run0_eq

private def box13231_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram30_run0 0 0 4 7 (-104498123340668) false).map Grid.toRows)
private def box13231_12_gram30_left : Option (Grid 12) := box13231_12_gram30_leftRows.map Grid.ofRows
private theorem box13231_12_gram30_left_eq : splitChild? row13231Orientation.signs box13231_12_gram30_run0 0 0 4 7 (-104498123340668) false = box13231_12_gram30_left := by decide +kernel

private def box13231_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram30_run0 0 0 4 7 (-104498123340668) true).map Grid.toRows)
private def box13231_12_gram30_right : Option (Grid 12) := box13231_12_gram30_rightRows.map Grid.ofRows
private theorem box13231_12_gram30_right_eq : splitChild? row13231Orientation.signs box13231_12_gram30_run0 0 0 4 7 (-104498123340668) true = box13231_12_gram30_right := by decide +kernel

private def box13231_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram30_left.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b354b37543b143b04350436052a9b7b3a7a3b4b9a4b6a476a465a46194b174a5b354b38043b140a9b7a5b7b3a76497a3b4ba74b374a3749174b074907484737043))).map Grid.toRows)
private def box13231_12_gram31_run0 : Option (Grid 12) := box13231_12_gram31_run0Rows.map Grid.ofRows
private theorem box13231_12_gram31_run0_eq : (box13231_12_gram30_left.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b354b37543b143b04350436052a9b7b3a7a3b4b9a4b6a476a465a46194b174a5b354b38043b140a9b7a5b7b3a76497a3b4ba74b374a3749174b074907484737043)) = box13231_12_gram31_run0 := by decide +kernel

private def box13231_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram31_run0.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b3))).map Grid.toRows)
private def box13231_12_gram31_run32 : Option (Grid 12) := box13231_12_gram31_run32Rows.map Grid.ofRows
private theorem box13231_12_gram31_run32_eq : (box13231_12_gram31_run0.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b3)) = box13231_12_gram31_run32 := by decide +kernel

private def box13231_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram31_run32.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b043))).map Grid.toRows)
private def box13231_12_gram31_run64 : Option (Grid 12) := box13231_12_gram31_run64Rows.map Grid.ofRows
private theorem box13231_12_gram31_run64_eq : (box13231_12_gram31_run32.bind (run row13231Orientation.signs 32 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b043)) = box13231_12_gram31_run64 := by decide +kernel

private def box13231_12_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram31_run64.bind (run row13231Orientation.signs 2 0x76106197))).map Grid.toRows)
private def box13231_12_gram31_run96 : Option (Grid 12) := box13231_12_gram31_run96Rows.map Grid.ofRows
private theorem box13231_12_gram31_run96_eq : (box13231_12_gram31_run64.bind (run row13231Orientation.signs 2 0x76106197)) = box13231_12_gram31_run96 := by decide +kernel

private theorem box13231_12_gram31_run : box13231_12_gram30_left.bind (run row13231Orientation.signs 98 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b354b37543b143b04350436052a9b7b3a7a3b4b9a4b6a476a465a46194b174a5b354b38043b140a9b7a5b7b3a76497a3b4ba74b374a3749174b074907484737043) = box13231_12_gram31_run96 :=
  run_from_eq row13231Orientation.signs 32 66 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b354b37543b143b04350436052a9b7b3a7a3b4b9a4b6a476a465a46194b174a5b354b38043b140a9b7a5b7b3a76497a3b4ba74b374a3749174b074907484737043 box13231_12_gram31_run0_eq (run_from_eq row13231Orientation.signs 32 34 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b3 box13231_12_gram31_run32_eq (run_from_eq row13231Orientation.signs 32 2 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b043 box13231_12_gram31_run64_eq (box13231_12_gram31_run96_eq)))

def box13231_12_gram31 : Tree 12 := .close 98 0x7610619791a671838143605276a165a184906170a5b7619790767584508460747183814351438043605276a184906170612090a6a1b4a0b465b354b37183b1438143b0438043605276a163a0849090a6a1b465b380435043605263a0849060b9b3a763a790a6a3b465a4a5b354b3605260b9a5b7b3a790a6a3b4a0b4b9a465a4a974a5b354b37543b143b04350436052a9b7b3a7a3b4b9a4b6a476a465a46194b174a5b354b38043b140a9b7a5b7b3a76497a3b4ba74b374a3749174b074907484737043
private theorem box13231_12_gram31_checked : box13231_12_gram31.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram31_run (by decide +kernel)

private def box13231_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374))).map Grid.toRows)
private def box13231_12_gram32_run0 : Option (Grid 12) := box13231_12_gram32_run0Rows.map Grid.ofRows
private theorem box13231_12_gram32_run0_eq : (box13231_12_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374)) = box13231_12_gram32_run0 := by decide +kernel

private theorem box13231_12_gram32_run : box13231_12_gram30_right.bind (run row13231Orientation.signs 10 0xb9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374) = box13231_12_gram32_run0 :=
  box13231_12_gram32_run0_eq

private def box13231_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram32_run0 0 0 3 4 (59262220142455) false).map Grid.toRows)
private def box13231_12_gram32_left : Option (Grid 12) := box13231_12_gram32_leftRows.map Grid.ofRows
private theorem box13231_12_gram32_left_eq : splitChild? row13231Orientation.signs box13231_12_gram32_run0 0 0 3 4 (59262220142455) false = box13231_12_gram32_left := by decide +kernel

private def box13231_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram32_run0 0 0 3 4 (59262220142455) true).map Grid.toRows)
private def box13231_12_gram32_right : Option (Grid 12) := box13231_12_gram32_rightRows.map Grid.ofRows
private theorem box13231_12_gram32_right_eq : splitChild? row13231Orientation.signs box13231_12_gram32_run0 0 0 3 4 (59262220142455) true = box13231_12_gram32_right := by decide +kernel

private def box13231_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram32_left.bind (run row13231Orientation.signs 32 0x9062605265a192b06170b25060b961a892a690a6a0b46194a873914381435143b04390436052a251215060b9a5b7b3a7a1b493849084a374b174907454b38473754371435143b0438043704350434031))).map Grid.toRows)
private def box13231_12_gram33_run0 : Option (Grid 12) := box13231_12_gram33_run0Rows.map Grid.ofRows
private theorem box13231_12_gram33_run0_eq : (box13231_12_gram32_left.bind (run row13231Orientation.signs 32 0x9062605265a192b06170b25060b961a892a690a6a0b46194a873914381435143b04390436052a251215060b9a5b7b3a7a1b493849084a374b174907454b38473754371435143b0438043704350434031)) = box13231_12_gram33_run0 := by decide +kernel

private def box13231_12_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram33_run0.bind (run row13231Orientation.signs 8 0x9062605265a192b06170b25060b961a8))).map Grid.toRows)
private def box13231_12_gram33_run32 : Option (Grid 12) := box13231_12_gram33_run32Rows.map Grid.ofRows
private theorem box13231_12_gram33_run32_eq : (box13231_12_gram33_run0.bind (run row13231Orientation.signs 8 0x9062605265a192b06170b25060b961a8)) = box13231_12_gram33_run32 := by decide +kernel

private theorem box13231_12_gram33_run : box13231_12_gram32_left.bind (run row13231Orientation.signs 40 0x9062605265a192b06170b25060b961a892a690a6a0b46194a873914381435143b04390436052a251215060b9a5b7b3a7a1b493849084a374b174907454b38473754371435143b0438043704350434031) = box13231_12_gram33_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x9062605265a192b06170b25060b961a892a690a6a0b46194a873914381435143b04390436052a251215060b9a5b7b3a7a1b493849084a374b174907454b38473754371435143b0438043704350434031 box13231_12_gram33_run0_eq (box13231_12_gram33_run32_eq)

def box13231_12_gram33 : Tree 12 := .close 40 0x9062605265a192b06170b25060b961a892a690a6a0b46194a873914381435143b04390436052a251215060b9a5b7b3a7a1b493849084a374b174907454b38473754371435143b0438043704350434031
private theorem box13231_12_gram33_checked : box13231_12_gram33.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram33_run (by decide +kernel)

private def box13231_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram32_right.bind (run row13231Orientation.signs 32 0x52a4a5b354b3a2b342b3b2a3b253a25353a2a352a532a2513240213042a6a296a3b4a5b3a2b392b342b3b253514342b032b0b250a5b7b3a7a1b49384a374b1748473b04350434031))).map Grid.toRows)
private def box13231_12_gram34_run0 : Option (Grid 12) := box13231_12_gram34_run0Rows.map Grid.ofRows
private theorem box13231_12_gram34_run0_eq : (box13231_12_gram32_right.bind (run row13231Orientation.signs 32 0x52a4a5b354b3a2b342b3b2a3b253a25353a2a352a532a2513240213042a6a296a3b4a5b3a2b392b342b3b253514342b032b0b250a5b7b3a7a1b49384a374b1748473b04350434031)) = box13231_12_gram34_run0 := by decide +kernel

private def box13231_12_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram34_run0.bind (run row13231Orientation.signs 4 0x52a4a5b354b3a2b3))).map Grid.toRows)
private def box13231_12_gram34_run32 : Option (Grid 12) := box13231_12_gram34_run32Rows.map Grid.ofRows
private theorem box13231_12_gram34_run32_eq : (box13231_12_gram34_run0.bind (run row13231Orientation.signs 4 0x52a4a5b354b3a2b3)) = box13231_12_gram34_run32 := by decide +kernel

private theorem box13231_12_gram34_run : box13231_12_gram32_right.bind (run row13231Orientation.signs 36 0x52a4a5b354b3a2b342b3b2a3b253a25353a2a352a532a2513240213042a6a296a3b4a5b3a2b392b342b3b253514342b032b0b250a5b7b3a7a1b49384a374b1748473b04350434031) = box13231_12_gram34_run32 :=
  run_from_eq row13231Orientation.signs 32 4 0x52a4a5b354b3a2b342b3b2a3b253a25353a2a352a532a2513240213042a6a296a3b4a5b3a2b392b342b3b253514342b032b0b250a5b7b3a7a1b49384a374b1748473b04350434031 box13231_12_gram34_run0_eq (box13231_12_gram34_run32_eq)

def box13231_12_gram34 : Tree 12 := .close 36 0x52a4a5b354b3a2b342b3b2a3b253a25353a2a352a532a2513240213042a6a296a3b4a5b3a2b392b342b3b253514342b032b0b250a5b7b3a7a1b49384a374b1748473b04350434031
private theorem box13231_12_gram34_checked : box13231_12_gram34.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram34_run (by decide +kernel)

def box13231_12_gram32 : Tree 12 := .split 10 0xb9a4a97454b3a9b7b3a7b1a7b6a476a4ba74a374 3 4 (59262220142455) box13231_12_gram33 box13231_12_gram34
private theorem box13231_12_gram32_checked : box13231_12_gram32.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram32_run box13231_12_gram32_left_eq box13231_12_gram32_right_eq box13231_12_gram33_checked box13231_12_gram34_checked

def box13231_12_gram30 : Tree 12 := .split 11 0x90717043514070838043a3b48473b053504390414031 4 7 (-104498123340668) box13231_12_gram31 box13231_12_gram32
private theorem box13231_12_gram30_checked : box13231_12_gram30.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram30_run box13231_12_gram30_left_eq box13231_12_gram30_right_eq box13231_12_gram31_checked box13231_12_gram32_checked

def box13231_12_gram24 : Tree 12 := .split 3 0x6497ba749174 3 4 (48370867256456) box13231_12_gram25 box13231_12_gram30
private theorem box13231_12_gram24_checked : box13231_12_gram24.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram24_run box13231_12_gram24_left_eq box13231_12_gram24_right_eq box13231_12_gram25_checked box13231_12_gram30_checked

private def box13231_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram23_right.bind (run row13231Orientation.signs 3 0xa9b7a3b4ba74))).map Grid.toRows)
private def box13231_12_gram35_run0 : Option (Grid 12) := box13231_12_gram35_run0Rows.map Grid.ofRows
private theorem box13231_12_gram35_run0_eq : (box13231_12_gram23_right.bind (run row13231Orientation.signs 3 0xa9b7a3b4ba74)) = box13231_12_gram35_run0 := by decide +kernel

private theorem box13231_12_gram35_run : box13231_12_gram23_right.bind (run row13231Orientation.signs 3 0xa9b7a3b4ba74) = box13231_12_gram35_run0 :=
  box13231_12_gram35_run0_eq

private def box13231_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram35_run0 0 0 3 4 (48370867256456) false).map Grid.toRows)
private def box13231_12_gram35_left : Option (Grid 12) := box13231_12_gram35_leftRows.map Grid.ofRows
private theorem box13231_12_gram35_left_eq : splitChild? row13231Orientation.signs box13231_12_gram35_run0 0 0 3 4 (48370867256456) false = box13231_12_gram35_left := by decide +kernel

private def box13231_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram35_run0 0 0 3 4 (48370867256456) true).map Grid.toRows)
private def box13231_12_gram35_right : Option (Grid 12) := box13231_12_gram35_rightRows.map Grid.ofRows
private theorem box13231_12_gram35_right_eq : splitChild? row13231Orientation.signs box13231_12_gram35_run0 0 0 3 4 (48370867256456) true = box13231_12_gram35_right := by decide +kernel

private def box13231_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram35_left.bind (run row13231Orientation.signs 19 0x51205384b1a754b371837053754381435043b3a793845384a374b05454b38473845390414031))).map Grid.toRows)
private def box13231_12_gram36_run0 : Option (Grid 12) := box13231_12_gram36_run0Rows.map Grid.ofRows
private theorem box13231_12_gram36_run0_eq : (box13231_12_gram35_left.bind (run row13231Orientation.signs 19 0x51205384b1a754b371837053754381435043b3a793845384a374b05454b38473845390414031)) = box13231_12_gram36_run0 := by decide +kernel

private theorem box13231_12_gram36_run : box13231_12_gram35_left.bind (run row13231Orientation.signs 19 0x51205384b1a754b371837053754381435043b3a793845384a374b05454b38473845390414031) = box13231_12_gram36_run0 :=
  box13231_12_gram36_run0_eq

private def box13231_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram36_run0 0 0 4 7 (-82238134238894) false).map Grid.toRows)
private def box13231_12_gram36_left : Option (Grid 12) := box13231_12_gram36_leftRows.map Grid.ofRows
private theorem box13231_12_gram36_left_eq : splitChild? row13231Orientation.signs box13231_12_gram36_run0 0 0 4 7 (-82238134238894) false = box13231_12_gram36_left := by decide +kernel

private def box13231_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram36_run0 0 0 4 7 (-82238134238894) true).map Grid.toRows)
private def box13231_12_gram36_right : Option (Grid 12) := box13231_12_gram36_rightRows.map Grid.ofRows
private theorem box13231_12_gram36_right_eq : splitChild? row13231Orientation.signs box13231_12_gram36_run0 0 0 4 7 (-82238134238894) true = box13231_12_gram36_right := by decide +kernel

private def box13231_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram36_left.bind (run row13231Orientation.signs 13 0x538454b38453538454b3b3a792a6b9a4ba74a974a37451747543))).map Grid.toRows)
private def box13231_12_gram37_run0 : Option (Grid 12) := box13231_12_gram37_run0Rows.map Grid.ofRows
private theorem box13231_12_gram37_run0_eq : (box13231_12_gram36_left.bind (run row13231Orientation.signs 13 0x538454b38453538454b3b3a792a6b9a4ba74a974a37451747543)) = box13231_12_gram37_run0 := by decide +kernel

private theorem box13231_12_gram37_run : box13231_12_gram36_left.bind (run row13231Orientation.signs 13 0x538454b38453538454b3b3a792a6b9a4ba74a974a37451747543) = box13231_12_gram37_run0 :=
  box13231_12_gram37_run0_eq

private def box13231_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram37_run0 0 0 3 4 (37479514370457) false).map Grid.toRows)
private def box13231_12_gram37_left : Option (Grid 12) := box13231_12_gram37_leftRows.map Grid.ofRows
private theorem box13231_12_gram37_left_eq : splitChild? row13231Orientation.signs box13231_12_gram37_run0 0 0 3 4 (37479514370457) false = box13231_12_gram37_left := by decide +kernel

private def box13231_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram37_run0 0 0 3 4 (37479514370457) true).map Grid.toRows)
private def box13231_12_gram37_right : Option (Grid 12) := box13231_12_gram37_rightRows.map Grid.ofRows
private theorem box13231_12_gram37_right_eq : splitChild? row13231Orientation.signs box13231_12_gram37_run0 0 0 3 4 (37479514370457) true = box13231_12_gram37_right := by decide +kernel

private def box13231_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram37_left.bind (run row13231Orientation.signs 32 0x72517290927021709720519892a69543914390437043905292714071a25172512150a5b793849184a15454b3718351838453954375438143504372a14071a5b7b3a793845384a37454b3847384537543714370434031))).map Grid.toRows)
private def box13231_12_gram38_run0 : Option (Grid 12) := box13231_12_gram38_run0Rows.map Grid.ofRows
private theorem box13231_12_gram38_run0_eq : (box13231_12_gram37_left.bind (run row13231Orientation.signs 32 0x72517290927021709720519892a69543914390437043905292714071a25172512150a5b793849184a15454b3718351838453954375438143504372a14071a5b7b3a793845384a37454b3847384537543714370434031)) = box13231_12_gram38_run0 := by decide +kernel

private def box13231_12_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram38_run0.bind (run row13231Orientation.signs 11 0x72517290927021709720519892a69543914390437043))).map Grid.toRows)
private def box13231_12_gram38_run32 : Option (Grid 12) := box13231_12_gram38_run32Rows.map Grid.ofRows
private theorem box13231_12_gram38_run32_eq : (box13231_12_gram38_run0.bind (run row13231Orientation.signs 11 0x72517290927021709720519892a69543914390437043)) = box13231_12_gram38_run32 := by decide +kernel

private theorem box13231_12_gram38_run : box13231_12_gram37_left.bind (run row13231Orientation.signs 43 0x72517290927021709720519892a69543914390437043905292714071a25172512150a5b793849184a15454b3718351838453954375438143504372a14071a5b7b3a793845384a37454b3847384537543714370434031) = box13231_12_gram38_run32 :=
  run_from_eq row13231Orientation.signs 32 11 0x72517290927021709720519892a69543914390437043905292714071a25172512150a5b793849184a15454b3718351838453954375438143504372a14071a5b7b3a793845384a37454b3847384537543714370434031 box13231_12_gram38_run0_eq (box13231_12_gram38_run32_eq)

def box13231_12_gram38 : Tree 12 := .close 43 0x72517290927021709720519892a69543914390437043905292714071a25172512150a5b793849184a15454b3718351838453954375438143504372a14071a5b7b3a793845384a37454b3847384537543714370434031
private theorem box13231_12_gram38_checked : box13231_12_gram38.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram38_run (by decide +kernel)

private def box13231_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram37_right.bind (run row13231Orientation.signs 32 0x93423240423032b992a642a6a296b943a251425192b0b250215064a8a5b7b3a7a1b493849084a374b174b07484737543b14371435143b04390438043704350434031))).map Grid.toRows)
private def box13231_12_gram39_run0 : Option (Grid 12) := box13231_12_gram39_run0Rows.map Grid.ofRows
private theorem box13231_12_gram39_run0_eq : (box13231_12_gram37_right.bind (run row13231Orientation.signs 32 0x93423240423032b992a642a6a296b943a251425192b0b250215064a8a5b7b3a7a1b493849084a374b174b07484737543b14371435143b04390438043704350434031)) = box13231_12_gram39_run0 := by decide +kernel

private def box13231_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram39_run0.bind (run row13231Orientation.signs 1 0x9342))).map Grid.toRows)
private def box13231_12_gram39_run32 : Option (Grid 12) := box13231_12_gram39_run32Rows.map Grid.ofRows
private theorem box13231_12_gram39_run32_eq : (box13231_12_gram39_run0.bind (run row13231Orientation.signs 1 0x9342)) = box13231_12_gram39_run32 := by decide +kernel

private theorem box13231_12_gram39_run : box13231_12_gram37_right.bind (run row13231Orientation.signs 33 0x93423240423032b992a642a6a296b943a251425192b0b250215064a8a5b7b3a7a1b493849084a374b174b07484737543b14371435143b04390438043704350434031) = box13231_12_gram39_run32 :=
  run_from_eq row13231Orientation.signs 32 1 0x93423240423032b992a642a6a296b943a251425192b0b250215064a8a5b7b3a7a1b493849084a374b174b07484737543b14371435143b04390438043704350434031 box13231_12_gram39_run0_eq (box13231_12_gram39_run32_eq)

def box13231_12_gram39 : Tree 12 := .close 33 0x93423240423032b992a642a6a296b943a251425192b0b250215064a8a5b7b3a7a1b493849084a374b174b07484737543b14371435143b04390438043704350434031
private theorem box13231_12_gram39_checked : box13231_12_gram39.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram39_run (by decide +kernel)

def box13231_12_gram37 : Tree 12 := .split 13 0x538454b38453538454b3b3a792a6b9a4ba74a974a37451747543 3 4 (37479514370457) box13231_12_gram38 box13231_12_gram39
private theorem box13231_12_gram37_checked : box13231_12_gram37.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram37_run box13231_12_gram37_left_eq box13231_12_gram37_right_eq box13231_12_gram38_checked box13231_12_gram39_checked

private def box13231_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram36_right.bind (run row13231Orientation.signs 32 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b384539543754370435043407142508295538454b38453954370435043407142512150a1b45384b17454b3718351839143814370435043407164a8b3a792a65384a974a3749374537491745174548384737043))).map Grid.toRows)
private def box13231_12_gram40_run0 : Option (Grid 12) := box13231_12_gram40_run0Rows.map Grid.ofRows
private theorem box13231_12_gram40_run0_eq : (box13231_12_gram36_right.bind (run row13231Orientation.signs 32 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b384539543754370435043407142508295538454b38453954370435043407142512150a1b45384b17454b3718351839143814370435043407164a8b3a792a65384a974a3749374537491745174548384737043)) = box13231_12_gram40_run0 := by decide +kernel

private def box13231_12_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram40_run0.bind (run row13231Orientation.signs 31 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b3845395437543704350434071425082955384))).map Grid.toRows)
private def box13231_12_gram40_run32 : Option (Grid 12) := box13231_12_gram40_run32Rows.map Grid.ofRows
private theorem box13231_12_gram40_run32_eq : (box13231_12_gram40_run0.bind (run row13231Orientation.signs 31 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b3845395437543704350434071425082955384)) = box13231_12_gram40_run32 := by decide +kernel

private theorem box13231_12_gram40_run : box13231_12_gram36_right.bind (run row13231Orientation.signs 63 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b384539543754370435043407142508295538454b38453954370435043407142512150a1b45384b17454b3718351839143814370435043407164a8b3a792a65384a974a3749374537491745174548384737043) = box13231_12_gram40_run32 :=
  run_from_eq row13231Orientation.signs 32 31 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b384539543754370435043407142508295538454b38453954370435043407142512150a1b45384b17454b3718351839143814370435043407164a8b3a792a65384a974a3749374537491745174548384737043 box13231_12_gram40_run0_eq (box13231_12_gram40_run32_eq)

def box13231_12_gram40 : Tree 12 := .close 63 0x54323240429792a642a6a29692a454b372a1a2517251217042505198a5b742a6a296928572855384825454b384539543754370435043407142508295538454b38453954370435043407142512150a1b45384b17454b3718351839143814370435043407164a8b3a792a65384a974a3749374537491745174548384737043
private theorem box13231_12_gram40_checked : box13231_12_gram40.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram40_run (by decide +kernel)

def box13231_12_gram36 : Tree 12 := .split 19 0x51205384b1a754b371837053754381435043b3a793845384a374b05454b38473845390414031 4 7 (-82238134238894) box13231_12_gram37 box13231_12_gram40
private theorem box13231_12_gram36_checked : box13231_12_gram36.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram35_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram36_run box13231_12_gram36_left_eq box13231_12_gram36_right_eq box13231_12_gram37_checked box13231_12_gram40_checked

private def box13231_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram35_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031))).map Grid.toRows)
private def box13231_12_gram41_run0 : Option (Grid 12) := box13231_12_gram41_run0Rows.map Grid.ofRows
private theorem box13231_12_gram41_run0_eq : (box13231_12_gram35_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031)) = box13231_12_gram41_run0 := by decide +kernel

private theorem box13231_12_gram41_run : box13231_12_gram35_right.bind (run row13231Orientation.signs 7 0x5140b1a7b0545043a04190414031) = box13231_12_gram41_run0 :=
  box13231_12_gram41_run0_eq

private def box13231_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram41_run0 0 0 4 7 (-82238134238894) false).map Grid.toRows)
private def box13231_12_gram41_left : Option (Grid 12) := box13231_12_gram41_leftRows.map Grid.ofRows
private theorem box13231_12_gram41_left_eq : splitChild? row13231Orientation.signs box13231_12_gram41_run0 0 0 4 7 (-82238134238894) false = box13231_12_gram41_left := by decide +kernel

private def box13231_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram41_run0 0 0 4 7 (-82238134238894) true).map Grid.toRows)
private def box13231_12_gram41_right : Option (Grid 12) := box13231_12_gram41_rightRows.map Grid.ofRows
private theorem box13231_12_gram41_right_eq : splitChild? row13231Orientation.signs box13231_12_gram41_run0 0 0 4 7 (-82238134238894) true = box13231_12_gram41_right := by decide +kernel

private def box13231_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram41_left.bind (run row13231Orientation.signs 12 0x60525043b6a454b3b3a7649792a6b9a4ba74a974a3748473))).map Grid.toRows)
private def box13231_12_gram42_run0 : Option (Grid 12) := box13231_12_gram42_run0Rows.map Grid.ofRows
private theorem box13231_12_gram42_run0_eq : (box13231_12_gram41_left.bind (run row13231Orientation.signs 12 0x60525043b6a454b3b3a7649792a6b9a4ba74a974a3748473)) = box13231_12_gram42_run0 := by decide +kernel

private theorem box13231_12_gram42_run : box13231_12_gram41_left.bind (run row13231Orientation.signs 12 0x60525043b6a454b3b3a7649792a6b9a4ba74a974a3748473) = box13231_12_gram42_run0 :=
  box13231_12_gram42_run0_eq

private def box13231_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram42_run0 0 0 3 4 (59262220142455) false).map Grid.toRows)
private def box13231_12_gram42_left : Option (Grid 12) := box13231_12_gram42_leftRows.map Grid.ofRows
private theorem box13231_12_gram42_left_eq : splitChild? row13231Orientation.signs box13231_12_gram42_run0 0 0 3 4 (59262220142455) false = box13231_12_gram42_left := by decide +kernel

private def box13231_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram42_run0 0 0 3 4 (59262220142455) true).map Grid.toRows)
private def box13231_12_gram42_right : Option (Grid 12) := box13231_12_gram42_rightRows.map Grid.ofRows
private theorem box13231_12_gram42_right_eq : splitChild? row13231Orientation.signs box13231_12_gram42_run0 0 0 3 4 (59262220142455) true = box13231_12_gram42_right := by decide +kernel

private def box13231_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram42_left.bind (run row13231Orientation.signs 32 0x92a6a28592a4a52182a0425021505198a5b742a6a296a1b4a87395437543b1439143814351438043504392b042b0b250938453849084a374b174b074a074907454b38473b04390438043704350434031))).map Grid.toRows)
private def box13231_12_gram43_run0 : Option (Grid 12) := box13231_12_gram43_run0Rows.map Grid.ofRows
private theorem box13231_12_gram43_run0_eq : (box13231_12_gram42_left.bind (run row13231Orientation.signs 32 0x92a6a28592a4a52182a0425021505198a5b742a6a296a1b4a87395437543b1439143814351438043504392b042b0b250938453849084a374b174b074a074907454b38473b04390438043704350434031)) = box13231_12_gram43_run0 := by decide +kernel

private def box13231_12_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram43_run0.bind (run row13231Orientation.signs 8 0x92a6a28592a4a52182a0425021505198))).map Grid.toRows)
private def box13231_12_gram43_run32 : Option (Grid 12) := box13231_12_gram43_run32Rows.map Grid.ofRows
private theorem box13231_12_gram43_run32_eq : (box13231_12_gram43_run0.bind (run row13231Orientation.signs 8 0x92a6a28592a4a52182a0425021505198)) = box13231_12_gram43_run32 := by decide +kernel

private theorem box13231_12_gram43_run : box13231_12_gram42_left.bind (run row13231Orientation.signs 40 0x92a6a28592a4a52182a0425021505198a5b742a6a296a1b4a87395437543b1439143814351438043504392b042b0b250938453849084a374b174b074a074907454b38473b04390438043704350434031) = box13231_12_gram43_run32 :=
  run_from_eq row13231Orientation.signs 32 8 0x92a6a28592a4a52182a0425021505198a5b742a6a296a1b4a87395437543b1439143814351438043504392b042b0b250938453849084a374b174b074a074907454b38473b04390438043704350434031 box13231_12_gram43_run0_eq (box13231_12_gram43_run32_eq)

def box13231_12_gram43 : Tree 12 := .close 40 0x92a6a28592a4a52182a0425021505198a5b742a6a296a1b4a87395437543b1439143814351438043504392b042b0b250938453849084a374b174b074a074907454b38473b04390438043704350434031
private theorem box13231_12_gram43_checked : box13231_12_gram43.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram43_run (by decide +kernel)

private def box13231_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram42_right.bind (run row13231Orientation.signs 32 0xa296a28592a4a9744253a53282a097803240a5b742a690a6a296a0b492b3a873b2537543b04390438043605242b032b0b25060b9b3a790a6a0b493849084a374b074a074907454b38473b0438043704350434031))).map Grid.toRows)
private def box13231_12_gram44_run0 : Option (Grid 12) := box13231_12_gram44_run0Rows.map Grid.ofRows
private theorem box13231_12_gram44_run0_eq : (box13231_12_gram42_right.bind (run row13231Orientation.signs 32 0xa296a28592a4a9744253a53282a097803240a5b742a690a6a296a0b492b3a873b2537543b04390438043605242b032b0b25060b9b3a790a6a0b493849084a374b074a074907454b38473b0438043704350434031)) = box13231_12_gram44_run0 := by decide +kernel

private def box13231_12_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram44_run0.bind (run row13231Orientation.signs 10 0xa296a28592a4a9744253a53282a097803240a5b7))).map Grid.toRows)
private def box13231_12_gram44_run32 : Option (Grid 12) := box13231_12_gram44_run32Rows.map Grid.ofRows
private theorem box13231_12_gram44_run32_eq : (box13231_12_gram44_run0.bind (run row13231Orientation.signs 10 0xa296a28592a4a9744253a53282a097803240a5b7)) = box13231_12_gram44_run32 := by decide +kernel

private theorem box13231_12_gram44_run : box13231_12_gram42_right.bind (run row13231Orientation.signs 42 0xa296a28592a4a9744253a53282a097803240a5b742a690a6a296a0b492b3a873b2537543b04390438043605242b032b0b25060b9b3a790a6a0b493849084a374b074a074907454b38473b0438043704350434031) = box13231_12_gram44_run32 :=
  run_from_eq row13231Orientation.signs 32 10 0xa296a28592a4a9744253a53282a097803240a5b742a690a6a296a0b492b3a873b2537543b04390438043605242b032b0b25060b9b3a790a6a0b493849084a374b074a074907454b38473b0438043704350434031 box13231_12_gram44_run0_eq (box13231_12_gram44_run32_eq)

def box13231_12_gram44 : Tree 12 := .close 42 0xa296a28592a4a9744253a53282a097803240a5b742a690a6a296a0b492b3a873b2537543b04390438043605242b032b0b25060b9b3a790a6a0b493849084a374b074a074907454b38473b0438043704350434031
private theorem box13231_12_gram44_checked : box13231_12_gram44.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram44_run (by decide +kernel)

def box13231_12_gram42 : Tree 12 := .split 12 0x60525043b6a454b3b3a7649792a6b9a4ba74a974a3748473 3 4 (59262220142455) box13231_12_gram43 box13231_12_gram44
private theorem box13231_12_gram42_checked : box13231_12_gram42.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram42_run box13231_12_gram42_left_eq box13231_12_gram42_right_eq box13231_12_gram43_checked box13231_12_gram44_checked

private def box13231_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram41_right.bind (run row13231Orientation.signs 11 0xb6a454b364a8a5b7b3a792a6b9a4a974a37484737543))).map Grid.toRows)
private def box13231_12_gram45_run0 : Option (Grid 12) := box13231_12_gram45_run0Rows.map Grid.ofRows
private theorem box13231_12_gram45_run0_eq : (box13231_12_gram41_right.bind (run row13231Orientation.signs 11 0xb6a454b364a8a5b7b3a792a6b9a4a974a37484737543)) = box13231_12_gram45_run0 := by decide +kernel

private theorem box13231_12_gram45_run : box13231_12_gram41_right.bind (run row13231Orientation.signs 11 0xb6a454b364a8a5b7b3a792a6b9a4a974a37484737543) = box13231_12_gram45_run0 :=
  box13231_12_gram45_run0_eq

private def box13231_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram45_run0 0 0 3 4 (59262220142455) false).map Grid.toRows)
private def box13231_12_gram45_left : Option (Grid 12) := box13231_12_gram45_leftRows.map Grid.ofRows
private theorem box13231_12_gram45_left_eq : splitChild? row13231Orientation.signs box13231_12_gram45_run0 0 0 3 4 (59262220142455) false = box13231_12_gram45_left := by decide +kernel

private def box13231_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13231Orientation.signs box13231_12_gram45_run0 0 0 3 4 (59262220142455) true).map Grid.toRows)
private def box13231_12_gram45_right : Option (Grid 12) := box13231_12_gram45_rightRows.map Grid.ofRows
private theorem box13231_12_gram45_right_eq : splitChild? row13231Orientation.signs box13231_12_gram45_run0 0 0 3 4 (59262220142455) true = box13231_12_gram45_right := by decide +kernel

private def box13231_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram45_left.bind (run row13231Orientation.signs 32 0x9062605265a192b06170b25060b961a961a85198a5b7a1b4b6a476a46194b1749174718395437543914381435143b04390435043605264a8b3a793845384a37454b38473704350434031))).map Grid.toRows)
private def box13231_12_gram46_run0 : Option (Grid 12) := box13231_12_gram46_run0Rows.map Grid.ofRows
private theorem box13231_12_gram46_run0_eq : (box13231_12_gram45_left.bind (run row13231Orientation.signs 32 0x9062605265a192b06170b25060b961a961a85198a5b7a1b4b6a476a46194b1749174718395437543914381435143b04390435043605264a8b3a793845384a37454b38473704350434031)) = box13231_12_gram46_run0 := by decide +kernel

private def box13231_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram46_run0.bind (run row13231Orientation.signs 5 0x9062605265a192b06170))).map Grid.toRows)
private def box13231_12_gram46_run32 : Option (Grid 12) := box13231_12_gram46_run32Rows.map Grid.ofRows
private theorem box13231_12_gram46_run32_eq : (box13231_12_gram46_run0.bind (run row13231Orientation.signs 5 0x9062605265a192b06170)) = box13231_12_gram46_run32 := by decide +kernel

private theorem box13231_12_gram46_run : box13231_12_gram45_left.bind (run row13231Orientation.signs 37 0x9062605265a192b06170b25060b961a961a85198a5b7a1b4b6a476a46194b1749174718395437543914381435143b04390435043605264a8b3a793845384a37454b38473704350434031) = box13231_12_gram46_run32 :=
  run_from_eq row13231Orientation.signs 32 5 0x9062605265a192b06170b25060b961a961a85198a5b7a1b4b6a476a46194b1749174718395437543914381435143b04390435043605264a8b3a793845384a37454b38473704350434031 box13231_12_gram46_run0_eq (box13231_12_gram46_run32_eq)

def box13231_12_gram46 : Tree 12 := .close 37 0x9062605265a192b06170b25060b961a961a85198a5b7a1b4b6a476a46194b1749174718395437543914381435143b04390435043605264a8b3a793845384a37454b38473704350434031
private theorem box13231_12_gram46_checked : box13231_12_gram46.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box13231_12_gram46_run (by decide +kernel)

private def box13231_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13231_12_gram45_right.bind (run row13231Orientation.signs 24 0x8374849090a66094904380439052605292b0b25060b964a890a695a4a58493849084a0748473b0438043704350434031))).map Grid.toRows)
private def box13231_12_gram47_run0 : Option (Grid 12) := box13231_12_gram47_run0Rows.map Grid.ofRows
private theorem box13231_12_gram47_run0_eq : (box13231_12_gram45_right.bind (run row13231Orientation.signs 24 0x8374849090a66094904380439052605292b0b25060b964a890a695a4a58493849084a0748473b0438043704350434031)) = box13231_12_gram47_run0 := by decide +kernel

private theorem box13231_12_gram47_run : box13231_12_gram45_right.bind (run row13231Orientation.signs 24 0x8374849090a66094904380439052605292b0b25060b964a890a695a4a58493849084a0748473b0438043704350434031) = box13231_12_gram47_run0 :=
  box13231_12_gram47_run0_eq

def box13231_12_gram47 : Tree 12 := .close 24 0x8374849090a66094904380439052605292b0b25060b964a890a695a4a58493849084a0748473b0438043704350434031
private theorem box13231_12_gram47_checked : box13231_12_gram47.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box13231_12_gram47_run (by decide +kernel)

def box13231_12_gram45 : Tree 12 := .split 11 0xb6a454b364a8a5b7b3a792a6b9a4a974a37484737543 3 4 (59262220142455) box13231_12_gram46 box13231_12_gram47
private theorem box13231_12_gram45_checked : box13231_12_gram45.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram45_run box13231_12_gram45_left_eq box13231_12_gram45_right_eq box13231_12_gram46_checked box13231_12_gram47_checked

def box13231_12_gram41 : Tree 12 := .split 7 0x5140b1a7b0545043a04190414031 4 7 (-82238134238894) box13231_12_gram42 box13231_12_gram45
private theorem box13231_12_gram41_checked : box13231_12_gram41.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram41_run box13231_12_gram41_left_eq box13231_12_gram41_right_eq box13231_12_gram42_checked box13231_12_gram45_checked

def box13231_12_gram35 : Tree 12 := .split 3 0xa9b7a3b4ba74 3 4 (48370867256456) box13231_12_gram36 box13231_12_gram41
private theorem box13231_12_gram35_checked : box13231_12_gram35.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram23_right = true :=
  Tree.checkToFrom_split_eq box13231_12_gram35_run box13231_12_gram35_left_eq box13231_12_gram35_right_eq box13231_12_gram36_checked box13231_12_gram41_checked

def box13231_12_gram23 : Tree 12 := .split 2 0x54b35483 4 7 (-93368128789781) box13231_12_gram24 box13231_12_gram35
theorem box13231_12_gram23_checked : box13231_12_gram23.checkToFrom row13231Orientation.signs (fun _ => false) box13231_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box13231_12_gram23_run box13231_12_gram23_left_eq box13231_12_gram23_right_eq box13231_12_gram24_checked box13231_12_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
