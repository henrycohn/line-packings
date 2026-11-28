module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram79_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_5_gram129_run0 : Option (Grid 12) := box27679_5_gram129_run0Rows.map Grid.ofRows
private theorem box27679_5_gram129_run0_eq : (box27679_5_gram79_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_5_gram129_run0 := by decide +kernel

private theorem box27679_5_gram129_run : box27679_5_gram79_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_5_gram129_run0 :=
  box27679_5_gram129_run0_eq

private def box27679_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram129_run0 0 0 1 7 (-80257819911461) false).map Grid.toRows)
private def box27679_5_gram129_left : Option (Grid 12) := box27679_5_gram129_leftRows.map Grid.ofRows
private theorem box27679_5_gram129_left_eq : splitChild? row27679Orientation.signs box27679_5_gram129_run0 0 0 1 7 (-80257819911461) false = box27679_5_gram129_left := by decide +kernel

private def box27679_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram129_run0 0 0 1 7 (-80257819911461) true).map Grid.toRows)
private def box27679_5_gram129_right : Option (Grid 12) := box27679_5_gram129_rightRows.map Grid.ofRows
private theorem box27679_5_gram129_right_eq : splitChild? row27679Orientation.signs box27679_5_gram129_run0 0 0 1 7 (-80257819911461) true = box27679_5_gram129_right := by decide +kernel

private theorem box27679_5_gram130_run : box27679_5_gram129_left.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram129_left :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram129_left

private def box27679_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram129_left 0 0 3 4 (181092070348257) false).map Grid.toRows)
private def box27679_5_gram130_left : Option (Grid 12) := box27679_5_gram130_leftRows.map Grid.ofRows
private theorem box27679_5_gram130_left_eq : splitChild? row27679Orientation.signs box27679_5_gram129_left 0 0 3 4 (181092070348257) false = box27679_5_gram130_left := by decide +kernel

private def box27679_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram129_left 0 0 3 4 (181092070348257) true).map Grid.toRows)
private def box27679_5_gram130_right : Option (Grid 12) := box27679_5_gram130_rightRows.map Grid.ofRows
private theorem box27679_5_gram130_right_eq : splitChild? row27679Orientation.signs box27679_5_gram129_left 0 0 3 4 (181092070348257) true = box27679_5_gram130_right := by decide +kernel

private def box27679_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram130_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031))).map Grid.toRows)
private def box27679_5_gram131_run0 : Option (Grid 12) := box27679_5_gram131_run0Rows.map Grid.ofRows
private theorem box27679_5_gram131_run0_eq : (box27679_5_gram130_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031)) = box27679_5_gram131_run0 := by decide +kernel

private theorem box27679_5_gram131_run : box27679_5_gram130_left.bind (run row27679Orientation.signs 6 0x9140b0839143904380434031) = box27679_5_gram131_run0 :=
  box27679_5_gram131_run0_eq

private def box27679_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram131_run0 0 0 1 7 (-90470197523757) false).map Grid.toRows)
private def box27679_5_gram131_left : Option (Grid 12) := box27679_5_gram131_leftRows.map Grid.ofRows
private theorem box27679_5_gram131_left_eq : splitChild? row27679Orientation.signs box27679_5_gram131_run0 0 0 1 7 (-90470197523757) false = box27679_5_gram131_left := by decide +kernel

private def box27679_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram131_run0 0 0 1 7 (-90470197523757) true).map Grid.toRows)
private def box27679_5_gram131_right : Option (Grid 12) := box27679_5_gram131_rightRows.map Grid.ofRows
private theorem box27679_5_gram131_right_eq : splitChild? row27679Orientation.signs box27679_5_gram131_run0 0 0 1 7 (-90470197523757) true = box27679_5_gram131_right := by decide +kernel

private def box27679_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram131_left.bind (run row27679Orientation.signs 3 0xa38797417341))).map Grid.toRows)
private def box27679_5_gram132_run0 : Option (Grid 12) := box27679_5_gram132_run0Rows.map Grid.ofRows
private theorem box27679_5_gram132_run0_eq : (box27679_5_gram131_left.bind (run row27679Orientation.signs 3 0xa38797417341)) = box27679_5_gram132_run0 := by decide +kernel

private theorem box27679_5_gram132_run : box27679_5_gram131_left.bind (run row27679Orientation.signs 3 0xa38797417341) = box27679_5_gram132_run0 :=
  box27679_5_gram132_run0_eq

private def box27679_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram132_run0 0 0 3 4 (173360513012811) false).map Grid.toRows)
private def box27679_5_gram132_left : Option (Grid 12) := box27679_5_gram132_leftRows.map Grid.ofRows
private theorem box27679_5_gram132_left_eq : splitChild? row27679Orientation.signs box27679_5_gram132_run0 0 0 3 4 (173360513012811) false = box27679_5_gram132_left := by decide +kernel

private def box27679_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram132_run0 0 0 3 4 (173360513012811) true).map Grid.toRows)
private def box27679_5_gram132_right : Option (Grid 12) := box27679_5_gram132_rightRows.map Grid.ofRows
private theorem box27679_5_gram132_right_eq : splitChild? row27679Orientation.signs box27679_5_gram132_run0 0 0 3 4 (173360513012811) true = box27679_5_gram132_right := by decide +kernel

private def box27679_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram132_left.bind (run row27679Orientation.signs 32 0xb0a4b091a091a471a9b0b1a7a187a087a165a873a673a173a073a371a365a165b084a673a321b790b490a165b084a673a132a3976197217376329741327097409140b193847391439043804370414031b490))).map Grid.toRows)
private def box27679_5_gram133_run0 : Option (Grid 12) := box27679_5_gram133_run0Rows.map Grid.ofRows
private theorem box27679_5_gram133_run0_eq : (box27679_5_gram132_left.bind (run row27679Orientation.signs 32 0xb0a4b091a091a471a9b0b1a7a187a087a165a873a673a173a073a371a365a165b084a673a321b790b490a165b084a673a132a3976197217376329741327097409140b193847391439043804370414031b490)) = box27679_5_gram133_run0 := by decide +kernel

private def box27679_5_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram133_run0.bind (run row27679Orientation.signs 9 0xb0a4b091a091a471a9b0b1a7a187a087a165))).map Grid.toRows)
private def box27679_5_gram133_run32 : Option (Grid 12) := box27679_5_gram133_run32Rows.map Grid.ofRows
private theorem box27679_5_gram133_run32_eq : (box27679_5_gram133_run0.bind (run row27679Orientation.signs 9 0xb0a4b091a091a471a9b0b1a7a187a087a165)) = box27679_5_gram133_run32 := by decide +kernel

private theorem box27679_5_gram133_run : box27679_5_gram132_left.bind (run row27679Orientation.signs 41 0xb0a4b091a091a471a9b0b1a7a187a087a165a873a673a173a073a371a365a165b084a673a321b790b490a165b084a673a132a3976197217376329741327097409140b193847391439043804370414031b490) = box27679_5_gram133_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xb0a4b091a091a471a9b0b1a7a187a087a165a873a673a173a073a371a365a165b084a673a321b790b490a165b084a673a132a3976197217376329741327097409140b193847391439043804370414031b490 box27679_5_gram133_run0_eq (box27679_5_gram133_run32_eq)

def box27679_5_gram133 : Tree 12 := .close 41 0xb0a4b091a091a471a9b0b1a7a187a087a165a873a673a173a073a371a365a165b084a673a321b790b490a165b084a673a132a3976197217376329741327097409140b193847391439043804370414031b490
private theorem box27679_5_gram133_checked : box27679_5_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram133_run (by decide +kernel)

private def box27679_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram132_right.bind (run row27679Orientation.signs 32 0x719661a5a673a1737632a371a3213270a1b8a897a165b184a673617321737632974198319731703132709140a397a387a174b1938193a47384739843974391439043734170414031))).map Grid.toRows)
private def box27679_5_gram134_run0 : Option (Grid 12) := box27679_5_gram134_run0Rows.map Grid.ofRows
private theorem box27679_5_gram134_run0_eq : (box27679_5_gram132_right.bind (run row27679Orientation.signs 32 0x719661a5a673a1737632a371a3213270a1b8a897a165b184a673617321737632974198319731703132709140a397a387a174b1938193a47384739843974391439043734170414031)) = box27679_5_gram134_run0 := by decide +kernel

private def box27679_5_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram134_run0.bind (run row27679Orientation.signs 4 0x719661a5a673a173))).map Grid.toRows)
private def box27679_5_gram134_run32 : Option (Grid 12) := box27679_5_gram134_run32Rows.map Grid.ofRows
private theorem box27679_5_gram134_run32_eq : (box27679_5_gram134_run0.bind (run row27679Orientation.signs 4 0x719661a5a673a173)) = box27679_5_gram134_run32 := by decide +kernel

private theorem box27679_5_gram134_run : box27679_5_gram132_right.bind (run row27679Orientation.signs 36 0x719661a5a673a1737632a371a3213270a1b8a897a165b184a673617321737632974198319731703132709140a397a387a174b1938193a47384739843974391439043734170414031) = box27679_5_gram134_run32 :=
  run_from_eq row27679Orientation.signs 32 4 0x719661a5a673a1737632a371a3213270a1b8a897a165b184a673617321737632974198319731703132709140a397a387a174b1938193a47384739843974391439043734170414031 box27679_5_gram134_run0_eq (box27679_5_gram134_run32_eq)

def box27679_5_gram134 : Tree 12 := .close 36 0x719661a5a673a1737632a371a3213270a1b8a897a165b184a673617321737632974198319731703132709140a397a387a174b1938193a47384739843974391439043734170414031
private theorem box27679_5_gram134_checked : box27679_5_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram134_run (by decide +kernel)

def box27679_5_gram132 : Tree 12 := .split 3 0xa38797417341 3 4 (173360513012811) box27679_5_gram133 box27679_5_gram134
private theorem box27679_5_gram132_checked : box27679_5_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram132_run box27679_5_gram132_left_eq box27679_5_gram132_right_eq box27679_5_gram133_checked box27679_5_gram134_checked

private def box27679_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram131_right.bind (run row27679Orientation.signs 10 0x5471b490756376323270a397a387974173417041))).map Grid.toRows)
private def box27679_5_gram135_run0 : Option (Grid 12) := box27679_5_gram135_run0Rows.map Grid.ofRows
private theorem box27679_5_gram135_run0_eq : (box27679_5_gram131_right.bind (run row27679Orientation.signs 10 0x5471b490756376323270a397a387974173417041)) = box27679_5_gram135_run0 := by decide +kernel

private theorem box27679_5_gram135_run : box27679_5_gram131_right.bind (run row27679Orientation.signs 10 0x5471b490756376323270a397a387974173417041) = box27679_5_gram135_run0 :=
  box27679_5_gram135_run0_eq

private def box27679_5_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram135_run0 0 0 3 4 (173360513012811) false).map Grid.toRows)
private def box27679_5_gram135_left : Option (Grid 12) := box27679_5_gram135_leftRows.map Grid.ofRows
private theorem box27679_5_gram135_left_eq : splitChild? row27679Orientation.signs box27679_5_gram135_run0 0 0 3 4 (173360513012811) false = box27679_5_gram135_left := by decide +kernel

private def box27679_5_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram135_run0 0 0 3 4 (173360513012811) true).map Grid.toRows)
private def box27679_5_gram135_right : Option (Grid 12) := box27679_5_gram135_rightRows.map Grid.ofRows
private theorem box27679_5_gram135_right_eq : splitChild? row27679Orientation.signs box27679_5_gram135_run0 0 0 3 4 (173360513012811) true = box27679_5_gram135_right := by decide +kernel

private def box27679_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram135_left.bind (run row27679Orientation.signs 32 0xb0a4b084a091a971a4718471803181a7a187a087a165a673a173a371a821b490a365a165b084a673a321b490a165b084a673a3976197217376329741b490827032709140843091439043804370414031))).map Grid.toRows)
private def box27679_5_gram136_run0 : Option (Grid 12) := box27679_5_gram136_run0Rows.map Grid.ofRows
private theorem box27679_5_gram136_run0_eq : (box27679_5_gram135_left.bind (run row27679Orientation.signs 32 0xb0a4b084a091a971a4718471803181a7a187a087a165a673a173a371a821b490a365a165b084a673a321b490a165b084a673a3976197217376329741b490827032709140843091439043804370414031)) = box27679_5_gram136_run0 := by decide +kernel

private def box27679_5_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram136_run0.bind (run row27679Orientation.signs 8 0xb0a4b084a091a971a4718471803181a7))).map Grid.toRows)
private def box27679_5_gram136_run32 : Option (Grid 12) := box27679_5_gram136_run32Rows.map Grid.ofRows
private theorem box27679_5_gram136_run32_eq : (box27679_5_gram136_run0.bind (run row27679Orientation.signs 8 0xb0a4b084a091a971a4718471803181a7)) = box27679_5_gram136_run32 := by decide +kernel

private theorem box27679_5_gram136_run : box27679_5_gram135_left.bind (run row27679Orientation.signs 40 0xb0a4b084a091a971a4718471803181a7a187a087a165a673a173a371a821b490a365a165b084a673a321b490a165b084a673a3976197217376329741b490827032709140843091439043804370414031) = box27679_5_gram136_run32 :=
  run_from_eq row27679Orientation.signs 32 8 0xb0a4b084a091a971a4718471803181a7a187a087a165a673a173a371a821b490a365a165b084a673a321b490a165b084a673a3976197217376329741b490827032709140843091439043804370414031 box27679_5_gram136_run0_eq (box27679_5_gram136_run32_eq)

def box27679_5_gram136 : Tree 12 := .close 40 0xb0a4b084a091a971a4718471803181a7a187a087a165a673a173a371a821b490a365a165b084a673a321b490a165b084a673a3976197217376329741b490827032709140843091439043804370414031
private theorem box27679_5_gram136_checked : box27679_5_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram135_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram136_run (by decide +kernel)

private def box27679_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram135_right.bind (run row27679Orientation.signs 32 0x917676a561a5a67575a3a6737563a6537632a3715371327075baa1b8a8b7b1a7a397a165b184a673617375637632b7819741b54197317031b490b1903270a387b184b084b193819384739843b543914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram137_run0 : Option (Grid 12) := box27679_5_gram137_run0Rows.map Grid.ofRows
private theorem box27679_5_gram137_run0_eq : (box27679_5_gram135_right.bind (run row27679Orientation.signs 32 0x917676a561a5a67575a3a6737563a6537632a3715371327075baa1b8a8b7b1a7a397a165b184a673617375637632b7819741b54197317031b490b1903270a387b184b084b193819384739843b543914390438043734170414031)) = box27679_5_gram137_run0 := by decide +kernel

private def box27679_5_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram137_run0.bind (run row27679Orientation.signs 13 0x917676a561a5a67575a3a6737563a6537632a3715371327075ba))).map Grid.toRows)
private def box27679_5_gram137_run32 : Option (Grid 12) := box27679_5_gram137_run32Rows.map Grid.ofRows
private theorem box27679_5_gram137_run32_eq : (box27679_5_gram137_run0.bind (run row27679Orientation.signs 13 0x917676a561a5a67575a3a6737563a6537632a3715371327075ba)) = box27679_5_gram137_run32 := by decide +kernel

private theorem box27679_5_gram137_run : box27679_5_gram135_right.bind (run row27679Orientation.signs 45 0x917676a561a5a67575a3a6737563a6537632a3715371327075baa1b8a8b7b1a7a397a165b184a673617375637632b7819741b54197317031b490b1903270a387b184b084b193819384739843b543914390438043734170414031) = box27679_5_gram137_run32 :=
  run_from_eq row27679Orientation.signs 32 13 0x917676a561a5a67575a3a6737563a6537632a3715371327075baa1b8a8b7b1a7a397a165b184a673617375637632b7819741b54197317031b490b1903270a387b184b084b193819384739843b543914390438043734170414031 box27679_5_gram137_run0_eq (box27679_5_gram137_run32_eq)

def box27679_5_gram137 : Tree 12 := .close 45 0x917676a561a5a67575a3a6737563a6537632a3715371327075baa1b8a8b7b1a7a397a165b184a673617375637632b7819741b54197317031b490b1903270a387b184b084b193819384739843b543914390438043734170414031
private theorem box27679_5_gram137_checked : box27679_5_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram135_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram137_run (by decide +kernel)

def box27679_5_gram135 : Tree 12 := .split 10 0x5471b490756376323270a397a387974173417041 3 4 (173360513012811) box27679_5_gram136 box27679_5_gram137
private theorem box27679_5_gram135_checked : box27679_5_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram131_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram135_run box27679_5_gram135_left_eq box27679_5_gram135_right_eq box27679_5_gram136_checked box27679_5_gram137_checked

def box27679_5_gram131 : Tree 12 := .split 6 0x9140b0839143904380434031 1 7 (-90470197523757) box27679_5_gram132 box27679_5_gram135
private theorem box27679_5_gram131_checked : box27679_5_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram131_run box27679_5_gram131_left_eq box27679_5_gram131_right_eq box27679_5_gram132_checked box27679_5_gram135_checked

private def box27679_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram130_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_5_gram138_run0 : Option (Grid 12) := box27679_5_gram138_run0Rows.map Grid.ofRows
private theorem box27679_5_gram138_run0_eq : (box27679_5_gram130_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_5_gram138_run0 := by decide +kernel

private theorem box27679_5_gram138_run : box27679_5_gram130_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_5_gram138_run0 :=
  box27679_5_gram138_run0_eq

def box27679_5_gram138 : Tree 12 := .close 1 0x7043
private theorem box27679_5_gram138_checked : box27679_5_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram130_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram138_run (by decide +kernel)

def box27679_5_gram130 : Tree 12 := .split 0 0x0 3 4 (181092070348257) box27679_5_gram131 box27679_5_gram138
private theorem box27679_5_gram130_checked : box27679_5_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram129_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram130_run box27679_5_gram130_left_eq box27679_5_gram130_right_eq box27679_5_gram131_checked box27679_5_gram138_checked

private def box27679_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram129_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_5_gram139_run0 : Option (Grid 12) := box27679_5_gram139_run0Rows.map Grid.ofRows
private theorem box27679_5_gram139_run0_eq : (box27679_5_gram129_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_5_gram139_run0 := by decide +kernel

private theorem box27679_5_gram139_run : box27679_5_gram129_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_5_gram139_run0 :=
  box27679_5_gram139_run0_eq

private def box27679_5_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram139_run0 0 0 3 4 (180450464255647) false).map Grid.toRows)
private def box27679_5_gram139_left : Option (Grid 12) := box27679_5_gram139_leftRows.map Grid.ofRows
private theorem box27679_5_gram139_left_eq : splitChild? row27679Orientation.signs box27679_5_gram139_run0 0 0 3 4 (180450464255647) false = box27679_5_gram139_left := by decide +kernel

private def box27679_5_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram139_run0 0 0 3 4 (180450464255647) true).map Grid.toRows)
private def box27679_5_gram139_right : Option (Grid 12) := box27679_5_gram139_rightRows.map Grid.ofRows
private theorem box27679_5_gram139_right_eq : splitChild? row27679Orientation.signs box27679_5_gram139_run0 0 0 3 4 (180450464255647) true = box27679_5_gram139_right := by decide +kernel

private def box27679_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram139_left.bind (run row27679Orientation.signs 12 0xb490b7409140b184b1938193b08398439143904380434031))).map Grid.toRows)
private def box27679_5_gram140_run0 : Option (Grid 12) := box27679_5_gram140_run0Rows.map Grid.ofRows
private theorem box27679_5_gram140_run0_eq : (box27679_5_gram139_left.bind (run row27679Orientation.signs 12 0xb490b7409140b184b1938193b08398439143904380434031)) = box27679_5_gram140_run0 := by decide +kernel

private theorem box27679_5_gram140_run : box27679_5_gram139_left.bind (run row27679Orientation.signs 12 0xb490b7409140b184b1938193b08398439143904380434031) = box27679_5_gram140_run0 :=
  box27679_5_gram140_run0_eq

private def box27679_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram140_run0 0 0 1 7 (-70045442299165) false).map Grid.toRows)
private def box27679_5_gram140_left : Option (Grid 12) := box27679_5_gram140_leftRows.map Grid.ofRows
private theorem box27679_5_gram140_left_eq : splitChild? row27679Orientation.signs box27679_5_gram140_run0 0 0 1 7 (-70045442299165) false = box27679_5_gram140_left := by decide +kernel

private def box27679_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram140_run0 0 0 1 7 (-70045442299165) true).map Grid.toRows)
private def box27679_5_gram140_right : Option (Grid 12) := box27679_5_gram140_rightRows.map Grid.ofRows
private theorem box27679_5_gram140_right_eq : splitChild? row27679Orientation.signs box27679_5_gram140_run0 0 0 1 7 (-70045442299165) true = box27679_5_gram140_right := by decide +kernel

private def box27679_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram140_left.bind (run row27679Orientation.signs 25 0x5471756353415471756353415471756353415471a821a165a67361732173756376323270a973b7817031a397a38797417341))).map Grid.toRows)
private def box27679_5_gram141_run0 : Option (Grid 12) := box27679_5_gram141_run0Rows.map Grid.ofRows
private theorem box27679_5_gram141_run0_eq : (box27679_5_gram140_left.bind (run row27679Orientation.signs 25 0x5471756353415471756353415471756353415471a821a165a67361732173756376323270a973b7817031a397a38797417341)) = box27679_5_gram141_run0 := by decide +kernel

private theorem box27679_5_gram141_run : box27679_5_gram140_left.bind (run row27679Orientation.signs 25 0x5471756353415471756353415471756353415471a821a165a67361732173756376323270a973b7817031a397a38797417341) = box27679_5_gram141_run0 :=
  box27679_5_gram141_run0_eq

private def box27679_5_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram141_run0 0 0 3 4 (173039709966506) false).map Grid.toRows)
private def box27679_5_gram141_left : Option (Grid 12) := box27679_5_gram141_leftRows.map Grid.ofRows
private theorem box27679_5_gram141_left_eq : splitChild? row27679Orientation.signs box27679_5_gram141_run0 0 0 3 4 (173039709966506) false = box27679_5_gram141_left := by decide +kernel

private def box27679_5_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram141_run0 0 0 3 4 (173039709966506) true).map Grid.toRows)
private def box27679_5_gram141_right : Option (Grid 12) := box27679_5_gram141_rightRows.map Grid.ofRows
private theorem box27679_5_gram141_right_eq : splitChild? row27679Orientation.signs box27679_5_gram141_run0 0 0 3 4 (173039709966506) true = box27679_5_gram141_right := by decide +kernel

private def box27679_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram141_left.bind (run row27679Orientation.signs 32 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a19075baa087a165a67382736173217375637632b781b5715471a821a9b0b19082703270a087b184b0848193847375639843b543914390438043a071534170414031))).map Grid.toRows)
private def box27679_5_gram142_run0 : Option (Grid 12) := box27679_5_gram142_run0Rows.map Grid.ofRows
private theorem box27679_5_gram142_run0_eq : (box27679_5_gram141_left.bind (run row27679Orientation.signs 32 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a19075baa087a165a67382736173217375637632b781b5715471a821a9b0b19082703270a087b184b0848193847375639843b543914390438043a071534170414031)) = box27679_5_gram142_run0 := by decide +kernel

private def box27679_5_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram142_run0.bind (run row27679Orientation.signs 16 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a190))).map Grid.toRows)
private def box27679_5_gram142_run32 : Option (Grid 12) := box27679_5_gram142_run32Rows.map Grid.ofRows
private theorem box27679_5_gram142_run32_eq : (box27679_5_gram142_run0.bind (run row27679Orientation.signs 16 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a190)) = box27679_5_gram142_run32 := by decide +kernel

private theorem box27679_5_gram142_run : box27679_5_gram141_left.bind (run row27679Orientation.signs 48 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a19075baa087a165a67382736173217375637632b781b5715471a821a9b0b19082703270a087b184b0848193847375639843b543914390438043a071534170414031) = box27679_5_gram142_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a19075baa087a165a67382736173217375637632b781b5715471a821a9b0b19082703270a087b184b0848193847375639843b543914390438043a071534170414031 box27679_5_gram142_run0_eq (box27679_5_gram142_run32_eq)

def box27679_5_gram142 : Tree 12 := .close 48 0x61a5a6757563765375a15341a187a17575a3a673756354715341a821a321a19075baa087a165a67382736173217375637632b781b5715471a821a9b0b19082703270a087b184b0848193847375639843b543914390438043a071534170414031
private theorem box27679_5_gram142_checked : box27679_5_gram142.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram141_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram142_run (by decide +kernel)

private def box27679_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram141_right.bind (run row27679Orientation.signs 16 0x719661a5a673a1737632a37197419731a3213270a387a165a673617391437341))).map Grid.toRows)
private def box27679_5_gram143_run0 : Option (Grid 12) := box27679_5_gram143_run0Rows.map Grid.ofRows
private theorem box27679_5_gram143_run0_eq : (box27679_5_gram141_right.bind (run row27679Orientation.signs 16 0x719661a5a673a1737632a37197419731a3213270a387a165a673617391437341)) = box27679_5_gram143_run0 := by decide +kernel

private theorem box27679_5_gram143_run : box27679_5_gram141_right.bind (run row27679Orientation.signs 16 0x719661a5a673a1737632a37197419731a3213270a387a165a673617391437341) = box27679_5_gram143_run0 :=
  box27679_5_gram143_run0_eq

def box27679_5_gram143 : Tree 12 := .close 16 0x719661a5a673a1737632a37197419731a3213270a387a165a673617391437341
private theorem box27679_5_gram143_checked : box27679_5_gram143.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram141_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram143_run (by decide +kernel)

def box27679_5_gram141 : Tree 12 := .split 25 0x5471756353415471756353415471756353415471a821a165a67361732173756376323270a973b7817031a397a38797417341 3 4 (173039709966506) box27679_5_gram142 box27679_5_gram143
private theorem box27679_5_gram141_checked : box27679_5_gram141.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram140_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram141_run box27679_5_gram141_left_eq box27679_5_gram141_right_eq box27679_5_gram142_checked box27679_5_gram143_checked

private def box27679_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram140_right.bind (run row27679Orientation.signs 20 0xa165a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b781974173417031))).map Grid.toRows)
private def box27679_5_gram144_run0 : Option (Grid 12) := box27679_5_gram144_run0Rows.map Grid.ofRows
private theorem box27679_5_gram144_run0_eq : (box27679_5_gram140_right.bind (run row27679Orientation.signs 20 0xa165a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b781974173417031)) = box27679_5_gram144_run0 := by decide +kernel

private theorem box27679_5_gram144_run : box27679_5_gram140_right.bind (run row27679Orientation.signs 20 0xa165a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b781974173417031) = box27679_5_gram144_run0 :=
  box27679_5_gram144_run0_eq

def box27679_5_gram144 : Tree 12 := .close 20 0xa165a67361737632a3713270a187a165a6736173763270313270a8b7a397a387b781974173417031
private theorem box27679_5_gram144_checked : box27679_5_gram144.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram140_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram144_run (by decide +kernel)

def box27679_5_gram140 : Tree 12 := .split 12 0xb490b7409140b184b1938193b08398439143904380434031 1 7 (-70045442299165) box27679_5_gram141 box27679_5_gram144
private theorem box27679_5_gram140_checked : box27679_5_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram139_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram140_run box27679_5_gram140_left_eq box27679_5_gram140_right_eq box27679_5_gram141_checked box27679_5_gram144_checked

private def box27679_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram139_right.bind (run row27679Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27679_5_gram145_run0 : Option (Grid 12) := box27679_5_gram145_run0Rows.map Grid.ofRows
private theorem box27679_5_gram145_run0_eq : (box27679_5_gram139_right.bind (run row27679Orientation.signs 1 0x7043)) = box27679_5_gram145_run0 := by decide +kernel

private theorem box27679_5_gram145_run : box27679_5_gram139_right.bind (run row27679Orientation.signs 1 0x7043) = box27679_5_gram145_run0 :=
  box27679_5_gram145_run0_eq

def box27679_5_gram145 : Tree 12 := .close 1 0x7043
private theorem box27679_5_gram145_checked : box27679_5_gram145.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram139_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram145_run (by decide +kernel)

def box27679_5_gram139 : Tree 12 := .split 2 0x70317341 3 4 (180450464255647) box27679_5_gram140 box27679_5_gram145
private theorem box27679_5_gram139_checked : box27679_5_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram129_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram139_run box27679_5_gram139_left_eq box27679_5_gram139_right_eq box27679_5_gram140_checked box27679_5_gram145_checked

def box27679_5_gram129 : Tree 12 := .split 1 0xb384 1 7 (-80257819911461) box27679_5_gram130 box27679_5_gram139
theorem box27679_5_gram129_checked : box27679_5_gram129.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram79_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram129_run box27679_5_gram129_left_eq box27679_5_gram129_right_eq box27679_5_gram130_checked box27679_5_gram139_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
