module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Box14.Bounds

/-! # Gram checks for row 28249 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box28249_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430))).map Grid.toRows)
private def box28249_14_gram24_run0 : Option (Grid 12) := box28249_14_gram24_run0Rows.map Grid.ofRows
private theorem box28249_14_gram24_run0_eq : (box28249_14_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430)) = box28249_14_gram24_run0 := by decide +kernel

private theorem box28249_14_gram24_run : box28249_14_gram0_right.bind (run row28249Orientation.signs 2 0xa930a430) = box28249_14_gram24_run0 :=
  box28249_14_gram24_run0_eq

private def box28249_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram24_run0 0 0 0 7 (82523017796489) false).map Grid.toRows)
private def box28249_14_gram24_left : Option (Grid 12) := box28249_14_gram24_leftRows.map Grid.ofRows
private theorem box28249_14_gram24_left_eq : splitChild? row28249Orientation.signs box28249_14_gram24_run0 0 0 0 7 (82523017796489) false = box28249_14_gram24_left := by decide +kernel

private def box28249_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram24_run0 0 0 0 7 (82523017796489) true).map Grid.toRows)
private def box28249_14_gram24_right : Option (Grid 12) := box28249_14_gram24_rightRows.map Grid.ofRows
private theorem box28249_14_gram24_right_eq : splitChild? row28249Orientation.signs box28249_14_gram24_run0 0 0 0 7 (82523017796489) true = box28249_14_gram24_right := by decide +kernel

private def box28249_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram24_left.bind (run row28249Orientation.signs 6 0xb78171407194879397407340))).map Grid.toRows)
private def box28249_14_gram25_run0 : Option (Grid 12) := box28249_14_gram25_run0Rows.map Grid.ofRows
private theorem box28249_14_gram25_run0_eq : (box28249_14_gram24_left.bind (run row28249Orientation.signs 6 0xb78171407194879397407340)) = box28249_14_gram25_run0 := by decide +kernel

private theorem box28249_14_gram25_run : box28249_14_gram24_left.bind (run row28249Orientation.signs 6 0xb78171407194879397407340) = box28249_14_gram25_run0 :=
  box28249_14_gram25_run0_eq

private def box28249_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram25_run0 0 0 0 10 (-32691719646054) false).map Grid.toRows)
private def box28249_14_gram25_left : Option (Grid 12) := box28249_14_gram25_leftRows.map Grid.ofRows
private theorem box28249_14_gram25_left_eq : splitChild? row28249Orientation.signs box28249_14_gram25_run0 0 0 0 10 (-32691719646054) false = box28249_14_gram25_left := by decide +kernel

private def box28249_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram25_run0 0 0 0 10 (-32691719646054) true).map Grid.toRows)
private def box28249_14_gram25_right : Option (Grid 12) := box28249_14_gram25_rightRows.map Grid.ofRows
private theorem box28249_14_gram25_right_eq : splitChild? row28249Orientation.signs box28249_14_gram25_run0 0 0 0 10 (-32691719646054) true = box28249_14_gram25_right := by decide +kernel

private def box28249_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram25_left.bind (run row28249Orientation.signs 11 0x73a8a37073a8879373a8879373a8879373a8a340a470))).map Grid.toRows)
private def box28249_14_gram26_run0 : Option (Grid 12) := box28249_14_gram26_run0Rows.map Grid.ofRows
private theorem box28249_14_gram26_run0_eq : (box28249_14_gram25_left.bind (run row28249Orientation.signs 11 0x73a8a37073a8879373a8879373a8879373a8a340a470)) = box28249_14_gram26_run0 := by decide +kernel

private theorem box28249_14_gram26_run : box28249_14_gram25_left.bind (run row28249Orientation.signs 11 0x73a8a37073a8879373a8879373a8879373a8a340a470) = box28249_14_gram26_run0 :=
  box28249_14_gram26_run0_eq

def box28249_14_gram26 : Tree 12 := .close 11 0x73a8a37073a8879373a8879373a8879373a8a340a470
private theorem box28249_14_gram26_checked : box28249_14_gram26.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram26_run (by decide +kernel)

private def box28249_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram25_right.bind (run row28249Orientation.signs 32 0xb091b08181b9b1a5b08480a3b491b981a341ba90a490a190b97098308130a9b8b7a8b0a8b1a587a380a3b781b4818741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340))).map Grid.toRows)
private def box28249_14_gram27_run0 : Option (Grid 12) := box28249_14_gram27_run0Rows.map Grid.ofRows
private theorem box28249_14_gram27_run0_eq : (box28249_14_gram25_right.bind (run row28249Orientation.signs 32 0xb091b08181b9b1a5b08480a3b491b981a341ba90a490a190b97098308130a9b8b7a8b0a8b1a587a380a3b781b4818741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340)) = box28249_14_gram27_run0 := by decide +kernel

private def box28249_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram27_run0.bind (run row28249Orientation.signs 9 0xb091b08181b9b1a5b08480a3b491b981a341))).map Grid.toRows)
private def box28249_14_gram27_run32 : Option (Grid 12) := box28249_14_gram27_run32Rows.map Grid.ofRows
private theorem box28249_14_gram27_run32_eq : (box28249_14_gram27_run0.bind (run row28249Orientation.signs 9 0xb091b08181b9b1a5b08480a3b491b981a341)) = box28249_14_gram27_run32 := by decide +kernel

private theorem box28249_14_gram27_run : box28249_14_gram25_right.bind (run row28249Orientation.signs 41 0xb091b08181b9b1a5b08480a3b491b981a341ba90a490a190b97098308130a9b8b7a8b0a8b1a587a380a3b781b4818741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340) = box28249_14_gram27_run32 :=
  run_from_eq row28249Orientation.signs 32 9 0xb091b08181b9b1a5b08480a3b491b981a341ba90a490a190b97098308130a9b8b7a8b0a8b1a587a380a3b781b4818741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340 box28249_14_gram27_run0_eq (box28249_14_gram27_run32_eq)

def box28249_14_gram27 : Tree 12 := .close 41 0xb091b08181b9b1a5b08480a3b491b981a341ba90a490a190b97098308130a9b8b7a8b0a8b1a587a380a3b781b4818741ba90a190b9709840a34084308130b7a8b0a887a380a3a983ba81a190a970a470a340
private theorem box28249_14_gram27_checked : box28249_14_gram27.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram27_run (by decide +kernel)

def box28249_14_gram25 : Tree 12 := .split 6 0xb78171407194879397407340 0 10 (-32691719646054) box28249_14_gram26 box28249_14_gram27
private theorem box28249_14_gram25_checked : box28249_14_gram25.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram25_run box28249_14_gram25_left_eq box28249_14_gram25_right_eq box28249_14_gram26_checked box28249_14_gram27_checked

private def box28249_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram24_right.bind (run row28249Orientation.signs 2 0x97407032))).map Grid.toRows)
private def box28249_14_gram28_run0 : Option (Grid 12) := box28249_14_gram28_run0Rows.map Grid.ofRows
private theorem box28249_14_gram28_run0_eq : (box28249_14_gram24_right.bind (run row28249Orientation.signs 2 0x97407032)) = box28249_14_gram28_run0 := by decide +kernel

private theorem box28249_14_gram28_run : box28249_14_gram24_right.bind (run row28249Orientation.signs 2 0x97407032) = box28249_14_gram28_run0 :=
  box28249_14_gram28_run0_eq

private def box28249_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram28_run0 0 0 0 10 (-38994069194945) false).map Grid.toRows)
private def box28249_14_gram28_left : Option (Grid 12) := box28249_14_gram28_leftRows.map Grid.ofRows
private theorem box28249_14_gram28_left_eq : splitChild? row28249Orientation.signs box28249_14_gram28_run0 0 0 0 10 (-38994069194945) false = box28249_14_gram28_left := by decide +kernel

private def box28249_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram28_run0 0 0 0 10 (-38994069194945) true).map Grid.toRows)
private def box28249_14_gram28_right : Option (Grid 12) := box28249_14_gram28_rightRows.map Grid.ofRows
private theorem box28249_14_gram28_right_eq : splitChild? row28249Orientation.signs box28249_14_gram28_run0 0 0 0 10 (-38994069194945) true = box28249_14_gram28_right := by decide +kernel

private theorem box28249_14_gram29_run : box28249_14_gram28_left.bind (run row28249Orientation.signs 0 0x0) = box28249_14_gram28_left :=
  run_from_zero row28249Orientation.signs 0 box28249_14_gram28_left

private def box28249_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram28_left 0 0 0 7 (107773767049743) false).map Grid.toRows)
private def box28249_14_gram29_left : Option (Grid 12) := box28249_14_gram29_leftRows.map Grid.ofRows
private theorem box28249_14_gram29_left_eq : splitChild? row28249Orientation.signs box28249_14_gram28_left 0 0 0 7 (107773767049743) false = box28249_14_gram29_left := by decide +kernel

private def box28249_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram28_left 0 0 0 7 (107773767049743) true).map Grid.toRows)
private def box28249_14_gram29_right : Option (Grid 12) := box28249_14_gram29_rightRows.map Grid.ofRows
private theorem box28249_14_gram29_right_eq : splitChild? row28249Orientation.signs box28249_14_gram28_left 0 0 0 7 (107773767049743) true = box28249_14_gram29_right := by decide +kernel

private def box28249_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram29_left.bind (run row28249Orientation.signs 17 0xb062b781b0a860977394719480a387937692ba8192a0a970a3709270974073407140))).map Grid.toRows)
private def box28249_14_gram30_run0 : Option (Grid 12) := box28249_14_gram30_run0Rows.map Grid.ofRows
private theorem box28249_14_gram30_run0_eq : (box28249_14_gram29_left.bind (run row28249Orientation.signs 17 0xb062b781b0a860977394719480a387937692ba8192a0a970a3709270974073407140)) = box28249_14_gram30_run0 := by decide +kernel

private theorem box28249_14_gram30_run : box28249_14_gram29_left.bind (run row28249Orientation.signs 17 0xb062b781b0a860977394719480a387937692ba8192a0a970a3709270974073407140) = box28249_14_gram30_run0 :=
  box28249_14_gram30_run0_eq

private def box28249_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram30_run0 0 0 0 10 (-59723621347174) false).map Grid.toRows)
private def box28249_14_gram30_left : Option (Grid 12) := box28249_14_gram30_leftRows.map Grid.ofRows
private theorem box28249_14_gram30_left_eq : splitChild? row28249Orientation.signs box28249_14_gram30_run0 0 0 0 10 (-59723621347174) false = box28249_14_gram30_left := by decide +kernel

private def box28249_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram30_run0 0 0 0 10 (-59723621347174) true).map Grid.toRows)
private def box28249_14_gram30_right : Option (Grid 12) := box28249_14_gram30_rightRows.map Grid.ofRows
private theorem box28249_14_gram30_right_eq : splitChild? row28249Orientation.signs box28249_14_gram30_run0 0 0 0 10 (-59723621347174) true = box28249_14_gram30_right := by decide +kernel

private def box28249_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram30_left.bind (run row28249Orientation.signs 32 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490a190b9702140951050a9b7a8b0a887a380a3a983a27395715041ba90b9704270a3409510b7a8b0a880a375a154a150a187a042a0ba90a390a190a970a470a270))).map Grid.toRows)
private def box28249_14_gram31_run0 : Option (Grid 12) := box28249_14_gram31_run0Rows.map Grid.ofRows
private theorem box28249_14_gram31_run0_eq : (box28249_14_gram30_left.bind (run row28249Orientation.signs 32 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490a190b9702140951050a9b7a8b0a887a380a3a983a27395715041ba90b9704270a3409510b7a8b0a880a375a154a150a187a042a0ba90a390a190a970a470a270)) = box28249_14_gram31_run0 := by decide +kernel

private def box28249_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram31_run0.bind (run row28249Orientation.signs 29 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490))).map Grid.toRows)
private def box28249_14_gram31_run32 : Option (Grid 12) := box28249_14_gram31_run32Rows.map Grid.ofRows
private theorem box28249_14_gram31_run32_eq : (box28249_14_gram31_run0.bind (run row28249Orientation.signs 29 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490)) = box28249_14_gram31_run32 := by decide +kernel

private theorem box28249_14_gram31_run : box28249_14_gram30_left.bind (run row28249Orientation.signs 61 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490a190b9702140951050a9b7a8b0a887a380a3a983a27395715041ba90b9704270a3409510b7a8b0a880a375a154a150a187a042a0ba90a390a190a970a470a270) = box28249_14_gram31_run32 :=
  run_from_eq row28249Orientation.signs 32 29 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490a190b9702140951050a9b7a8b0a887a380a3a983a27395715041ba90b9704270a3409510b7a8b0a880a375a154a150a187a042a0ba90a390a190a970a470a270 box28249_14_gram31_run0_eq (box28249_14_gram31_run32_eq)

def box28249_14_gram31 : Tree 12 := .close 61 0xb4a0b430b3a8b0a880a3a3b2ba32b091b321b3a8b296b9a5b1a5b493a983ba32b32132a0a340951050a9b3a8b296b9a5b1a595a192a0ba90a490a190b9702140951050a9b7a8b0a887a380a3a983a27395715041ba90b9704270a3409510b7a8b0a880a375a154a150a187a042a0ba90a390a190a970a470a270
private theorem box28249_14_gram31_checked : box28249_14_gram31.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram31_run (by decide +kernel)

private def box28249_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram30_right.bind (run row28249Orientation.signs 24 0xb910b1a5b084b4a0ba90b490b091b981b481b0a8b1a5b971ba90b7a8b796b1a5b9a0ba90a190a940b0a880a3a470a370))).map Grid.toRows)
private def box28249_14_gram32_run0 : Option (Grid 12) := box28249_14_gram32_run0Rows.map Grid.ofRows
private theorem box28249_14_gram32_run0_eq : (box28249_14_gram30_right.bind (run row28249Orientation.signs 24 0xb910b1a5b084b4a0ba90b490b091b981b481b0a8b1a5b971ba90b7a8b796b1a5b9a0ba90a190a940b0a880a3a470a370)) = box28249_14_gram32_run0 := by decide +kernel

private theorem box28249_14_gram32_run : box28249_14_gram30_right.bind (run row28249Orientation.signs 24 0xb910b1a5b084b4a0ba90b490b091b981b481b0a8b1a5b971ba90b7a8b796b1a5b9a0ba90a190a940b0a880a3a470a370) = box28249_14_gram32_run0 :=
  box28249_14_gram32_run0_eq

def box28249_14_gram32 : Tree 12 := .close 24 0xb910b1a5b084b4a0ba90b490b091b981b481b0a8b1a5b971ba90b7a8b796b1a5b9a0ba90a190a940b0a880a3a470a370
private theorem box28249_14_gram32_checked : box28249_14_gram32.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram32_run (by decide +kernel)

def box28249_14_gram30 : Tree 12 := .split 17 0xb062b781b0a860977394719480a387937692ba8192a0a970a3709270974073407140 0 10 (-59723621347174) box28249_14_gram31 box28249_14_gram32
private theorem box28249_14_gram30_checked : box28249_14_gram30.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram30_run box28249_14_gram30_left_eq box28249_14_gram30_right_eq box28249_14_gram31_checked box28249_14_gram32_checked

private def box28249_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram29_right.bind (run row28249Orientation.signs 16 0xb1a5a190a9709740714075a397437032ba8132a0a190a970a370a27097307320))).map Grid.toRows)
private def box28249_14_gram33_run0 : Option (Grid 12) := box28249_14_gram33_run0Rows.map Grid.ofRows
private theorem box28249_14_gram33_run0_eq : (box28249_14_gram29_right.bind (run row28249Orientation.signs 16 0xb1a5a190a9709740714075a397437032ba8132a0a190a970a370a27097307320)) = box28249_14_gram33_run0 := by decide +kernel

private theorem box28249_14_gram33_run : box28249_14_gram29_right.bind (run row28249Orientation.signs 16 0xb1a5a190a9709740714075a397437032ba8132a0a190a970a370a27097307320) = box28249_14_gram33_run0 :=
  box28249_14_gram33_run0_eq

private def box28249_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram33_run0 0 0 0 10 (-59723621347174) false).map Grid.toRows)
private def box28249_14_gram33_left : Option (Grid 12) := box28249_14_gram33_leftRows.map Grid.ofRows
private theorem box28249_14_gram33_left_eq : splitChild? row28249Orientation.signs box28249_14_gram33_run0 0 0 0 10 (-59723621347174) false = box28249_14_gram33_left := by decide +kernel

private def box28249_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_14_gram33_run0 0 0 0 10 (-59723621347174) true).map Grid.toRows)
private def box28249_14_gram33_right : Option (Grid 12) := box28249_14_gram33_rightRows.map Grid.ofRows
private theorem box28249_14_gram33_right_eq : splitChild? row28249Orientation.signs box28249_14_gram33_run0 0 0 0 10 (-59723621347174) true = box28249_14_gram33_right := by decide +kernel

private def box28249_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram33_left.bind (run row28249Orientation.signs 32 0xa3b2b38282b1b32182a0b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130))).map Grid.toRows)
private def box28249_14_gram34_run0 : Option (Grid 12) := box28249_14_gram34_run0Rows.map Grid.ofRows
private theorem box28249_14_gram34_run0_eq : (box28249_14_gram33_left.bind (run row28249Orientation.signs 32 0xa3b2b38282b1b32182a0b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130)) = box28249_14_gram34_run0 := by decide +kernel

private def box28249_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram34_run0.bind (run row28249Orientation.signs 2 0xa3b2b382))).map Grid.toRows)
private def box28249_14_gram34_run32 : Option (Grid 12) := box28249_14_gram34_run32Rows.map Grid.ofRows
private theorem box28249_14_gram34_run32_eq : (box28249_14_gram34_run0.bind (run row28249Orientation.signs 2 0xa3b2b382)) = box28249_14_gram34_run32 := by decide +kernel

private theorem box28249_14_gram34_run : box28249_14_gram33_left.bind (run row28249Orientation.signs 34 0xa3b2b38282b1b32182a0b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130) = box28249_14_gram34_run32 :=
  run_from_eq row28249Orientation.signs 32 2 0xa3b2b38282b1b32182a0b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130 box28249_14_gram34_run0_eq (box28249_14_gram34_run32_eq)

def box28249_14_gram34 : Tree 12 := .close 34 0xa3b2b38282b1b32182a0b296b1a580a3b9832173b3a2ba2192a032a0a190a970a370a270974071402130b296b1a521737032b9a1ba8192a032a0a190a270a940a430a130
private theorem box28249_14_gram34_checked : box28249_14_gram34.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box28249_14_gram34_run (by decide +kernel)

private def box28249_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram33_right.bind (run row28249Orientation.signs 32 0xb082b0728072873282b1b781827081302130b0a882a7b796b296b9a5b7a5b1a587a375a380a39573217376927032b9a195a1ba8192a032a0a190a970a370a270a940a430a130))).map Grid.toRows)
private def box28249_14_gram35_run0 : Option (Grid 12) := box28249_14_gram35_run0Rows.map Grid.ofRows
private theorem box28249_14_gram35_run0_eq : (box28249_14_gram33_right.bind (run row28249Orientation.signs 32 0xb082b0728072873282b1b781827081302130b0a882a7b796b296b9a5b7a5b1a587a375a380a39573217376927032b9a195a1ba8192a032a0a190a970a370a270a940a430a130)) = box28249_14_gram35_run0 := by decide +kernel

private def box28249_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram35_run0.bind (run row28249Orientation.signs 3 0xb082b0728072))).map Grid.toRows)
private def box28249_14_gram35_run32 : Option (Grid 12) := box28249_14_gram35_run32Rows.map Grid.ofRows
private theorem box28249_14_gram35_run32_eq : (box28249_14_gram35_run0.bind (run row28249Orientation.signs 3 0xb082b0728072)) = box28249_14_gram35_run32 := by decide +kernel

private theorem box28249_14_gram35_run : box28249_14_gram33_right.bind (run row28249Orientation.signs 35 0xb082b0728072873282b1b781827081302130b0a882a7b796b296b9a5b7a5b1a587a375a380a39573217376927032b9a195a1ba8192a032a0a190a970a370a270a940a430a130) = box28249_14_gram35_run32 :=
  run_from_eq row28249Orientation.signs 32 3 0xb082b0728072873282b1b781827081302130b0a882a7b796b296b9a5b7a5b1a587a375a380a39573217376927032b9a195a1ba8192a032a0a190a970a370a270a940a430a130 box28249_14_gram35_run0_eq (box28249_14_gram35_run32_eq)

def box28249_14_gram35 : Tree 12 := .close 35 0xb082b0728072873282b1b781827081302130b0a882a7b796b296b9a5b7a5b1a587a375a380a39573217376927032b9a195a1ba8192a032a0a190a970a370a270a940a430a130
private theorem box28249_14_gram35_checked : box28249_14_gram35.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram35_run (by decide +kernel)

def box28249_14_gram33 : Tree 12 := .split 16 0xb1a5a190a9709740714075a397437032ba8132a0a190a970a370a27097307320 0 10 (-59723621347174) box28249_14_gram34 box28249_14_gram35
private theorem box28249_14_gram33_checked : box28249_14_gram33.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram29_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram33_run box28249_14_gram33_left_eq box28249_14_gram33_right_eq box28249_14_gram34_checked box28249_14_gram35_checked

def box28249_14_gram29 : Tree 12 := .split 0 0x0 0 7 (107773767049743) box28249_14_gram30 box28249_14_gram33
private theorem box28249_14_gram29_checked : box28249_14_gram29.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box28249_14_gram29_run box28249_14_gram29_left_eq box28249_14_gram29_right_eq box28249_14_gram30_checked box28249_14_gram33_checked

private def box28249_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_14_gram28_right.bind (run row28249Orientation.signs 32 0xb084809398b1b091b981b481b4909840b1a5b0848493b491b981b481b9a0ba90a190a940984084308130b0a8b1a580a3a073ba81a190a970a470a370a940a430))).map Grid.toRows)
private def box28249_14_gram36_run0 : Option (Grid 12) := box28249_14_gram36_run0Rows.map Grid.ofRows
private theorem box28249_14_gram36_run0_eq : (box28249_14_gram28_right.bind (run row28249Orientation.signs 32 0xb084809398b1b091b981b481b4909840b1a5b0848493b491b981b481b9a0ba90a190a940984084308130b0a8b1a580a3a073ba81a190a970a470a370a940a430)) = box28249_14_gram36_run0 := by decide +kernel

private theorem box28249_14_gram36_run : box28249_14_gram28_right.bind (run row28249Orientation.signs 32 0xb084809398b1b091b981b481b4909840b1a5b0848493b491b981b481b9a0ba90a190a940984084308130b0a8b1a580a3a073ba81a190a970a470a370a940a430) = box28249_14_gram36_run0 :=
  box28249_14_gram36_run0_eq

def box28249_14_gram36 : Tree 12 := .close 32 0xb084809398b1b091b981b481b4909840b1a5b0848493b491b981b481b9a0ba90a190a940984084308130b0a8b1a580a3a073ba81a190a970a470a370a940a430
private theorem box28249_14_gram36_checked : box28249_14_gram36.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box28249_14_gram36_run (by decide +kernel)

def box28249_14_gram28 : Tree 12 := .split 2 0x97407032 0 10 (-38994069194945) box28249_14_gram29 box28249_14_gram36
private theorem box28249_14_gram28_checked : box28249_14_gram28.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram28_run box28249_14_gram28_left_eq box28249_14_gram28_right_eq box28249_14_gram29_checked box28249_14_gram36_checked

def box28249_14_gram24 : Tree 12 := .split 2 0xa930a430 0 7 (82523017796489) box28249_14_gram25 box28249_14_gram28
theorem box28249_14_gram24_checked : box28249_14_gram24.checkToFrom row28249Orientation.signs (fun _ => false) box28249_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_14_gram24_run box28249_14_gram24_left_eq box28249_14_gram24_right_eq box28249_14_gram25_checked box28249_14_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
