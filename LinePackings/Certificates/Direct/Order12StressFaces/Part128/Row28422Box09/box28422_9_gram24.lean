module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part128.Row28422Box09.Bounds

/-! # Gram checks for row 28422 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box28422_9_gram24_run : box28422_9_gram6_right.bind (run row28422Orientation.signs 0 0x0) = box28422_9_gram6_right :=
  run_from_zero row28422Orientation.signs 0 box28422_9_gram6_right

private def box28422_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram6_right 0 0 0 7 (161441033371359) false).map Grid.toRows)
private def box28422_9_gram24_left : Option (Grid 12) := box28422_9_gram24_leftRows.map Grid.ofRows
private theorem box28422_9_gram24_left_eq : splitChild? row28422Orientation.signs box28422_9_gram6_right 0 0 0 7 (161441033371359) false = box28422_9_gram24_left := by decide +kernel

private def box28422_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram6_right 0 0 0 7 (161441033371359) true).map Grid.toRows)
private def box28422_9_gram24_right : Option (Grid 12) := box28422_9_gram24_rightRows.map Grid.ofRows
private theorem box28422_9_gram24_right_eq : splitChild? row28422Orientation.signs box28422_9_gram6_right 0 0 0 7 (161441033371359) true = box28422_9_gram24_right := by decide +kernel

private def box28422_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram24_left.bind (run row28422Orientation.signs 3 0x974097817130))).map Grid.toRows)
private def box28422_9_gram25_run0 : Option (Grid 12) := box28422_9_gram25_run0Rows.map Grid.ofRows
private theorem box28422_9_gram25_run0_eq : (box28422_9_gram24_left.bind (run row28422Orientation.signs 3 0x974097817130)) = box28422_9_gram25_run0 := by decide +kernel

private theorem box28422_9_gram25_run : box28422_9_gram24_left.bind (run row28422Orientation.signs 3 0x974097817130) = box28422_9_gram25_run0 :=
  box28422_9_gram25_run0_eq

private def box28422_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram25_run0 0 0 4 7 (-78290524807165) false).map Grid.toRows)
private def box28422_9_gram25_left : Option (Grid 12) := box28422_9_gram25_leftRows.map Grid.ofRows
private theorem box28422_9_gram25_left_eq : splitChild? row28422Orientation.signs box28422_9_gram25_run0 0 0 4 7 (-78290524807165) false = box28422_9_gram25_left := by decide +kernel

private def box28422_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram25_run0 0 0 4 7 (-78290524807165) true).map Grid.toRows)
private def box28422_9_gram25_right : Option (Grid 12) := box28422_9_gram25_rightRows.map Grid.ofRows
private theorem box28422_9_gram25_right_eq : splitChild? row28422Orientation.signs box28422_9_gram25_run0 0 0 4 7 (-78290524807165) true = box28422_9_gram25_right := by decide +kernel

private def box28422_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram25_left.bind (run row28422Orientation.signs 26 0x908770848074849380939781987197a074a0a940a09770a4a0748193a091978198717190a940a140a09771a4a194a094a97497a4))).map Grid.toRows)
private def box28422_9_gram26_run0 : Option (Grid 12) := box28422_9_gram26_run0Rows.map Grid.ofRows
private theorem box28422_9_gram26_run0_eq : (box28422_9_gram25_left.bind (run row28422Orientation.signs 26 0x908770848074849380939781987197a074a0a940a09770a4a0748193a091978198717190a940a140a09771a4a194a094a97497a4)) = box28422_9_gram26_run0 := by decide +kernel

private theorem box28422_9_gram26_run : box28422_9_gram25_left.bind (run row28422Orientation.signs 26 0x908770848074849380939781987197a074a0a940a09770a4a0748193a091978198717190a940a140a09771a4a194a094a97497a4) = box28422_9_gram26_run0 :=
  box28422_9_gram26_run0_eq

def box28422_9_gram26 : Tree 12 := .close 26 0x908770848074849380939781987197a074a0a940a09770a4a0748193a091978198717190a940a140a09771a4a194a094a97497a4
private theorem box28422_9_gram26_checked : box28422_9_gram26.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram26_run (by decide +kernel)

private def box28422_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram25_right.bind (run row28422Orientation.signs 5 0x80747083804384707340))).map Grid.toRows)
private def box28422_9_gram27_run0 : Option (Grid 12) := box28422_9_gram27_run0Rows.map Grid.ofRows
private theorem box28422_9_gram27_run0_eq : (box28422_9_gram25_right.bind (run row28422Orientation.signs 5 0x80747083804384707340)) = box28422_9_gram27_run0 := by decide +kernel

private theorem box28422_9_gram27_run : box28422_9_gram25_right.bind (run row28422Orientation.signs 5 0x80747083804384707340) = box28422_9_gram27_run0 :=
  box28422_9_gram27_run0_eq

def box28422_9_gram27 : Tree 12 := .close 5 0x80747083804384707340
private theorem box28422_9_gram27_checked : box28422_9_gram27.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram27_run (by decide +kernel)

def box28422_9_gram25 : Tree 12 := .split 3 0x974097817130 4 7 (-78290524807165) box28422_9_gram26 box28422_9_gram27
private theorem box28422_9_gram25_checked : box28422_9_gram25.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram24_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram25_run box28422_9_gram25_left_eq box28422_9_gram25_right_eq box28422_9_gram26_checked box28422_9_gram27_checked

private def box28422_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram24_right.bind (run row28422Orientation.signs 5 0x97817190978197407120))).map Grid.toRows)
private def box28422_9_gram28_run0 : Option (Grid 12) := box28422_9_gram28_run0Rows.map Grid.ofRows
private theorem box28422_9_gram28_run0_eq : (box28422_9_gram24_right.bind (run row28422Orientation.signs 5 0x97817190978197407120)) = box28422_9_gram28_run0 := by decide +kernel

private theorem box28422_9_gram28_run : box28422_9_gram24_right.bind (run row28422Orientation.signs 5 0x97817190978197407120) = box28422_9_gram28_run0 :=
  box28422_9_gram28_run0_eq

private def box28422_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram28_run0 0 0 4 7 (-69358615698396) false).map Grid.toRows)
private def box28422_9_gram28_left : Option (Grid 12) := box28422_9_gram28_leftRows.map Grid.ofRows
private theorem box28422_9_gram28_left_eq : splitChild? row28422Orientation.signs box28422_9_gram28_run0 0 0 4 7 (-69358615698396) false = box28422_9_gram28_left := by decide +kernel

private def box28422_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram28_run0 0 0 4 7 (-69358615698396) true).map Grid.toRows)
private def box28422_9_gram28_right : Option (Grid 12) := box28422_9_gram28_rightRows.map Grid.ofRows
private theorem box28422_9_gram28_right_eq : splitChild? row28422Orientation.signs box28422_9_gram28_run0 0 0 4 7 (-69358615698396) true = box28422_9_gram28_right := by decide +kernel

private def box28422_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram28_left.bind (run row28422Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box28422_9_gram29_run0 : Option (Grid 12) := box28422_9_gram29_run0Rows.map Grid.ofRows
private theorem box28422_9_gram29_run0_eq : (box28422_9_gram28_left.bind (run row28422Orientation.signs 1 0x42a7)) = box28422_9_gram29_run0 := by decide +kernel

private theorem box28422_9_gram29_run : box28422_9_gram28_left.bind (run row28422Orientation.signs 1 0x42a7) = box28422_9_gram29_run0 :=
  box28422_9_gram29_run0_eq

private def box28422_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram29_run0 0 0 0 7 (184461637789600) false).map Grid.toRows)
private def box28422_9_gram29_left : Option (Grid 12) := box28422_9_gram29_leftRows.map Grid.ofRows
private theorem box28422_9_gram29_left_eq : splitChild? row28422Orientation.signs box28422_9_gram29_run0 0 0 0 7 (184461637789600) false = box28422_9_gram29_left := by decide +kernel

private def box28422_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram29_run0 0 0 0 7 (184461637789600) true).map Grid.toRows)
private def box28422_9_gram29_right : Option (Grid 12) := box28422_9_gram29_rightRows.map Grid.ofRows
private theorem box28422_9_gram29_right_eq : splitChild? row28422Orientation.signs box28422_9_gram29_run0 0 0 0 7 (184461637789600) true = box28422_9_gram29_right := by decide +kernel

private def box28422_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram29_left.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1a091a190a94063a9a697a097a0919781b48198716390a1907190a940a097b1a5a17476929781a041a19071909270a940a0979276a094a9749781987171909740))).map Grid.toRows)
private def box28422_9_gram30_run0 : Option (Grid 12) := box28422_9_gram30_run0Rows.map Grid.ofRows
private theorem box28422_9_gram30_run0_eq : (box28422_9_gram29_left.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1a091a190a94063a9a697a097a0919781b48198716390a1907190a940a097b1a5a17476929781a041a19071909270a940a0979276a094a9749781987171909740)) = box28422_9_gram30_run0 := by decide +kernel

private def box28422_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram30_run0.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1))).map Grid.toRows)
private def box28422_9_gram30_run32 : Option (Grid 12) := box28422_9_gram30_run32Rows.map Grid.ofRows
private theorem box28422_9_gram30_run32_eq : (box28422_9_gram30_run0.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1)) = box28422_9_gram30_run32 := by decide +kernel

private def box28422_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram30_run32.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072))).map Grid.toRows)
private def box28422_9_gram30_run64 : Option (Grid 12) := box28422_9_gram30_run64Rows.map Grid.ofRows
private theorem box28422_9_gram30_run64_eq : (box28422_9_gram30_run32.bind (run row28422Orientation.signs 32 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072)) = box28422_9_gram30_run64 := by decide +kernel

private def box28422_9_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram30_run64.bind (run row28422Orientation.signs 16 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940))).map Grid.toRows)
private def box28422_9_gram30_run96 : Option (Grid 12) := box28422_9_gram30_run96Rows.map Grid.ofRows
private theorem box28422_9_gram30_run96_eq : (box28422_9_gram30_run64.bind (run row28422Orientation.signs 16 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940)) = box28422_9_gram30_run96 := by decide +kernel

private theorem box28422_9_gram30_run : box28422_9_gram29_left.bind (run row28422Orientation.signs 112 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1a091a190a94063a9a697a097a0919781b48198716390a1907190a940a097b1a5a17476929781a041a19071909270a940a0979276a094a9749781987171909740) = box28422_9_gram30_run96 :=
  run_from_eq row28422Orientation.signs 32 80 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1a091a190a94063a9a697a097a0919781b48198716390a1907190a940a097b1a5a17476929781a041a19071909270a940a0979276a094a9749781987171909740 box28422_9_gram30_run0_eq (run_from_eq row28422Orientation.signs 32 48 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1 box28422_9_gram30_run32_eq (run_from_eq row28422Orientation.signs 32 16 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072 box28422_9_gram30_run64_eq (box28422_9_gram30_run96_eq)))

def box28422_9_gram30 : Tree 12 := .close 112 0x21b821b6b296b1a5a195b96565a3a65353918271b921ba90a69061902190a940a340951063a960a950a9a09795b6b2969276b1a565a3a65365436072b971b0615041ba90a69071906190a940764063a9a6976197a097b1a5a694b08461746072b451ba9064909270a940a340762060a9a697a097b08454a3649361936072b06254a19781b451a1907190a940a340762063a960a9a097a69484936493607254a1a091a190a94063a9a697a097a0919781b48198716390a1907190a940a097b1a5a17476929781a041a19071909270a940a0979276a094a9749781987171909740
private theorem box28422_9_gram30_checked : box28422_9_gram30.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram30_run (by decide +kernel)

private def box28422_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram29_right.bind (run row28422Orientation.signs 14 0xa097a940a0976390a940a097a940a097a940a097a094a97497407320))).map Grid.toRows)
private def box28422_9_gram31_run0 : Option (Grid 12) := box28422_9_gram31_run0Rows.map Grid.ofRows
private theorem box28422_9_gram31_run0_eq : (box28422_9_gram29_right.bind (run row28422Orientation.signs 14 0xa097a940a0976390a940a097a940a097a940a097a094a97497407320)) = box28422_9_gram31_run0 := by decide +kernel

private theorem box28422_9_gram31_run : box28422_9_gram29_right.bind (run row28422Orientation.signs 14 0xa097a940a0976390a940a097a940a097a940a097a094a97497407320) = box28422_9_gram31_run0 :=
  box28422_9_gram31_run0_eq

private def box28422_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram31_run0 0 0 4 7 (-92379220116637) false).map Grid.toRows)
private def box28422_9_gram31_left : Option (Grid 12) := box28422_9_gram31_leftRows.map Grid.ofRows
private theorem box28422_9_gram31_left_eq : splitChild? row28422Orientation.signs box28422_9_gram31_run0 0 0 4 7 (-92379220116637) false = box28422_9_gram31_left := by decide +kernel

private def box28422_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram31_run0 0 0 4 7 (-92379220116637) true).map Grid.toRows)
private def box28422_9_gram31_right : Option (Grid 12) := box28422_9_gram31_rightRows.map Grid.ofRows
private theorem box28422_9_gram31_right_eq : splitChild? row28422Orientation.signs box28422_9_gram31_run0 0 0 4 7 (-92379220116637) true = box28422_9_gram31_right := by decide +kernel

private def box28422_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram31_left.bind (run row28422Orientation.signs 11 0x9276b1a576924231a190a9402130a074927032707340))).map Grid.toRows)
private def box28422_9_gram32_run0 : Option (Grid 12) := box28422_9_gram32_run0Rows.map Grid.ofRows
private theorem box28422_9_gram32_run0_eq : (box28422_9_gram31_left.bind (run row28422Orientation.signs 11 0x9276b1a576924231a190a9402130a074927032707340)) = box28422_9_gram32_run0 := by decide +kernel

private theorem box28422_9_gram32_run : box28422_9_gram31_left.bind (run row28422Orientation.signs 11 0x9276b1a576924231a190a9402130a074927032707340) = box28422_9_gram32_run0 :=
  box28422_9_gram32_run0_eq

private def box28422_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram32_run0 0 0 0 7 (195971939998720) false).map Grid.toRows)
private def box28422_9_gram32_left : Option (Grid 12) := box28422_9_gram32_leftRows.map Grid.ofRows
private theorem box28422_9_gram32_left_eq : splitChild? row28422Orientation.signs box28422_9_gram32_run0 0 0 0 7 (195971939998720) false = box28422_9_gram32_left := by decide +kernel

private def box28422_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28422Orientation.signs box28422_9_gram32_run0 0 0 0 7 (195971939998720) true).map Grid.toRows)
private def box28422_9_gram32_right : Option (Grid 12) := box28422_9_gram32_rightRows.map Grid.ofRows
private theorem box28422_9_gram32_right_eq : splitChild? row28422Orientation.signs box28422_9_gram32_run0 0 0 0 7 (195971939998720) true = box28422_9_gram32_right := by decide +kernel

private def box28422_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram32_left.bind (run row28422Orientation.signs 28 0x61a565a3a653a69065a360727690a190a940a34063a9a6976197a097609760727632a940612063a9a697a097769271909270327097407340))).map Grid.toRows)
private def box28422_9_gram33_run0 : Option (Grid 12) := box28422_9_gram33_run0Rows.map Grid.ofRows
private theorem box28422_9_gram33_run0_eq : (box28422_9_gram32_left.bind (run row28422Orientation.signs 28 0x61a565a3a653a69065a360727690a190a940a34063a9a6976197a097609760727632a940612063a9a697a097769271909270327097407340)) = box28422_9_gram33_run0 := by decide +kernel

private theorem box28422_9_gram33_run : box28422_9_gram32_left.bind (run row28422Orientation.signs 28 0x61a565a3a653a69065a360727690a190a940a34063a9a6976197a097609760727632a940612063a9a697a097769271909270327097407340) = box28422_9_gram33_run0 :=
  box28422_9_gram33_run0_eq

def box28422_9_gram33 : Tree 12 := .close 28 0x61a565a3a653a69065a360727690a190a940a34063a9a6976197a097609760727632a940612063a9a697a097769271909270327097407340
private theorem box28422_9_gram33_checked : box28422_9_gram33.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box28422_9_gram33_run (by decide +kernel)

private def box28422_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram32_right.bind (run row28422Orientation.signs 32 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a9406197a09760727690a940a097607276426490a940a097609761946072764264906497764264976072764282712130649776927190927042703270974073407320))).map Grid.toRows)
private def box28422_9_gram34_run0 : Option (Grid 12) := box28422_9_gram34_run0Rows.map Grid.ofRows
private theorem box28422_9_gram34_run0_eq : (box28422_9_gram32_right.bind (run row28422Orientation.signs 32 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a9406197a09760727690a940a097607276426490a940a097609761946072764264906497764264976072764282712130649776927190927042703270974073407320)) = box28422_9_gram34_run0 := by decide +kernel

private def box28422_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram34_run0.bind (run row28422Orientation.signs 32 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a940))).map Grid.toRows)
private def box28422_9_gram34_run32 : Option (Grid 12) := box28422_9_gram34_run32Rows.map Grid.ofRows
private theorem box28422_9_gram34_run32_eq : (box28422_9_gram34_run0.bind (run row28422Orientation.signs 32 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a940)) = box28422_9_gram34_run32 := by decide +kernel

private def box28422_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram34_run32.bind (run row28422Orientation.signs 6 0xb172b162b781b28121b6b296))).map Grid.toRows)
private def box28422_9_gram34_run64 : Option (Grid 12) := box28422_9_gram34_run64Rows.map Grid.ofRows
private theorem box28422_9_gram34_run64_eq : (box28422_9_gram34_run32.bind (run row28422Orientation.signs 6 0xb172b162b781b28121b6b296)) = box28422_9_gram34_run64 := by decide +kernel

private theorem box28422_9_gram34_run : box28422_9_gram32_right.bind (run row28422Orientation.signs 70 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a9406197a09760727690a940a097607276426490a940a097609761946072764264906497764264976072764282712130649776927190927042703270974073407320) = box28422_9_gram34_run64 :=
  run_from_eq row28422Orientation.signs 32 38 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a9406197a09760727690a940a097607276426490a940a097609761946072764264906497764264976072764282712130649776927190927042703270974073407320 box28422_9_gram34_run0_eq (run_from_eq row28422Orientation.signs 32 6 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a940 box28422_9_gram34_run32_eq (box28422_9_gram34_run64_eq))

def box28422_9_gram34 : Tree 12 := .close 70 0xb172b162b781b28121b6b296b1a5b983ba906197b3a5b062b061b9a0ba9076906097b1a56072b061ba9076906197b1a56072b062b061ba907690a9406197a09760976072b062b0617690a9406197a09760727690a940a097607276426490a940a097609761946072764264906497764264976072764282712130649776927190927042703270974073407320
private theorem box28422_9_gram34_checked : box28422_9_gram34.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram34_run (by decide +kernel)

def box28422_9_gram32 : Tree 12 := .split 11 0x9276b1a576924231a190a9402130a074927032707340 0 7 (195971939998720) box28422_9_gram33 box28422_9_gram34
private theorem box28422_9_gram32_checked : box28422_9_gram32.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram32_run box28422_9_gram32_left_eq box28422_9_gram32_right_eq box28422_9_gram33_checked box28422_9_gram34_checked

private def box28422_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram31_right.bind (run row28422Orientation.signs 32 0x629092609276609464726072428182717690649071902190764097209276607481936072987192716490719021907640972092766072764297814281987192718271423164907190972060a99276649360722190972063a9a6976497927676929270a94081309276a07480749740))).map Grid.toRows)
private def box28422_9_gram35_run0 : Option (Grid 12) := box28422_9_gram35_run0Rows.map Grid.ofRows
private theorem box28422_9_gram35_run0_eq : (box28422_9_gram31_right.bind (run row28422Orientation.signs 32 0x629092609276609464726072428182717690649071902190764097209276607481936072987192716490719021907640972092766072764297814281987192718271423164907190972060a99276649360722190972063a9a6976497927676929270a94081309276a07480749740)) = box28422_9_gram35_run0 := by decide +kernel

private def box28422_9_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram35_run0.bind (run row28422Orientation.signs 23 0x62909260927660946472607242818271769064907190219076409720927660748193607298719271649071902190))).map Grid.toRows)
private def box28422_9_gram35_run32 : Option (Grid 12) := box28422_9_gram35_run32Rows.map Grid.ofRows
private theorem box28422_9_gram35_run32_eq : (box28422_9_gram35_run0.bind (run row28422Orientation.signs 23 0x62909260927660946472607242818271769064907190219076409720927660748193607298719271649071902190)) = box28422_9_gram35_run32 := by decide +kernel

private theorem box28422_9_gram35_run : box28422_9_gram31_right.bind (run row28422Orientation.signs 55 0x629092609276609464726072428182717690649071902190764097209276607481936072987192716490719021907640972092766072764297814281987192718271423164907190972060a99276649360722190972063a9a6976497927676929270a94081309276a07480749740) = box28422_9_gram35_run32 :=
  run_from_eq row28422Orientation.signs 32 23 0x629092609276609464726072428182717690649071902190764097209276607481936072987192716490719021907640972092766072764297814281987192718271423164907190972060a99276649360722190972063a9a6976497927676929270a94081309276a07480749740 box28422_9_gram35_run0_eq (box28422_9_gram35_run32_eq)

def box28422_9_gram35 : Tree 12 := .close 55 0x629092609276609464726072428182717690649071902190764097209276607481936072987192716490719021907640972092766072764297814281987192718271423164907190972060a99276649360722190972063a9a6976497927676929270a94081309276a07480749740
private theorem box28422_9_gram35_checked : box28422_9_gram35.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram35_run (by decide +kernel)

def box28422_9_gram31 : Tree 12 := .split 14 0xa097a940a0976390a940a097a940a097a940a097a094a97497407320 4 7 (-92379220116637) box28422_9_gram32 box28422_9_gram35
private theorem box28422_9_gram31_checked : box28422_9_gram31.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram31_run box28422_9_gram31_left_eq box28422_9_gram31_right_eq box28422_9_gram32_checked box28422_9_gram35_checked

def box28422_9_gram29 : Tree 12 := .split 1 0x42a7 0 7 (184461637789600) box28422_9_gram30 box28422_9_gram31
private theorem box28422_9_gram29_checked : box28422_9_gram29.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box28422_9_gram29_run box28422_9_gram29_left_eq box28422_9_gram29_right_eq box28422_9_gram30_checked box28422_9_gram31_checked

private def box28422_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28422_9_gram28_right.bind (run row28422Orientation.signs 21 0x976292818271972182907190219097809270813092767184708480748493809376929781987171909740))).map Grid.toRows)
private def box28422_9_gram36_run0 : Option (Grid 12) := box28422_9_gram36_run0Rows.map Grid.ofRows
private theorem box28422_9_gram36_run0_eq : (box28422_9_gram28_right.bind (run row28422Orientation.signs 21 0x976292818271972182907190219097809270813092767184708480748493809376929781987171909740)) = box28422_9_gram36_run0 := by decide +kernel

private theorem box28422_9_gram36_run : box28422_9_gram28_right.bind (run row28422Orientation.signs 21 0x976292818271972182907190219097809270813092767184708480748493809376929781987171909740) = box28422_9_gram36_run0 :=
  box28422_9_gram36_run0_eq

def box28422_9_gram36 : Tree 12 := .close 21 0x976292818271972182907190219097809270813092767184708480748493809376929781987171909740
private theorem box28422_9_gram36_checked : box28422_9_gram36.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box28422_9_gram36_run (by decide +kernel)

def box28422_9_gram28 : Tree 12 := .split 5 0x97817190978197407120 4 7 (-69358615698396) box28422_9_gram29 box28422_9_gram36
private theorem box28422_9_gram28_checked : box28422_9_gram28.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram28_run box28422_9_gram28_left_eq box28422_9_gram28_right_eq box28422_9_gram29_checked box28422_9_gram36_checked

def box28422_9_gram24 : Tree 12 := .split 0 0x0 0 7 (161441033371359) box28422_9_gram25 box28422_9_gram28
theorem box28422_9_gram24_checked : box28422_9_gram24.checkToFrom row28422Orientation.signs (fun _ => false) box28422_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box28422_9_gram24_run box28422_9_gram24_left_eq box28422_9_gram24_right_eq box28422_9_gram25_checked box28422_9_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
