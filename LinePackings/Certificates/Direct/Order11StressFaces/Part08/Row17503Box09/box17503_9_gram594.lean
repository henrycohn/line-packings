module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram570_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_9_gram594_run0 : Option (Grid 11) := box17503_9_gram594_run0Rows.map Grid.ofRows
private theorem box17503_9_gram594_run0_eq : (box17503_9_gram570_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_9_gram594_run0 := by decide +kernel

private theorem box17503_9_gram594_run : box17503_9_gram570_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_9_gram594_run0 :=
  box17503_9_gram594_run0_eq

private def box17503_9_gram594_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram594_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram594_left : Option (Grid 11) := box17503_9_gram594_leftRows.map Grid.ofRows
private theorem box17503_9_gram594_left_eq : splitChild? row17503Orientation.signs box17503_9_gram594_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram594_left := by decide +kernel

private def box17503_9_gram594_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram594_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram594_right : Option (Grid 11) := box17503_9_gram594_rightRows.map Grid.ofRows
private theorem box17503_9_gram594_right_eq : splitChild? row17503Orientation.signs box17503_9_gram594_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram594_right := by decide +kernel

private def box17503_9_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram594_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1))).map Grid.toRows)
private def box17503_9_gram595_run0 : Option (Grid 11) := box17503_9_gram595_run0Rows.map Grid.ofRows
private theorem box17503_9_gram595_run0_eq : (box17503_9_gram594_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1)) = box17503_9_gram595_run0 := by decide +kernel

private theorem box17503_9_gram595_run : box17503_9_gram594_left.bind (run row17503Orientation.signs 7 0x904191a4a981408182a5a28584a1) = box17503_9_gram595_run0 :=
  box17503_9_gram595_run0_eq

private def box17503_9_gram595_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram595_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram595_left : Option (Grid 11) := box17503_9_gram595_leftRows.map Grid.ofRows
private theorem box17503_9_gram595_left_eq : splitChild? row17503Orientation.signs box17503_9_gram595_run0 0 0 1 8 (76568496231627) false = box17503_9_gram595_left := by decide +kernel

private def box17503_9_gram595_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram595_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram595_right : Option (Grid 11) := box17503_9_gram595_rightRows.map Grid.ofRows
private theorem box17503_9_gram595_right_eq : splitChild? row17503Orientation.signs box17503_9_gram595_run0 0 0 1 8 (76568496231627) true = box17503_9_gram595_right := by decide +kernel

private def box17503_9_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram595_left.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a071218053a891a484a1a981a381708140818031))).map Grid.toRows)
private def box17503_9_gram596_run0 : Option (Grid 11) := box17503_9_gram596_run0Rows.map Grid.ofRows
private theorem box17503_9_gram596_run0_eq : (box17503_9_gram595_left.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a071218053a891a484a1a981a381708140818031)) = box17503_9_gram596_run0 := by decide +kernel

private def box17503_9_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram596_run0.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a0712180))).map Grid.toRows)
private def box17503_9_gram596_run8 : Option (Grid 11) := box17503_9_gram596_run8Rows.map Grid.ofRows
private theorem box17503_9_gram596_run8_eq : (box17503_9_gram596_run0.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a0712180)) = box17503_9_gram596_run8 := by decide +kernel

private def box17503_9_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram596_run8.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980))).map Grid.toRows)
private def box17503_9_gram596_run16 : Option (Grid 11) := box17503_9_gram596_run16Rows.map Grid.ofRows
private theorem box17503_9_gram596_run16_eq : (box17503_9_gram596_run8.bind (run row17503Orientation.signs 8 0x9081218050a891a495a382a35083a253321053a842a19381a321a980)) = box17503_9_gram596_run16 := by decide +kernel

private def box17503_9_gram596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram596_run16.bind (run row17503Orientation.signs 6 0x9081218050a891a495a382a3))).map Grid.toRows)
private def box17503_9_gram596_run24 : Option (Grid 11) := box17503_9_gram596_run24Rows.map Grid.ofRows
private theorem box17503_9_gram596_run24_eq : (box17503_9_gram596_run16.bind (run row17503Orientation.signs 6 0x9081218050a891a495a382a3)) = box17503_9_gram596_run24 := by decide +kernel

private theorem box17503_9_gram596_run : box17503_9_gram595_left.bind (run row17503Orientation.signs 30 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a071218053a891a484a1a981a381708140818031) = box17503_9_gram596_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a071218053a891a484a1a981a381708140818031 box17503_9_gram596_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a0712180 box17503_9_gram596_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9081218050a891a495a382a35083a253321053a842a19381a321a980 box17503_9_gram596_run16_eq (box17503_9_gram596_run24_eq)))

private def box17503_9_gram596_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram596_run24 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram596_left : Option (Grid 11) := box17503_9_gram596_leftRows.map Grid.ofRows
private theorem box17503_9_gram596_left_eq : splitChild? row17503Orientation.signs box17503_9_gram596_run24 0 0 1 10 (185942216481569) false = box17503_9_gram596_left := by decide +kernel

private def box17503_9_gram596_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram596_run24 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram596_right : Option (Grid 11) := box17503_9_gram596_rightRows.map Grid.ofRows
private theorem box17503_9_gram596_right_eq : splitChild? row17503Orientation.signs box17503_9_gram596_run24 0 0 1 10 (185942216481569) true = box17503_9_gram596_right := by decide +kernel

private def box17503_9_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram596_left.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253905284a192a14081a071a321a9803210))).map Grid.toRows)
private def box17503_9_gram597_run0 : Option (Grid 11) := box17503_9_gram597_run0Rows.map Grid.ofRows
private theorem box17503_9_gram597_run0_eq : (box17503_9_gram596_left.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253905284a192a14081a071a321a9803210)) = box17503_9_gram597_run0 := by decide +kernel

private def box17503_9_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run0.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253))).map Grid.toRows)
private def box17503_9_gram597_run8 : Option (Grid 11) := box17503_9_gram597_run8Rows.map Grid.ofRows
private theorem box17503_9_gram597_run8_eq : (box17503_9_gram597_run0.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253)) = box17503_9_gram597_run8 := by decide +kernel

private def box17503_9_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run8.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490))).map Grid.toRows)
private def box17503_9_gram597_run16 : Option (Grid 11) := box17503_9_gram597_run16Rows.map Grid.ofRows
private theorem box17503_9_gram597_run16_eq : (box17503_9_gram597_run8.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490)) = box17503_9_gram597_run16 := by decide +kernel

private def box17503_9_gram597_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run16.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3))).map Grid.toRows)
private def box17503_9_gram597_run24 : Option (Grid 11) := box17503_9_gram597_run24Rows.map Grid.ofRows
private theorem box17503_9_gram597_run24_eq : (box17503_9_gram597_run16.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3)) = box17503_9_gram597_run24 := by decide +kernel

private def box17503_9_gram597_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run24.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490))).map Grid.toRows)
private def box17503_9_gram597_run32 : Option (Grid 11) := box17503_9_gram597_run32Rows.map Grid.ofRows
private theorem box17503_9_gram597_run32_eq : (box17503_9_gram597_run24.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490)) = box17503_9_gram597_run32 := by decide +kernel

private def box17503_9_gram597_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run32.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a4))).map Grid.toRows)
private def box17503_9_gram597_run40 : Option (Grid 11) := box17503_9_gram597_run40Rows.map Grid.ofRows
private theorem box17503_9_gram597_run40_eq : (box17503_9_gram597_run32.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a4)) = box17503_9_gram597_run40 := by decide +kernel

private def box17503_9_gram597_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run40.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081))).map Grid.toRows)
private def box17503_9_gram597_run48 : Option (Grid 11) := box17503_9_gram597_run48Rows.map Grid.ofRows
private theorem box17503_9_gram597_run48_eq : (box17503_9_gram597_run40.bind (run row17503Orientation.signs 8 0xa852a241218082404296648064204081867184904280619487a3905292a190814081)) = box17503_9_gram597_run48 := by decide +kernel

private def box17503_9_gram597_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run48.bind (run row17503Orientation.signs 8 0xa852a2412180824042966480642040818671))).map Grid.toRows)
private def box17503_9_gram597_run56 : Option (Grid 11) := box17503_9_gram597_run56Rows.map Grid.ofRows
private theorem box17503_9_gram597_run56_eq : (box17503_9_gram597_run48.bind (run row17503Orientation.signs 8 0xa852a2412180824042966480642040818671)) = box17503_9_gram597_run56 := by decide +kernel

private def box17503_9_gram597_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram597_run56.bind (run row17503Orientation.signs 1 0xa852))).map Grid.toRows)
private def box17503_9_gram597_run64 : Option (Grid 11) := box17503_9_gram597_run64Rows.map Grid.ofRows
private theorem box17503_9_gram597_run64_eq : (box17503_9_gram597_run56.bind (run row17503Orientation.signs 1 0xa852)) = box17503_9_gram597_run64 := by decide +kernel

private theorem box17503_9_gram597_run : box17503_9_gram596_left.bind (run row17503Orientation.signs 65 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253905284a192a14081a071a321a9803210) = box17503_9_gram597_run64 :=
  run_from_eq row17503Orientation.signs 8 57 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253905284a192a14081a071a321a9803210 box17503_9_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 49 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253 box17503_9_gram597_run8_eq (run_from_eq row17503Orientation.signs 8 41 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490 box17503_9_gram597_run16_eq (run_from_eq row17503Orientation.signs 8 33 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3 box17503_9_gram597_run24_eq (run_from_eq row17503Orientation.signs 8 25 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490 box17503_9_gram597_run32_eq (run_from_eq row17503Orientation.signs 8 17 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a4 box17503_9_gram597_run40_eq (run_from_eq row17503Orientation.signs 8 9 0xa852a241218082404296648064204081867184904280619487a3905292a190814081 box17503_9_gram597_run48_eq (run_from_eq row17503Orientation.signs 8 1 0xa852a2412180824042966480642040818671 box17503_9_gram597_run56_eq (box17503_9_gram597_run64_eq))))))))

def box17503_9_gram597 : Tree 11 := .close 65 0xa852a241218082404296648064204081867184904280619487a3905292a190814081a3218490a980918021806420612091a482a3a253905292a190814081a3218490a980428091802180321053a891a482a3a2539052605292a190814081a3218490a9809180218053a850a891a482a3a253905284a192a14081a071a321a9803210
private theorem box17503_9_gram597_checked : box17503_9_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram596_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram597_run (by decide +kernel)

private def box17503_9_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram596_right.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285619482a3a25387a184a1a041a031a321))).map Grid.toRows)
private def box17503_9_gram598_run0 : Option (Grid 11) := box17503_9_gram598_run0Rows.map Grid.ofRows
private theorem box17503_9_gram598_run0_eq : (box17503_9_gram596_right.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285619482a3a25387a184a1a041a031a321)) = box17503_9_gram598_run0 := by decide +kernel

private def box17503_9_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram598_run0.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285))).map Grid.toRows)
private def box17503_9_gram598_run8 : Option (Grid 11) := box17503_9_gram598_run8Rows.map Grid.ofRows
private theorem box17503_9_gram598_run8_eq : (box17503_9_gram598_run0.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285)) = box17503_9_gram598_run8 := by decide +kernel

private def box17503_9_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram598_run8.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a19781))).map Grid.toRows)
private def box17503_9_gram598_run16 : Option (Grid 11) := box17503_9_gram598_run16Rows.map Grid.ofRows
private theorem box17503_9_gram598_run16_eq : (box17503_9_gram598_run8.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120429691a46194608491a2605292a19781)) = box17503_9_gram598_run16 := by decide +kernel

private def box17503_9_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram598_run16.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120))).map Grid.toRows)
private def box17503_9_gram598_run24 : Option (Grid 11) := box17503_9_gram598_run24Rows.map Grid.ofRows
private theorem box17503_9_gram598_run24_eq : (box17503_9_gram598_run16.bind (run row17503Orientation.signs 8 0x72917281976172616180218082406120)) = box17503_9_gram598_run24 := by decide +kernel

private theorem box17503_9_gram598_run : box17503_9_gram596_right.bind (run row17503Orientation.signs 32 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285619482a3a25387a184a1a041a031a321) = box17503_9_gram598_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285619482a3a25387a184a1a041a031a321 box17503_9_gram598_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285 box17503_9_gram598_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x72917281976172616180218082406120429691a46194608491a2605292a19781 box17503_9_gram598_run16_eq (box17503_9_gram598_run24_eq)))

def box17503_9_gram598 : Tree 11 := .close 32 0x72917281976172616180218082406120429691a46194608491a2605292a1978140818671a980648091a850a886a7a285619482a3a25387a184a1a041a031a321
private theorem box17503_9_gram598_checked : box17503_9_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram596_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram598_run (by decide +kernel)

def box17503_9_gram596 : Tree 11 := .split 30 0x9081218050a891a495a382a35083a253321053a842a19381a321a980218082a3a253908142103210a071218053a891a484a1a981a381708140818031 1 10 (185942216481569) box17503_9_gram597 box17503_9_gram598
private theorem box17503_9_gram596_checked : box17503_9_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram595_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram596_run box17503_9_gram596_left_eq box17503_9_gram596_right_eq box17503_9_gram597_checked box17503_9_gram598_checked

private def box17503_9_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram595_right.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a891a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram599_run0 : Option (Grid 11) := box17503_9_gram599_run0Rows.map Grid.ofRows
private theorem box17503_9_gram599_run0_eq : (box17503_9_gram595_right.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a891a4718387a184a1a981a381a0818031)) = box17503_9_gram599_run0 := by decide +kernel

private def box17503_9_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_run0.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a8))).map Grid.toRows)
private def box17503_9_gram599_run8 : Option (Grid 11) := box17503_9_gram599_run8Rows.map Grid.ofRows
private theorem box17503_9_gram599_run8_eq : (box17503_9_gram599_run0.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a8)) = box17503_9_gram599_run8 := by decide +kernel

private def box17503_9_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_run8.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a3))).map Grid.toRows)
private def box17503_9_gram599_run16 : Option (Grid 11) := box17503_9_gram599_run16Rows.map Grid.ofRows
private theorem box17503_9_gram599_run16_eq : (box17503_9_gram599_run8.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a3)) = box17503_9_gram599_run16 := by decide +kernel

private def box17503_9_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_run16.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a4))).map Grid.toRows)
private def box17503_9_gram599_run24 : Option (Grid 11) := box17503_9_gram599_run24Rows.map Grid.ofRows
private theorem box17503_9_gram599_run24_eq : (box17503_9_gram599_run16.bind (run row17503Orientation.signs 8 0xa2539081321053a8619442a1a3212180421091a4)) = box17503_9_gram599_run24 := by decide +kernel

private def box17503_9_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_run24.bind (run row17503Orientation.signs 2 0xa2539081))).map Grid.toRows)
private def box17503_9_gram599_run32 : Option (Grid 11) := box17503_9_gram599_run32Rows.map Grid.ofRows
private theorem box17503_9_gram599_run32_eq : (box17503_9_gram599_run24.bind (run row17503Orientation.signs 2 0xa2539081)) = box17503_9_gram599_run32 := by decide +kernel

private theorem box17503_9_gram599_run : box17503_9_gram595_right.bind (run row17503Orientation.signs 34 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a891a4718387a184a1a981a381a0818031) = box17503_9_gram599_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a891a4718387a184a1a981a381a0818031 box17503_9_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a8 box17503_9_gram599_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a3 box17503_9_gram599_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa2539081321053a8619442a1a3212180421091a4 box17503_9_gram599_run24_eq (box17503_9_gram599_run32_eq))))

private def box17503_9_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram599_run32 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram599_left : Option (Grid 11) := box17503_9_gram599_leftRows.map Grid.ofRows
private theorem box17503_9_gram599_left_eq : splitChild? row17503Orientation.signs box17503_9_gram599_run32 0 0 1 10 (185942216481569) false = box17503_9_gram599_left := by decide +kernel

private def box17503_9_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram599_run32 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram599_right : Option (Grid 11) := box17503_9_gram599_rightRows.map Grid.ofRows
private theorem box17503_9_gram599_right_eq : splitChild? row17503Orientation.signs box17503_9_gram599_run32 0 0 1 10 (185942216481569) true = box17503_9_gram599_right := by decide +kernel

private def box17503_9_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_left.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a192a140818671a031a3218490a9806120))).map Grid.toRows)
private def box17503_9_gram600_run0 : Option (Grid 11) := box17503_9_gram600_run0Rows.map Grid.ofRows
private theorem box17503_9_gram600_run0_eq : (box17503_9_gram599_left.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a192a140818671a031a3218490a9806120)) = box17503_9_gram600_run0 := by decide +kernel

private def box17503_9_gram600_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram600_run0.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a1))).map Grid.toRows)
private def box17503_9_gram600_run8 : Option (Grid 11) := box17503_9_gram600_run8Rows.map Grid.ofRows
private theorem box17503_9_gram600_run8_eq : (box17503_9_gram600_run0.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a1)) = box17503_9_gram600_run8 := by decide +kernel

private def box17503_9_gram600_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram600_run8.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180))).map Grid.toRows)
private def box17503_9_gram600_run16 : Option (Grid 11) := box17503_9_gram600_run16Rows.map Grid.ofRows
private theorem box17503_9_gram600_run16_eq : (box17503_9_gram600_run8.bind (run row17503Orientation.signs 8 0x82919281918021808240429691a49062605292a14081a941849064809180)) = box17503_9_gram600_run16 := by decide +kernel

private def box17503_9_gram600_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram600_run16.bind (run row17503Orientation.signs 7 0x82919281918021808240429691a4))).map Grid.toRows)
private def box17503_9_gram600_run24 : Option (Grid 11) := box17503_9_gram600_run24Rows.map Grid.ofRows
private theorem box17503_9_gram600_run24_eq : (box17503_9_gram600_run16.bind (run row17503Orientation.signs 7 0x82919281918021808240429691a4)) = box17503_9_gram600_run24 := by decide +kernel

private theorem box17503_9_gram600_run : box17503_9_gram599_left.bind (run row17503Orientation.signs 31 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a192a140818671a031a3218490a9806120) = box17503_9_gram600_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a192a140818671a031a3218490a9806120 box17503_9_gram600_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a1 box17503_9_gram600_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x82919281918021808240429691a49062605292a14081a941849064809180 box17503_9_gram600_run16_eq (box17503_9_gram600_run24_eq)))

def box17503_9_gram600 : Tree 11 := .close 31 0x82919281918021808240429691a49062605292a14081a941849064809180218050a891a4608482a3a253905284a192a140818671a031a3218490a9806120
private theorem box17503_9_gram600_checked : box17503_9_gram600.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram599_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram600_run (by decide +kernel)

private def box17503_9_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram599_right.bind (run row17503Orientation.signs 8 0x906260529081927150a891a46084867387a184a1a9819781a081a031))).map Grid.toRows)
private def box17503_9_gram601_run0 : Option (Grid 11) := box17503_9_gram601_run0Rows.map Grid.ofRows
private theorem box17503_9_gram601_run0_eq : (box17503_9_gram599_right.bind (run row17503Orientation.signs 8 0x906260529081927150a891a46084867387a184a1a9819781a081a031)) = box17503_9_gram601_run0 := by decide +kernel

private def box17503_9_gram601_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram601_run0.bind (run row17503Orientation.signs 6 0x906260529081927150a891a4))).map Grid.toRows)
private def box17503_9_gram601_run8 : Option (Grid 11) := box17503_9_gram601_run8Rows.map Grid.ofRows
private theorem box17503_9_gram601_run8_eq : (box17503_9_gram601_run0.bind (run row17503Orientation.signs 6 0x906260529081927150a891a4)) = box17503_9_gram601_run8 := by decide +kernel

private theorem box17503_9_gram601_run : box17503_9_gram599_right.bind (run row17503Orientation.signs 14 0x906260529081927150a891a46084867387a184a1a9819781a081a031) = box17503_9_gram601_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x906260529081927150a891a46084867387a184a1a9819781a081a031 box17503_9_gram601_run0_eq (box17503_9_gram601_run8_eq)

def box17503_9_gram601 : Tree 11 := .close 14 0x906260529081927150a891a46084867387a184a1a9819781a081a031
private theorem box17503_9_gram601_checked : box17503_9_gram601.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram599_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram601_run (by decide +kernel)

def box17503_9_gram599 : Tree 11 := .split 34 0xa2539081321053a8619442a1a3212180421091a482a3a2536052a980321053a850a895a35083938190814081a371218053a891a891a4718387a184a1a981a381a0818031 1 10 (185942216481569) box17503_9_gram600 box17503_9_gram601
private theorem box17503_9_gram599_checked : box17503_9_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram595_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram599_run box17503_9_gram599_left_eq box17503_9_gram599_right_eq box17503_9_gram600_checked box17503_9_gram601_checked

def box17503_9_gram595 : Tree 11 := .split 7 0x904191a4a981408182a5a28584a1 1 8 (76568496231627) box17503_9_gram596 box17503_9_gram599
private theorem box17503_9_gram595_checked : box17503_9_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram594_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram595_run box17503_9_gram595_left_eq box17503_9_gram595_right_eq box17503_9_gram596_checked box17503_9_gram599_checked

private def box17503_9_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram594_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_9_gram602_run0 : Option (Grid 11) := box17503_9_gram602_run0Rows.map Grid.ofRows
private theorem box17503_9_gram602_run0_eq : (box17503_9_gram594_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_9_gram602_run0 := by decide +kernel

private theorem box17503_9_gram602_run : box17503_9_gram594_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_9_gram602_run0 :=
  box17503_9_gram602_run0_eq

private def box17503_9_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram602_run0 0 0 1 8 (76568496231627) false).map Grid.toRows)
private def box17503_9_gram602_left : Option (Grid 11) := box17503_9_gram602_leftRows.map Grid.ofRows
private theorem box17503_9_gram602_left_eq : splitChild? row17503Orientation.signs box17503_9_gram602_run0 0 0 1 8 (76568496231627) false = box17503_9_gram602_left := by decide +kernel

private def box17503_9_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram602_run0 0 0 1 8 (76568496231627) true).map Grid.toRows)
private def box17503_9_gram602_right : Option (Grid 11) := box17503_9_gram602_rightRows.map Grid.ofRows
private theorem box17503_9_gram602_right_eq : splitChild? row17503Orientation.signs box17503_9_gram602_run0 0 0 1 8 (76568496231627) true = box17503_9_gram602_right := by decide +kernel

private def box17503_9_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram602_left.bind (run row17503Orientation.signs 8 0x904154a091a4a981a0814081a07191a484a1a981708187318031))).map Grid.toRows)
private def box17503_9_gram603_run0 : Option (Grid 11) := box17503_9_gram603_run0Rows.map Grid.ofRows
private theorem box17503_9_gram603_run0_eq : (box17503_9_gram602_left.bind (run row17503Orientation.signs 8 0x904154a091a4a981a0814081a07191a484a1a981708187318031)) = box17503_9_gram603_run0 := by decide +kernel

private def box17503_9_gram603_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram603_run0.bind (run row17503Orientation.signs 5 0x904154a091a4a981a081))).map Grid.toRows)
private def box17503_9_gram603_run8 : Option (Grid 11) := box17503_9_gram603_run8Rows.map Grid.ofRows
private theorem box17503_9_gram603_run8_eq : (box17503_9_gram603_run0.bind (run row17503Orientation.signs 5 0x904154a091a4a981a081)) = box17503_9_gram603_run8 := by decide +kernel

private theorem box17503_9_gram603_run : box17503_9_gram602_left.bind (run row17503Orientation.signs 13 0x904154a091a4a981a0814081a07191a484a1a981708187318031) = box17503_9_gram603_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x904154a091a4a981a0814081a07191a484a1a981708187318031 box17503_9_gram603_run0_eq (box17503_9_gram603_run8_eq)

private def box17503_9_gram603_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram603_run8 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram603_left : Option (Grid 11) := box17503_9_gram603_leftRows.map Grid.ofRows
private theorem box17503_9_gram603_left_eq : splitChild? row17503Orientation.signs box17503_9_gram603_run8 0 0 1 10 (185942216481569) false = box17503_9_gram603_left := by decide +kernel

private def box17503_9_gram603_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram603_run8 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram603_right : Option (Grid 11) := box17503_9_gram603_rightRows.map Grid.ofRows
private theorem box17503_9_gram603_right_eq : splitChild? row17503Orientation.signs box17503_9_gram603_run8 0 0 1 10 (185942216481569) true = box17503_9_gram603_right := by decide +kernel

private def box17503_9_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram603_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a9409076a28591846052408184a082a0a980a25050a840a19781a0819081))).map Grid.toRows)
private def box17503_9_gram604_run0 : Option (Grid 11) := box17503_9_gram604_run0Rows.map Grid.ofRows
private theorem box17503_9_gram604_run0_eq : (box17503_9_gram603_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a9409076a28591846052408184a082a0a980a25050a840a19781a0819081)) = box17503_9_gram604_run0 := by decide +kernel

private def box17503_9_gram604_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram604_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a9409076a28591846052408184a0))).map Grid.toRows)
private def box17503_9_gram604_run8 : Option (Grid 11) := box17503_9_gram604_run8Rows.map Grid.ofRows
private theorem box17503_9_gram604_run8_eq : (box17503_9_gram604_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a09580a9409076a28591846052408184a0)) = box17503_9_gram604_run8 := by decide +kernel

private def box17503_9_gram604_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram604_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0))).map Grid.toRows)
private def box17503_9_gram604_run16 : Option (Grid 11) := box17503_9_gram604_run16Rows.map Grid.ofRows
private theorem box17503_9_gram604_run16_eq : (box17503_9_gram604_run8.bind (run row17503Orientation.signs 5 0x809490a2905292a121a0)) = box17503_9_gram604_run16 := by decide +kernel

private theorem box17503_9_gram604_run : box17503_9_gram603_left.bind (run row17503Orientation.signs 21 0x809490a2905292a121a09580a9409076a28591846052408184a082a0a980a25050a840a19781a0819081) = box17503_9_gram604_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a121a09580a9409076a28591846052408184a082a0a980a25050a840a19781a0819081 box17503_9_gram604_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a121a09580a9409076a28591846052408184a0 box17503_9_gram604_run8_eq (box17503_9_gram604_run16_eq))

def box17503_9_gram604 : Tree 11 := .close 21 0x809490a2905292a121a09580a9409076a28591846052408184a082a0a980a25050a840a19781a0819081
private theorem box17503_9_gram604_checked : box17503_9_gram604.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram603_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram604_run (by decide +kernel)

private def box17503_9_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram603_right.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980a250a31053a850a891a4a341a041a980))).map Grid.toRows)
private def box17503_9_gram605_run0 : Option (Grid 11) := box17503_9_gram605_run0Rows.map Grid.ofRows
private theorem box17503_9_gram605_run0_eq : (box17503_9_gram603_right.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980a250a31053a850a891a4a341a041a980)) = box17503_9_gram605_run0 := by decide +kernel

private def box17503_9_gram605_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram605_run0.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980))).map Grid.toRows)
private def box17503_9_gram605_run8 : Option (Grid 11) := box17503_9_gram605_run8Rows.map Grid.ofRows
private theorem box17503_9_gram605_run8_eq : (box17503_9_gram605_run0.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980)) = box17503_9_gram605_run8 := by decide +kernel

private def box17503_9_gram605_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram605_run8.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a4))).map Grid.toRows)
private def box17503_9_gram605_run16 : Option (Grid 11) := box17503_9_gram605_run16Rows.map Grid.ofRows
private theorem box17503_9_gram605_run16_eq : (box17503_9_gram605_run8.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a4)) = box17503_9_gram605_run16 := by decide +kernel

private def box17503_9_gram605_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram605_run16.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081))).map Grid.toRows)
private def box17503_9_gram605_run24 : Option (Grid 11) := box17503_9_gram605_run24Rows.map Grid.ofRows
private theorem box17503_9_gram605_run24_eq : (box17503_9_gram605_run16.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081)) = box17503_9_gram605_run24 := by decide +kernel

private def box17503_9_gram605_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram605_run24.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a0))).map Grid.toRows)
private def box17503_9_gram605_run32 : Option (Grid 11) := box17503_9_gram605_run32Rows.map Grid.ofRows
private theorem box17503_9_gram605_run32_eq : (box17503_9_gram605_run24.bind (run row17503Orientation.signs 8 0x5042429654a3928164806420431092a1867184a0)) = box17503_9_gram605_run32 := by decide +kernel

private def box17503_9_gram605_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram605_run32.bind (run row17503Orientation.signs 2 0x50424296))).map Grid.toRows)
private def box17503_9_gram605_run40 : Option (Grid 11) := box17503_9_gram605_run40Rows.map Grid.ofRows
private theorem box17503_9_gram605_run40_eq : (box17503_9_gram605_run32.bind (run row17503Orientation.signs 2 0x50424296)) = box17503_9_gram605_run40 := by decide +kernel

private theorem box17503_9_gram605_run : box17503_9_gram603_right.bind (run row17503Orientation.signs 42 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980a250a31053a850a891a4a341a041a980) = box17503_9_gram605_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980a250a31053a850a891a4a341a041a980 box17503_9_gram605_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980 box17503_9_gram605_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a4 box17503_9_gram605_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081 box17503_9_gram605_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x5042429654a3928164806420431092a1867184a0 box17503_9_gram605_run32_eq (box17503_9_gram605_run40_eq)))))

def box17503_9_gram605 : Tree 11 := .close 42 0x5042429654a3928164806420431092a1867184a042a021a0a9806120a28591a461949081408184a082a021a0a9809076a28591a487a3605297819081408184a082a0a980a250a31053a850a891a4a341a041a980
private theorem box17503_9_gram605_checked : box17503_9_gram605.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram603_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram605_run (by decide +kernel)

def box17503_9_gram603 : Tree 11 := .split 13 0x904154a091a4a981a0814081a07191a484a1a981708187318031 1 10 (185942216481569) box17503_9_gram604 box17503_9_gram605
private theorem box17503_9_gram603_checked : box17503_9_gram603.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram602_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram603_run box17503_9_gram603_left_eq box17503_9_gram603_right_eq box17503_9_gram604_checked box17503_9_gram605_checked

private def box17503_9_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram602_right.bind (run row17503Orientation.signs 8 0xa98191a490a4a981408191a484a1a9818031))).map Grid.toRows)
private def box17503_9_gram606_run0 : Option (Grid 11) := box17503_9_gram606_run0Rows.map Grid.ofRows
private theorem box17503_9_gram606_run0_eq : (box17503_9_gram602_right.bind (run row17503Orientation.signs 8 0xa98191a490a4a981408191a484a1a9818031)) = box17503_9_gram606_run0 := by decide +kernel

private def box17503_9_gram606_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram606_run0.bind (run row17503Orientation.signs 1 0xa981))).map Grid.toRows)
private def box17503_9_gram606_run8 : Option (Grid 11) := box17503_9_gram606_run8Rows.map Grid.ofRows
private theorem box17503_9_gram606_run8_eq : (box17503_9_gram606_run0.bind (run row17503Orientation.signs 1 0xa981)) = box17503_9_gram606_run8 := by decide +kernel

private theorem box17503_9_gram606_run : box17503_9_gram602_right.bind (run row17503Orientation.signs 9 0xa98191a490a4a981408191a484a1a9818031) = box17503_9_gram606_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa98191a490a4a981408191a484a1a9818031 box17503_9_gram606_run0_eq (box17503_9_gram606_run8_eq)

private def box17503_9_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram606_run8 0 0 1 10 (185942216481569) false).map Grid.toRows)
private def box17503_9_gram606_left : Option (Grid 11) := box17503_9_gram606_leftRows.map Grid.ofRows
private theorem box17503_9_gram606_left_eq : splitChild? row17503Orientation.signs box17503_9_gram606_run8 0 0 1 10 (185942216481569) false = box17503_9_gram606_left := by decide +kernel

private def box17503_9_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram606_run8 0 0 1 10 (185942216481569) true).map Grid.toRows)
private def box17503_9_gram606_right : Option (Grid 11) := box17503_9_gram606_rightRows.map Grid.ofRows
private theorem box17503_9_gram606_right_eq : splitChild? row17503Orientation.signs box17503_9_gram606_run8 0 0 1 10 (185942216481569) true = box17503_9_gram606_right := by decide +kernel

private def box17503_9_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram606_left.bind (run row17503Orientation.signs 2 0xa081a031))).map Grid.toRows)
private def box17503_9_gram607_run0 : Option (Grid 11) := box17503_9_gram607_run0Rows.map Grid.ofRows
private theorem box17503_9_gram607_run0_eq : (box17503_9_gram606_left.bind (run row17503Orientation.signs 2 0xa081a031)) = box17503_9_gram607_run0 := by decide +kernel

private theorem box17503_9_gram607_run : box17503_9_gram606_left.bind (run row17503Orientation.signs 2 0xa081a031) = box17503_9_gram607_run0 :=
  box17503_9_gram607_run0_eq

private def box17503_9_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram607_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram607_left : Option (Grid 11) := box17503_9_gram607_leftRows.map Grid.ofRows
private theorem box17503_9_gram607_left_eq : splitChild? row17503Orientation.signs box17503_9_gram607_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram607_left := by decide +kernel

private def box17503_9_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram607_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram607_right : Option (Grid 11) := box17503_9_gram607_rightRows.map Grid.ofRows
private theorem box17503_9_gram607_right_eq : splitChild? row17503Orientation.signs box17503_9_gram607_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram607_right := by decide +kernel

private def box17503_9_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram607_left.bind (run row17503Orientation.signs 8 0x61946480612091a4a98060529081408153a891a850a886a782a587a184a1a381))).map Grid.toRows)
private def box17503_9_gram608_run0 : Option (Grid 11) := box17503_9_gram608_run0Rows.map Grid.ofRows
private theorem box17503_9_gram608_run0_eq : (box17503_9_gram607_left.bind (run row17503Orientation.signs 8 0x61946480612091a4a98060529081408153a891a850a886a782a587a184a1a381)) = box17503_9_gram608_run0 := by decide +kernel

private def box17503_9_gram608_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram608_run0.bind (run row17503Orientation.signs 8 0x61946480612091a4a980605290814081))).map Grid.toRows)
private def box17503_9_gram608_run8 : Option (Grid 11) := box17503_9_gram608_run8Rows.map Grid.ofRows
private theorem box17503_9_gram608_run8_eq : (box17503_9_gram608_run0.bind (run row17503Orientation.signs 8 0x61946480612091a4a980605290814081)) = box17503_9_gram608_run8 := by decide +kernel

private theorem box17503_9_gram608_run : box17503_9_gram607_left.bind (run row17503Orientation.signs 16 0x61946480612091a4a98060529081408153a891a850a886a782a587a184a1a381) = box17503_9_gram608_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x61946480612091a4a98060529081408153a891a850a886a782a587a184a1a381 box17503_9_gram608_run0_eq (box17503_9_gram608_run8_eq)

private def box17503_9_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram608_run8 0 0 1 8 (88763285067495) false).map Grid.toRows)
private def box17503_9_gram608_left : Option (Grid 11) := box17503_9_gram608_leftRows.map Grid.ofRows
private theorem box17503_9_gram608_left_eq : splitChild? row17503Orientation.signs box17503_9_gram608_run8 0 0 1 8 (88763285067495) false = box17503_9_gram608_left := by decide +kernel

private def box17503_9_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram608_run8 0 0 1 8 (88763285067495) true).map Grid.toRows)
private def box17503_9_gram608_right : Option (Grid 11) := box17503_9_gram608_rightRows.map Grid.ofRows
private theorem box17503_9_gram608_right_eq : splitChild? row17503Orientation.signs box17503_9_gram608_run8 0 0 1 8 (88763285067495) true = box17503_9_gram608_right := by decide +kernel

private def box17503_9_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram608_left.bind (run row17503Orientation.signs 8 0x906260529271923132a02180a250652050a8608484a19781a3819381a0819081408186718031))).map Grid.toRows)
private def box17503_9_gram609_run0 : Option (Grid 11) := box17503_9_gram609_run0Rows.map Grid.ofRows
private theorem box17503_9_gram609_run0_eq : (box17503_9_gram608_left.bind (run row17503Orientation.signs 8 0x906260529271923132a02180a250652050a8608484a19781a3819381a0819081408186718031)) = box17503_9_gram609_run0 := by decide +kernel

private def box17503_9_gram609_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram609_run0.bind (run row17503Orientation.signs 8 0x906260529271923132a02180a250652050a8608484a1))).map Grid.toRows)
private def box17503_9_gram609_run8 : Option (Grid 11) := box17503_9_gram609_run8Rows.map Grid.ofRows
private theorem box17503_9_gram609_run8_eq : (box17503_9_gram609_run0.bind (run row17503Orientation.signs 8 0x906260529271923132a02180a250652050a8608484a1)) = box17503_9_gram609_run8 := by decide +kernel

private def box17503_9_gram609_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram609_run8.bind (run row17503Orientation.signs 3 0x906260529271))).map Grid.toRows)
private def box17503_9_gram609_run16 : Option (Grid 11) := box17503_9_gram609_run16Rows.map Grid.ofRows
private theorem box17503_9_gram609_run16_eq : (box17503_9_gram609_run8.bind (run row17503Orientation.signs 3 0x906260529271)) = box17503_9_gram609_run16 := by decide +kernel

private theorem box17503_9_gram609_run : box17503_9_gram608_left.bind (run row17503Orientation.signs 19 0x906260529271923132a02180a250652050a8608484a19781a3819381a0819081408186718031) = box17503_9_gram609_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x906260529271923132a02180a250652050a8608484a19781a3819381a0819081408186718031 box17503_9_gram609_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x906260529271923132a02180a250652050a8608484a1 box17503_9_gram609_run8_eq (box17503_9_gram609_run16_eq))

def box17503_9_gram609 : Tree 11 := .close 19 0x906260529271923132a02180a250652050a8608484a19781a3819381a0819081408186718031
private theorem box17503_9_gram609_checked : box17503_9_gram609.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram608_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram609_run (by decide +kernel)

private def box17503_9_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram608_right.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a184a1a98197819381a081408186718031))).map Grid.toRows)
private def box17503_9_gram610_run0 : Option (Grid 11) := box17503_9_gram610_run0Rows.map Grid.ofRows
private theorem box17503_9_gram610_run0_eq : (box17503_9_gram608_right.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a184a1a98197819381a081408186718031)) = box17503_9_gram610_run0 := by decide +kernel

private def box17503_9_gram610_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram610_run0.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a1))).map Grid.toRows)
private def box17503_9_gram610_run8 : Option (Grid 11) := box17503_9_gram610_run8Rows.map Grid.ofRows
private theorem box17503_9_gram610_run8_eq : (box17503_9_gram610_run0.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a1)) = box17503_9_gram610_run8 := by decide +kernel

private def box17503_9_gram610_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram610_run8.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520))).map Grid.toRows)
private def box17503_9_gram610_run16 : Option (Grid 11) := box17503_9_gram610_run16Rows.map Grid.ofRows
private theorem box17503_9_gram610_run16_eq : (box17503_9_gram610_run8.bind (run row17503Orientation.signs 8 0x9062605292819081608186719271923182a02180a25021506520)) = box17503_9_gram610_run16 := by decide +kernel

private def box17503_9_gram610_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram610_run16.bind (run row17503Orientation.signs 5 0x90626052928190816081))).map Grid.toRows)
private def box17503_9_gram610_run24 : Option (Grid 11) := box17503_9_gram610_run24Rows.map Grid.ofRows
private theorem box17503_9_gram610_run24_eq : (box17503_9_gram610_run16.bind (run row17503Orientation.signs 5 0x90626052928190816081)) = box17503_9_gram610_run24 := by decide +kernel

private theorem box17503_9_gram610_run : box17503_9_gram608_right.bind (run row17503Orientation.signs 29 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a184a1a98197819381a081408186718031) = box17503_9_gram610_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a184a1a98197819381a081408186718031 box17503_9_gram610_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a1 box17503_9_gram610_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292819081608186719271923182a02180a25021506520 box17503_9_gram610_run16_eq (box17503_9_gram610_run24_eq)))

def box17503_9_gram610 : Tree 11 := .close 29 0x9062605292819081608186719271923182a02180a25021506520612050a8519891a4608495a3718387a184a1a98197819381a081408186718031
private theorem box17503_9_gram610_checked : box17503_9_gram610.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram608_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram610_run (by decide +kernel)

def box17503_9_gram608 : Tree 11 := .split 16 0x61946480612091a4a98060529081408153a891a850a886a782a587a184a1a381 1 8 (88763285067495) box17503_9_gram609 box17503_9_gram610
private theorem box17503_9_gram608_checked : box17503_9_gram608.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram607_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram608_run box17503_9_gram608_left_eq box17503_9_gram608_right_eq box17503_9_gram609_checked box17503_9_gram610_checked

private def box17503_9_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram607_right.bind (run row17503Orientation.signs 8 0x21a03210a28591a484a082a021a0a980a28560529081408182a0a25050a891a484a1a081))).map Grid.toRows)
private def box17503_9_gram611_run0 : Option (Grid 11) := box17503_9_gram611_run0Rows.map Grid.ofRows
private theorem box17503_9_gram611_run0_eq : (box17503_9_gram607_right.bind (run row17503Orientation.signs 8 0x21a03210a28591a484a082a021a0a980a28560529081408182a0a25050a891a484a1a081)) = box17503_9_gram611_run0 := by decide +kernel

private def box17503_9_gram611_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram611_run0.bind (run row17503Orientation.signs 8 0x21a03210a28591a484a082a021a0a980a2856052))).map Grid.toRows)
private def box17503_9_gram611_run8 : Option (Grid 11) := box17503_9_gram611_run8Rows.map Grid.ofRows
private theorem box17503_9_gram611_run8_eq : (box17503_9_gram611_run0.bind (run row17503Orientation.signs 8 0x21a03210a28591a484a082a021a0a980a2856052)) = box17503_9_gram611_run8 := by decide +kernel

private def box17503_9_gram611_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram611_run8.bind (run row17503Orientation.signs 2 0x21a03210))).map Grid.toRows)
private def box17503_9_gram611_run16 : Option (Grid 11) := box17503_9_gram611_run16Rows.map Grid.ofRows
private theorem box17503_9_gram611_run16_eq : (box17503_9_gram611_run8.bind (run row17503Orientation.signs 2 0x21a03210)) = box17503_9_gram611_run16 := by decide +kernel

private theorem box17503_9_gram611_run : box17503_9_gram607_right.bind (run row17503Orientation.signs 18 0x21a03210a28591a484a082a021a0a980a28560529081408182a0a25050a891a484a1a081) = box17503_9_gram611_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x21a03210a28591a484a082a021a0a980a28560529081408182a0a25050a891a484a1a081 box17503_9_gram611_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x21a03210a28591a484a082a021a0a980a2856052 box17503_9_gram611_run8_eq (box17503_9_gram611_run16_eq))

private def box17503_9_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram611_run16 0 0 1 8 (88763285067495) false).map Grid.toRows)
private def box17503_9_gram611_left : Option (Grid 11) := box17503_9_gram611_leftRows.map Grid.ofRows
private theorem box17503_9_gram611_left_eq : splitChild? row17503Orientation.signs box17503_9_gram611_run16 0 0 1 8 (88763285067495) false = box17503_9_gram611_left := by decide +kernel

private def box17503_9_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram611_run16 0 0 1 8 (88763285067495) true).map Grid.toRows)
private def box17503_9_gram611_right : Option (Grid 11) := box17503_9_gram611_rightRows.map Grid.ofRows
private theorem box17503_9_gram611_right_eq : splitChild? row17503Orientation.signs box17503_9_gram611_run16 0 0 1 8 (88763285067495) true = box17503_9_gram611_right := by decide +kernel

private def box17503_9_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram611_left.bind (run row17503Orientation.signs 8 0x90a290529281908182a021a0a9809580918492a384a1a3819381a0819081))).map Grid.toRows)
private def box17503_9_gram612_run0 : Option (Grid 11) := box17503_9_gram612_run0Rows.map Grid.ofRows
private theorem box17503_9_gram612_run0_eq : (box17503_9_gram611_left.bind (run row17503Orientation.signs 8 0x90a290529281908182a021a0a9809580918492a384a1a3819381a0819081)) = box17503_9_gram612_run0 := by decide +kernel

private def box17503_9_gram612_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram612_run0.bind (run row17503Orientation.signs 7 0x90a290529281908182a021a0a980))).map Grid.toRows)
private def box17503_9_gram612_run8 : Option (Grid 11) := box17503_9_gram612_run8Rows.map Grid.ofRows
private theorem box17503_9_gram612_run8_eq : (box17503_9_gram612_run0.bind (run row17503Orientation.signs 7 0x90a290529281908182a021a0a980)) = box17503_9_gram612_run8 := by decide +kernel

private theorem box17503_9_gram612_run : box17503_9_gram611_left.bind (run row17503Orientation.signs 15 0x90a290529281908182a021a0a9809580918492a384a1a3819381a0819081) = box17503_9_gram612_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a290529281908182a021a0a9809580918492a384a1a3819381a0819081 box17503_9_gram612_run0_eq (box17503_9_gram612_run8_eq)

def box17503_9_gram612 : Tree 11 := .close 15 0x90a290529281908182a021a0a9809580918492a384a1a3819381a0819081
private theorem box17503_9_gram612_checked : box17503_9_gram612.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram611_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram612_run (by decide +kernel)

private def box17503_9_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram611_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92091a492a3a94391a2906292a1a981a38193814381a08190818031))).map Grid.toRows)
private def box17503_9_gram613_run0 : Option (Grid 11) := box17503_9_gram613_run0Rows.map Grid.ofRows
private theorem box17503_9_gram613_run0_eq : (box17503_9_gram611_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92091a492a3a94391a2906292a1a981a38193814381a08190818031)) = box17503_9_gram613_run0 := by decide +kernel

private def box17503_9_gram613_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram613_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92091a492a3a94391a29062))).map Grid.toRows)
private def box17503_9_gram613_run8 : Option (Grid 11) := box17503_9_gram613_run8Rows.map Grid.ofRows
private theorem box17503_9_gram613_run8_eq : (box17503_9_gram613_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a19081a98095802180a92091a492a3a94391a29062)) = box17503_9_gram613_run8 := by decide +kernel

private def box17503_9_gram613_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram613_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a19081a980))).map Grid.toRows)
private def box17503_9_gram613_run16 : Option (Grid 11) := box17503_9_gram613_run16Rows.map Grid.ofRows
private theorem box17503_9_gram613_run16_eq : (box17503_9_gram613_run8.bind (run row17503Orientation.signs 6 0x90a2a092905292a19081a980)) = box17503_9_gram613_run16 := by decide +kernel

private theorem box17503_9_gram613_run : box17503_9_gram611_right.bind (run row17503Orientation.signs 22 0x90a2a092905292a19081a98095802180a92091a492a3a94391a2906292a1a981a38193814381a08190818031) = box17503_9_gram613_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90a2a092905292a19081a98095802180a92091a492a3a94391a2906292a1a981a38193814381a08190818031 box17503_9_gram613_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092905292a19081a98095802180a92091a492a3a94391a29062 box17503_9_gram613_run8_eq (box17503_9_gram613_run16_eq))

def box17503_9_gram613 : Tree 11 := .close 22 0x90a2a092905292a19081a98095802180a92091a492a3a94391a2906292a1a981a38193814381a08190818031
private theorem box17503_9_gram613_checked : box17503_9_gram613.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram611_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram613_run (by decide +kernel)

def box17503_9_gram611 : Tree 11 := .split 18 0x21a03210a28591a484a082a021a0a980a28560529081408182a0a25050a891a484a1a081 1 8 (88763285067495) box17503_9_gram612 box17503_9_gram613
private theorem box17503_9_gram611_checked : box17503_9_gram611.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram607_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram611_run box17503_9_gram611_left_eq box17503_9_gram611_right_eq box17503_9_gram612_checked box17503_9_gram613_checked

def box17503_9_gram607 : Tree 11 := .split 2 0xa081a031 8 10 (-110497207829158) box17503_9_gram608 box17503_9_gram611
private theorem box17503_9_gram607_checked : box17503_9_gram607.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram606_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram607_run box17503_9_gram607_left_eq box17503_9_gram607_right_eq box17503_9_gram608_checked box17503_9_gram611_checked

private def box17503_9_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram606_right.bind (run row17503Orientation.signs 8 0x91a4a98053a8605254a143819081a37150a886a791a451a487a184a1a041a031))).map Grid.toRows)
private def box17503_9_gram614_run0 : Option (Grid 11) := box17503_9_gram614_run0Rows.map Grid.ofRows
private theorem box17503_9_gram614_run0_eq : (box17503_9_gram606_right.bind (run row17503Orientation.signs 8 0x91a4a98053a8605254a143819081a37150a886a791a451a487a184a1a041a031)) = box17503_9_gram614_run0 := by decide +kernel

private def box17503_9_gram614_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram614_run0.bind (run row17503Orientation.signs 8 0x91a4a98053a8605254a143819081a371))).map Grid.toRows)
private def box17503_9_gram614_run8 : Option (Grid 11) := box17503_9_gram614_run8Rows.map Grid.ofRows
private theorem box17503_9_gram614_run8_eq : (box17503_9_gram614_run0.bind (run row17503Orientation.signs 8 0x91a4a98053a8605254a143819081a371)) = box17503_9_gram614_run8 := by decide +kernel

private theorem box17503_9_gram614_run : box17503_9_gram606_right.bind (run row17503Orientation.signs 16 0x91a4a98053a8605254a143819081a37150a886a791a451a487a184a1a041a031) = box17503_9_gram614_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x91a4a98053a8605254a143819081a37150a886a791a451a487a184a1a041a031 box17503_9_gram614_run0_eq (box17503_9_gram614_run8_eq)

private def box17503_9_gram614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram614_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram614_left : Option (Grid 11) := box17503_9_gram614_leftRows.map Grid.ofRows
private theorem box17503_9_gram614_left_eq : splitChild? row17503Orientation.signs box17503_9_gram614_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram614_left := by decide +kernel

private def box17503_9_gram614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram614_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram614_right : Option (Grid 11) := box17503_9_gram614_rightRows.map Grid.ofRows
private theorem box17503_9_gram614_right_eq : splitChild? row17503Orientation.signs box17503_9_gram614_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram614_right := by decide +kernel

private def box17503_9_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram614_left.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a28591a4718387a184a1a981a38190814081))).map Grid.toRows)
private def box17503_9_gram615_run0 : Option (Grid 11) := box17503_9_gram615_run0Rows.map Grid.ofRows
private theorem box17503_9_gram615_run0_eq : (box17503_9_gram614_left.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a28591a4718387a184a1a981a38190814081)) = box17503_9_gram615_run0 := by decide +kernel

private def box17503_9_gram615_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram615_run0.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a285))).map Grid.toRows)
private def box17503_9_gram615_run8 : Option (Grid 11) := box17503_9_gram615_run8Rows.map Grid.ofRows
private theorem box17503_9_gram615_run8_eq : (box17503_9_gram615_run0.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a285)) = box17503_9_gram615_run8 := by decide +kernel

private def box17503_9_gram615_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram615_run8.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081))).map Grid.toRows)
private def box17503_9_gram615_run16 : Option (Grid 11) := box17503_9_gram615_run16Rows.map Grid.ofRows
private theorem box17503_9_gram615_run16_eq : (box17503_9_gram615_run8.bind (run row17503Orientation.signs 8 0x5420429654a392a3a253a981938143814081)) = box17503_9_gram615_run16 := by decide +kernel

private def box17503_9_gram615_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram615_run16.bind (run row17503Orientation.signs 1 0x5420))).map Grid.toRows)
private def box17503_9_gram615_run24 : Option (Grid 11) := box17503_9_gram615_run24Rows.map Grid.ofRows
private theorem box17503_9_gram615_run24_eq : (box17503_9_gram615_run16.bind (run row17503Orientation.signs 1 0x5420)) = box17503_9_gram615_run24 := by decide +kernel

private theorem box17503_9_gram615_run : box17503_9_gram614_left.bind (run row17503Orientation.signs 25 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a28591a4718387a184a1a981a38190814081) = box17503_9_gram615_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a28591a4718387a184a1a981a38190814081 box17503_9_gram615_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a285 box17503_9_gram615_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x5420429654a392a3a253a981938143814081 box17503_9_gram615_run16_eq (box17503_9_gram615_run24_eq)))

def box17503_9_gram615 : Tree 11 := .close 25 0x5420429654a392a3a253a981938143814081a3718490648053a891a850a886a7a28591a4718387a184a1a981a38190814081
private theorem box17503_9_gram615_checked : box17503_9_gram615.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram614_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram615_run (by decide +kernel)

private def box17503_9_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram614_right.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a751a4608454a384a1a381908140816480))).map Grid.toRows)
private def box17503_9_gram616_run0 : Option (Grid 11) := box17503_9_gram616_run0Rows.map Grid.ofRows
private theorem box17503_9_gram616_run0_eq : (box17503_9_gram614_right.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a751a4608454a384a1a381908140816480)) = box17503_9_gram616_run0 := by decide +kernel

private def box17503_9_gram616_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram616_run0.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a7))).map Grid.toRows)
private def box17503_9_gram616_run8 : Option (Grid 11) := box17503_9_gram616_run8Rows.map Grid.ofRows
private theorem box17503_9_gram616_run8_eq : (box17503_9_gram616_run0.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a7)) = box17503_9_gram616_run8 := by decide +kernel

private def box17503_9_gram616_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram616_run8.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980))).map Grid.toRows)
private def box17503_9_gram616_run16 : Option (Grid 11) := box17503_9_gram616_run16Rows.map Grid.ofRows
private theorem box17503_9_gram616_run16_eq : (box17503_9_gram616_run8.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980)) = box17503_9_gram616_run16 := by decide +kernel

private def box17503_9_gram616_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram616_run16.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a06480))).map Grid.toRows)
private def box17503_9_gram616_run24 : Option (Grid 11) := box17503_9_gram616_run24Rows.map Grid.ofRows
private theorem box17503_9_gram616_run24_eq : (box17503_9_gram616_run16.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a06480)) = box17503_9_gram616_run24 := by decide +kernel

private def box17503_9_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram616_run24.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a253))).map Grid.toRows)
private def box17503_9_gram616_run32 : Option (Grid 11) := box17503_9_gram616_run32Rows.map Grid.ofRows
private theorem box17503_9_gram616_run32_eq : (box17503_9_gram616_run24.bind (run row17503Orientation.signs 8 0xa420a2104296a285a08521a492a382a342a3a253)) = box17503_9_gram616_run32 := by decide +kernel

private def box17503_9_gram616_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram616_run32.bind (run row17503Orientation.signs 2 0xa420a210))).map Grid.toRows)
private def box17503_9_gram616_run40 : Option (Grid 11) := box17503_9_gram616_run40Rows.map Grid.ofRows
private theorem box17503_9_gram616_run40_eq : (box17503_9_gram616_run32.bind (run row17503Orientation.signs 2 0xa420a210)) = box17503_9_gram616_run40 := by decide +kernel

private theorem box17503_9_gram616_run : box17503_9_gram614_right.bind (run row17503Orientation.signs 42 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a751a4608454a384a1a381908140816480) = box17503_9_gram616_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a751a4608454a384a1a381908140816480 box17503_9_gram616_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a7 box17503_9_gram616_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980 box17503_9_gram616_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a06480 box17503_9_gram616_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa420a2104296a285a08521a492a382a342a3a253 box17503_9_gram616_run32_eq (box17503_9_gram616_run40_eq)))))

def box17503_9_gram616 : Tree 11 := .close 42 0xa420a2104296a285a08521a492a382a342a3a25350423240429692a3a253938142a064803210a28591a454a36052408182a0a980a2502150652053a891a851a850a886a751a4608454a384a1a381908140816480
private theorem box17503_9_gram616_checked : box17503_9_gram616.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram614_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram616_run (by decide +kernel)

def box17503_9_gram614 : Tree 11 := .split 16 0x91a4a98053a8605254a143819081a37150a886a791a451a487a184a1a041a031 8 10 (-110497207829158) box17503_9_gram615 box17503_9_gram616
private theorem box17503_9_gram614_checked : box17503_9_gram614.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram606_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram614_run box17503_9_gram614_left_eq box17503_9_gram614_right_eq box17503_9_gram615_checked box17503_9_gram616_checked

def box17503_9_gram606 : Tree 11 := .split 9 0xa98191a490a4a981408191a484a1a9818031 1 10 (185942216481569) box17503_9_gram607 box17503_9_gram614
private theorem box17503_9_gram606_checked : box17503_9_gram606.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram602_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram606_run box17503_9_gram606_left_eq box17503_9_gram606_right_eq box17503_9_gram607_checked box17503_9_gram614_checked

def box17503_9_gram602 : Tree 11 := .split 1 0x91a4 1 8 (76568496231627) box17503_9_gram603 box17503_9_gram606
private theorem box17503_9_gram602_checked : box17503_9_gram602.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram594_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram602_run box17503_9_gram602_left_eq box17503_9_gram602_right_eq box17503_9_gram603_checked box17503_9_gram606_checked

def box17503_9_gram594 : Tree 11 := .split 2 0xa041a031 8 10 (-123071375937893) box17503_9_gram595 box17503_9_gram602
theorem box17503_9_gram594_checked : box17503_9_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram594_run box17503_9_gram594_left_eq box17503_9_gram594_right_eq box17503_9_gram595_checked box17503_9_gram602_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
