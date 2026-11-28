module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram99_run : box36647_2_gram65_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram65_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram65_right

private def box36647_2_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram65_right 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram99_left : Option (Grid 11) := box36647_2_gram99_leftRows.map Grid.ofRows
private theorem box36647_2_gram99_left_eq : splitChild? row36647Orientation.signs box36647_2_gram65_right 0 0 4 6 (-143861397634744) false = box36647_2_gram99_left := by decide +kernel

private def box36647_2_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram65_right 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram99_right : Option (Grid 11) := box36647_2_gram99_rightRows.map Grid.ofRows
private theorem box36647_2_gram99_right_eq : splitChild? row36647Orientation.signs box36647_2_gram65_right 0 0 4 6 (-143861397634744) true = box36647_2_gram99_right := by decide +kernel

private def box36647_2_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram99_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_2_gram100_run0 : Option (Grid 11) := box36647_2_gram100_run0Rows.map Grid.ofRows
private theorem box36647_2_gram100_run0_eq : (box36647_2_gram99_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_2_gram100_run0 := by decide +kernel

private theorem box36647_2_gram100_run : box36647_2_gram99_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_2_gram100_run0 :=
  box36647_2_gram100_run0_eq

private def box36647_2_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_run0 0 0 4 5 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram100_left : Option (Grid 11) := box36647_2_gram100_leftRows.map Grid.ofRows
private theorem box36647_2_gram100_left_eq : splitChild? row36647Orientation.signs box36647_2_gram100_run0 0 0 4 5 (66392500394353) false = box36647_2_gram100_left := by decide +kernel

private def box36647_2_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_run0 0 0 4 5 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram100_right : Option (Grid 11) := box36647_2_gram100_rightRows.map Grid.ofRows
private theorem box36647_2_gram100_right_eq : splitChild? row36647Orientation.signs box36647_2_gram100_run0 0 0 4 5 (66392500394353) true = box36647_2_gram100_right := by decide +kernel

private theorem box36647_2_gram101_run : box36647_2_gram100_left.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram100_left :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram100_left

private def box36647_2_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_left 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram101_left : Option (Grid 11) := box36647_2_gram101_leftRows.map Grid.ofRows
private theorem box36647_2_gram101_left_eq : splitChild? row36647Orientation.signs box36647_2_gram100_left 0 0 4 6 (-169684363381541) false = box36647_2_gram101_left := by decide +kernel

private def box36647_2_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_left 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram101_right : Option (Grid 11) := box36647_2_gram101_rightRows.map Grid.ofRows
private theorem box36647_2_gram101_right_eq : splitChild? row36647Orientation.signs box36647_2_gram100_left 0 0 4 6 (-169684363381541) true = box36647_2_gram101_right := by decide +kernel

private def box36647_2_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram101_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_2_gram102_run0 : Option (Grid 11) := box36647_2_gram102_run0Rows.map Grid.ofRows
private theorem box36647_2_gram102_run0_eq : (box36647_2_gram101_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_2_gram102_run0 := by decide +kernel

private theorem box36647_2_gram102_run : box36647_2_gram101_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_2_gram102_run0 :=
  box36647_2_gram102_run0_eq

private def box36647_2_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram102_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram102_left : Option (Grid 11) := box36647_2_gram102_leftRows.map Grid.ofRows
private theorem box36647_2_gram102_left_eq : splitChild? row36647Orientation.signs box36647_2_gram102_run0 0 0 5 6 (118038431887946) false = box36647_2_gram102_left := by decide +kernel

private def box36647_2_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram102_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram102_right : Option (Grid 11) := box36647_2_gram102_rightRows.map Grid.ofRows
private theorem box36647_2_gram102_right_eq : splitChild? row36647Orientation.signs box36647_2_gram102_run0 0 0 5 6 (118038431887946) true = box36647_2_gram102_right := by decide +kernel

private def box36647_2_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram102_left.bind (run row36647Orientation.signs 8 0x2154425121a66194915442a6a465a2659564))).map Grid.toRows)
private def box36647_2_gram103_run0 : Option (Grid 11) := box36647_2_gram103_run0Rows.map Grid.ofRows
private theorem box36647_2_gram103_run0_eq : (box36647_2_gram102_left.bind (run row36647Orientation.signs 8 0x2154425121a66194915442a6a465a2659564)) = box36647_2_gram103_run0 := by decide +kernel

private def box36647_2_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram103_run0.bind (run row36647Orientation.signs 1 0x2154))).map Grid.toRows)
private def box36647_2_gram103_run8 : Option (Grid 11) := box36647_2_gram103_run8Rows.map Grid.ofRows
private theorem box36647_2_gram103_run8_eq : (box36647_2_gram103_run0.bind (run row36647Orientation.signs 1 0x2154)) = box36647_2_gram103_run8 := by decide +kernel

private theorem box36647_2_gram103_run : box36647_2_gram102_left.bind (run row36647Orientation.signs 9 0x2154425121a66194915442a6a465a2659564) = box36647_2_gram103_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x2154425121a66194915442a6a465a2659564 box36647_2_gram103_run0_eq (box36647_2_gram103_run8_eq)

private def box36647_2_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram103_run8 0 0 4 5 (53481017520955) false).map Grid.toRows)
private def box36647_2_gram103_left : Option (Grid 11) := box36647_2_gram103_leftRows.map Grid.ofRows
private theorem box36647_2_gram103_left_eq : splitChild? row36647Orientation.signs box36647_2_gram103_run8 0 0 4 5 (53481017520955) false = box36647_2_gram103_left := by decide +kernel

private def box36647_2_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram103_run8 0 0 4 5 (53481017520955) true).map Grid.toRows)
private def box36647_2_gram103_right : Option (Grid 11) := box36647_2_gram103_rightRows.map Grid.ofRows
private theorem box36647_2_gram103_right_eq : splitChild? row36647Orientation.signs box36647_2_gram103_run8 0 0 4 5 (53481017520955) true = box36647_2_gram103_right := by decide +kernel

private def box36647_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram103_left.bind (run row36647Orientation.signs 5 0x65416154615265424251))).map Grid.toRows)
private def box36647_2_gram104_run0 : Option (Grid 11) := box36647_2_gram104_run0Rows.map Grid.ofRows
private theorem box36647_2_gram104_run0_eq : (box36647_2_gram103_left.bind (run row36647Orientation.signs 5 0x65416154615265424251)) = box36647_2_gram104_run0 := by decide +kernel

private theorem box36647_2_gram104_run : box36647_2_gram103_left.bind (run row36647Orientation.signs 5 0x65416154615265424251) = box36647_2_gram104_run0 :=
  box36647_2_gram104_run0_eq

def box36647_2_gram104 : Tree 11 := .close 5 0x65416154615265424251
private theorem box36647_2_gram104_checked : box36647_2_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram103_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram104_run (by decide +kernel)

private def box36647_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram103_right.bind (run row36647Orientation.signs 5 0x54616154615265424251))).map Grid.toRows)
private def box36647_2_gram105_run0 : Option (Grid 11) := box36647_2_gram105_run0Rows.map Grid.ofRows
private theorem box36647_2_gram105_run0_eq : (box36647_2_gram103_right.bind (run row36647Orientation.signs 5 0x54616154615265424251)) = box36647_2_gram105_run0 := by decide +kernel

private theorem box36647_2_gram105_run : box36647_2_gram103_right.bind (run row36647Orientation.signs 5 0x54616154615265424251) = box36647_2_gram105_run0 :=
  box36647_2_gram105_run0_eq

def box36647_2_gram105 : Tree 11 := .close 5 0x54616154615265424251
private theorem box36647_2_gram105_checked : box36647_2_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram103_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram105_run (by decide +kernel)

def box36647_2_gram103 : Tree 11 := .split 9 0x2154425121a66194915442a6a465a2659564 4 5 (53481017520955) box36647_2_gram104 box36647_2_gram105
private theorem box36647_2_gram103_checked : box36647_2_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram102_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram103_run box36647_2_gram103_left_eq box36647_2_gram103_right_eq box36647_2_gram104_checked box36647_2_gram105_checked

private theorem box36647_2_gram106_run : box36647_2_gram102_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram102_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram102_right

private def box36647_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram102_right 0 0 5 6 (130949914761344) false).map Grid.toRows)
private def box36647_2_gram106_left : Option (Grid 11) := box36647_2_gram106_leftRows.map Grid.ofRows
private theorem box36647_2_gram106_left_eq : splitChild? row36647Orientation.signs box36647_2_gram102_right 0 0 5 6 (130949914761344) false = box36647_2_gram106_left := by decide +kernel

private def box36647_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram102_right 0 0 5 6 (130949914761344) true).map Grid.toRows)
private def box36647_2_gram106_right : Option (Grid 11) := box36647_2_gram106_rightRows.map Grid.ofRows
private theorem box36647_2_gram106_right_eq : splitChild? row36647Orientation.signs box36647_2_gram102_right 0 0 5 6 (130949914761344) true = box36647_2_gram106_right := by decide +kernel

private def box36647_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram106_left.bind (run row36647Orientation.signs 3 0x42a6a2659564))).map Grid.toRows)
private def box36647_2_gram107_run0 : Option (Grid 11) := box36647_2_gram107_run0Rows.map Grid.ofRows
private theorem box36647_2_gram107_run0_eq : (box36647_2_gram106_left.bind (run row36647Orientation.signs 3 0x42a6a2659564)) = box36647_2_gram107_run0 := by decide +kernel

private theorem box36647_2_gram107_run : box36647_2_gram106_left.bind (run row36647Orientation.signs 3 0x42a6a2659564) = box36647_2_gram107_run0 :=
  box36647_2_gram107_run0_eq

private def box36647_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram107_run0 0 0 4 5 (53481017520955) false).map Grid.toRows)
private def box36647_2_gram107_left : Option (Grid 11) := box36647_2_gram107_leftRows.map Grid.ofRows
private theorem box36647_2_gram107_left_eq : splitChild? row36647Orientation.signs box36647_2_gram107_run0 0 0 4 5 (53481017520955) false = box36647_2_gram107_left := by decide +kernel

private def box36647_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram107_run0 0 0 4 5 (53481017520955) true).map Grid.toRows)
private def box36647_2_gram107_right : Option (Grid 11) := box36647_2_gram107_rightRows.map Grid.ofRows
private theorem box36647_2_gram107_right_eq : splitChild? row36647Orientation.signs box36647_2_gram107_run0 0 0 4 5 (53481017520955) true = box36647_2_gram107_right := by decide +kernel

private def box36647_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram107_left.bind (run row36647Orientation.signs 8 0x5461615464526152425121a6426561949154))).map Grid.toRows)
private def box36647_2_gram108_run0 : Option (Grid 11) := box36647_2_gram108_run0Rows.map Grid.ofRows
private theorem box36647_2_gram108_run0_eq : (box36647_2_gram107_left.bind (run row36647Orientation.signs 8 0x5461615464526152425121a6426561949154)) = box36647_2_gram108_run0 := by decide +kernel

private def box36647_2_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram108_run0.bind (run row36647Orientation.signs 1 0x5461))).map Grid.toRows)
private def box36647_2_gram108_run8 : Option (Grid 11) := box36647_2_gram108_run8Rows.map Grid.ofRows
private theorem box36647_2_gram108_run8_eq : (box36647_2_gram108_run0.bind (run row36647Orientation.signs 1 0x5461)) = box36647_2_gram108_run8 := by decide +kernel

private theorem box36647_2_gram108_run : box36647_2_gram107_left.bind (run row36647Orientation.signs 9 0x5461615464526152425121a6426561949154) = box36647_2_gram108_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x5461615464526152425121a6426561949154 box36647_2_gram108_run0_eq (box36647_2_gram108_run8_eq)

def box36647_2_gram108 : Tree 11 := .close 9 0x5461615464526152425121a6426561949154
private theorem box36647_2_gram108_checked : box36647_2_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram107_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram108_run (by decide +kernel)

private def box36647_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram107_right.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462a4526452425121a6a465426561949154))).map Grid.toRows)
private def box36647_2_gram109_run0 : Option (Grid 11) := box36647_2_gram109_run0Rows.map Grid.ofRows
private theorem box36647_2_gram109_run0_eq : (box36647_2_gram107_right.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462a4526452425121a6a465426561949154)) = box36647_2_gram109_run0 := by decide +kernel

private def box36647_2_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram109_run0.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462))).map Grid.toRows)
private def box36647_2_gram109_run8 : Option (Grid 11) := box36647_2_gram109_run8Rows.map Grid.ofRows
private theorem box36647_2_gram109_run8_eq : (box36647_2_gram109_run0.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462)) = box36647_2_gram109_run8 := by decide +kernel

private def box36647_2_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram109_run8.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a465))).map Grid.toRows)
private def box36647_2_gram109_run16 : Option (Grid 11) := box36647_2_gram109_run16Rows.map Grid.ofRows
private theorem box36647_2_gram109_run16_eq : (box36647_2_gram109_run8.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a465)) = box36647_2_gram109_run16 := by decide +kernel

private def box36647_2_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram109_run16.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a4626452615260525042))).map Grid.toRows)
private def box36647_2_gram109_run24 : Option (Grid 11) := box36647_2_gram109_run24Rows.map Grid.ofRows
private theorem box36647_2_gram109_run24_eq : (box36647_2_gram109_run16.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a4626452615260525042)) = box36647_2_gram109_run24 := by decide +kernel

private def box36647_2_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram109_run24.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154))).map Grid.toRows)
private def box36647_2_gram109_run32 : Option (Grid 11) := box36647_2_gram109_run32Rows.map Grid.ofRows
private theorem box36647_2_gram109_run32_eq : (box36647_2_gram109_run24.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154)) = box36647_2_gram109_run32 := by decide +kernel

private def box36647_2_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram109_run32.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165))).map Grid.toRows)
private def box36647_2_gram109_run40 : Option (Grid 11) := box36647_2_gram109_run40Rows.map Grid.ofRows
private theorem box36647_2_gram109_run40_eq : (box36647_2_gram109_run32.bind (run row36647Orientation.signs 8 0xa482a452821081a982a642969276a165)) = box36647_2_gram109_run40 := by decide +kernel

private theorem box36647_2_gram109_run : box36647_2_gram107_right.bind (run row36647Orientation.signs 48 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462a4526452425121a6a465426561949154) = box36647_2_gram109_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462a4526452425121a6a465426561949154 box36647_2_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 32 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462 box36647_2_gram109_run8_eq (run_from_eq row36647Orientation.signs 8 24 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a465 box36647_2_gram109_run16_eq (run_from_eq row36647Orientation.signs 8 16 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a4626452615260525042 box36647_2_gram109_run24_eq (run_from_eq row36647Orientation.signs 8 8 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154 box36647_2_gram109_run32_eq (box36647_2_gram109_run40_eq)))))

def box36647_2_gram109 : Tree 11 := .close 48 0xa482a452821081a982a642969276a165806586a47694a9649264916498549154615474a29562a462645261526052504240518541502181a985a642a69276a46586a492a486947694a964215474a2a462a4526452425121a6a465426561949154
private theorem box36647_2_gram109_checked : box36647_2_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram107_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram109_run (by decide +kernel)

def box36647_2_gram107 : Tree 11 := .split 3 0x42a6a2659564 4 5 (53481017520955) box36647_2_gram108 box36647_2_gram109
private theorem box36647_2_gram107_checked : box36647_2_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram106_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram107_run box36647_2_gram107_left_eq box36647_2_gram107_right_eq box36647_2_gram108_checked box36647_2_gram109_checked

private def box36647_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram106_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652))).map Grid.toRows)
private def box36647_2_gram110_run0 : Option (Grid 11) := box36647_2_gram110_run0Rows.map Grid.ofRows
private theorem box36647_2_gram110_run0_eq : (box36647_2_gram106_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652)) = box36647_2_gram110_run0 := by decide +kernel

private theorem box36647_2_gram110_run : box36647_2_gram106_right.bind (run row36647Orientation.signs 8 0x615285a642a6927621a5a26595647652) = box36647_2_gram110_run0 :=
  box36647_2_gram110_run0_eq

private def box36647_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram110_run0 0 0 4 5 (53481017520955) false).map Grid.toRows)
private def box36647_2_gram110_left : Option (Grid 11) := box36647_2_gram110_leftRows.map Grid.ofRows
private theorem box36647_2_gram110_left_eq : splitChild? row36647Orientation.signs box36647_2_gram110_run0 0 0 4 5 (53481017520955) false = box36647_2_gram110_left := by decide +kernel

private def box36647_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram110_run0 0 0 4 5 (53481017520955) true).map Grid.toRows)
private def box36647_2_gram110_right : Option (Grid 11) := box36647_2_gram110_rightRows.map Grid.ofRows
private theorem box36647_2_gram110_right_eq : splitChild? row36647Orientation.signs box36647_2_gram110_run0 0 0 4 5 (53481017520955) true = box36647_2_gram110_right := by decide +kernel

private def box36647_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram110_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a16586946154a452645261524251405150212154a0626052425121a6426561949154))).map Grid.toRows)
private def box36647_2_gram111_run0 : Option (Grid 11) := box36647_2_gram111_run0Rows.map Grid.ofRows
private theorem box36647_2_gram111_run0_eq : (box36647_2_gram110_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a16586946154a452645261524251405150212154a0626052425121a6426561949154)) = box36647_2_gram111_run0 := by decide +kernel

private def box36647_2_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram111_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a16586946154a45264526152425140515021))).map Grid.toRows)
private def box36647_2_gram111_run8 : Option (Grid 11) := box36647_2_gram111_run8Rows.map Grid.ofRows
private theorem box36647_2_gram111_run8_eq : (box36647_2_gram111_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a16586946154a45264526152425140515021)) = box36647_2_gram111_run8 := by decide +kernel

private def box36647_2_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram111_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a165))).map Grid.toRows)
private def box36647_2_gram111_run16 : Option (Grid 11) := box36647_2_gram111_run16Rows.map Grid.ofRows
private theorem box36647_2_gram111_run16_eq : (box36647_2_gram111_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041a02181a6a465a165)) = box36647_2_gram111_run16 := by decide +kernel

private theorem box36647_2_gram111_run : box36647_2_gram110_left.bind (run row36647Orientation.signs 24 0x40a84081a0618041a02181a6a465a16586946154a452645261524251405150212154a0626052425121a6426561949154) = box36647_2_gram111_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x40a84081a0618041a02181a6a465a16586946154a452645261524251405150212154a0626052425121a6426561949154 box36647_2_gram111_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x40a84081a0618041a02181a6a465a16586946154a45264526152425140515021 box36647_2_gram111_run8_eq (box36647_2_gram111_run16_eq))

def box36647_2_gram111 : Tree 11 := .close 24 0x40a84081a0618041a02181a6a465a16586946154a452645261524251405150212154a0626052425121a6426561949154
private theorem box36647_2_gram111_checked : box36647_2_gram111.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram110_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram111_run (by decide +kernel)

private def box36647_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram110_right.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a29562615292a1a96121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_2_gram112_run0 : Option (Grid 11) := box36647_2_gram112_run0Rows.map Grid.ofRows
private theorem box36647_2_gram112_run0_eq : (box36647_2_gram110_right.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a29562615292a1a96121a96194a9649154a4524251)) = box36647_2_gram112_run0 := by decide +kernel

private def box36647_2_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run0.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a295626152))).map Grid.toRows)
private def box36647_2_gram112_run8 : Option (Grid 11) := box36647_2_gram112_run8Rows.map Grid.ofRows
private theorem box36647_2_gram112_run8_eq : (box36647_2_gram112_run0.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a295626152)) = box36647_2_gram112_run8 := by decide +kernel

private def box36647_2_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run8.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a961425185413120))).map Grid.toRows)
private def box36647_2_gram112_run16 : Option (Grid 11) := box36647_2_gram112_run16Rows.map Grid.ofRows
private theorem box36647_2_gram112_run16_eq : (box36647_2_gram112_run8.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a961425185413120)) = box36647_2_gram112_run16 := by decide +kernel

private def box36647_2_gram112_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run16.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562))).map Grid.toRows)
private def box36647_2_gram112_run24 : Option (Grid 11) := box36647_2_gram112_run24Rows.map Grid.ofRows
private theorem box36647_2_gram112_run24_eq : (box36647_2_gram112_run16.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562)) = box36647_2_gram112_run24 := by decide +kernel

private def box36647_2_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run24.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9))).map Grid.toRows)
private def box36647_2_gram112_run32 : Option (Grid 11) := box36647_2_gram112_run32Rows.map Grid.ofRows
private theorem box36647_2_gram112_run32_eq : (box36647_2_gram112_run24.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9)) = box36647_2_gram112_run32 := by decide +kernel

private def box36647_2_gram112_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run32.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a452645261526052))).map Grid.toRows)
private def box36647_2_gram112_run40 : Option (Grid 11) := box36647_2_gram112_run40Rows.map Grid.ofRows
private theorem box36647_2_gram112_run40_eq : (box36647_2_gram112_run32.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a452645261526052)) = box36647_2_gram112_run40 := by decide +kernel

private def box36647_2_gram112_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run40.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a16580656194926498549154))).map Grid.toRows)
private def box36647_2_gram112_run48 : Option (Grid 11) := box36647_2_gram112_run48Rows.map Grid.ofRows
private theorem box36647_2_gram112_run48_eq : (box36647_2_gram112_run40.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a16580656194926498549154)) = box36647_2_gram112_run48 := by decide +kernel

private def box36647_2_gram112_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run48.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a642969276))).map Grid.toRows)
private def box36647_2_gram112_run56 : Option (Grid 11) := box36647_2_gram112_run56Rows.map Grid.ofRows
private theorem box36647_2_gram112_run56_eq : (box36647_2_gram112_run48.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a642969276)) = box36647_2_gram112_run56 := by decide +kernel

private def box36647_2_gram112_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run56.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a06140515021))).map Grid.toRows)
private def box36647_2_gram112_run64 : Option (Grid 11) := box36647_2_gram112_run64Rows.map Grid.ofRows
private theorem box36647_2_gram112_run64_eq : (box36647_2_gram112_run56.bind (run row36647Orientation.signs 8 0xa043a48243824082a452a342a04280424081a06140515021)) = box36647_2_gram112_run64 := by decide +kernel

private def box36647_2_gram112_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram112_run64.bind (run row36647Orientation.signs 4 0xa043a48243824082))).map Grid.toRows)
private def box36647_2_gram112_run72 : Option (Grid 11) := box36647_2_gram112_run72Rows.map Grid.ofRows
private theorem box36647_2_gram112_run72_eq : (box36647_2_gram112_run64.bind (run row36647Orientation.signs 4 0xa043a48243824082)) = box36647_2_gram112_run72 := by decide +kernel

private theorem box36647_2_gram112_run : box36647_2_gram110_right.bind (run row36647Orientation.signs 76 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a29562615292a1a96121a96194a9649154a4524251) = box36647_2_gram112_run72 :=
  run_from_eq row36647Orientation.signs 8 68 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a29562615292a1a96121a96194a9649154a4524251 box36647_2_gram112_run0_eq (run_from_eq row36647Orientation.signs 8 60 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a295626152 box36647_2_gram112_run8_eq (run_from_eq row36647Orientation.signs 8 52 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a961425185413120 box36647_2_gram112_run16_eq (run_from_eq row36647Orientation.signs 8 44 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562 box36647_2_gram112_run24_eq (run_from_eq row36647Orientation.signs 8 36 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9 box36647_2_gram112_run32_eq (run_from_eq row36647Orientation.signs 8 28 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a452645261526052 box36647_2_gram112_run40_eq (run_from_eq row36647Orientation.signs 8 20 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a16580656194926498549154 box36647_2_gram112_run48_eq (run_from_eq row36647Orientation.signs 8 12 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a642969276 box36647_2_gram112_run56_eq (run_from_eq row36647Orientation.signs 8 4 0xa043a48243824082a452a342a04280424081a06140515021 box36647_2_gram112_run64_eq (box36647_2_gram112_run72_eq)))))))))

def box36647_2_gram112 : Tree 11 := .close 76 0xa043a48243824082a452a342a04280424081a061405150218210321082a981a943a882a64296927676a5a465a165806561949264985491542154a792a3929562a45264526152605293a192a1a961506150213120321085a9429686a5619498549254915421549562a0626152605292a1a96142518541312081a921a942966194915491a29562615292a1a96121a96194a9649154a4524251
private theorem box36647_2_gram112_checked : box36647_2_gram112.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram110_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram112_run (by decide +kernel)

def box36647_2_gram110 : Tree 11 := .split 8 0x615285a642a6927621a5a26595647652 4 5 (53481017520955) box36647_2_gram111 box36647_2_gram112
private theorem box36647_2_gram110_checked : box36647_2_gram110.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram106_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram110_run box36647_2_gram110_left_eq box36647_2_gram110_right_eq box36647_2_gram111_checked box36647_2_gram112_checked

def box36647_2_gram106 : Tree 11 := .split 0 0x0 5 6 (130949914761344) box36647_2_gram107 box36647_2_gram110
private theorem box36647_2_gram106_checked : box36647_2_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram102_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram106_run box36647_2_gram106_left_eq box36647_2_gram106_right_eq box36647_2_gram107_checked box36647_2_gram110_checked

def box36647_2_gram102 : Tree 11 := .split 3 0x9864a4968694 5 6 (118038431887946) box36647_2_gram103 box36647_2_gram106
private theorem box36647_2_gram102_checked : box36647_2_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram102_run box36647_2_gram102_left_eq box36647_2_gram102_right_eq box36647_2_gram103_checked box36647_2_gram106_checked

private def box36647_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram101_right.bind (run row36647Orientation.signs 4 0x6194915442a69564))).map Grid.toRows)
private def box36647_2_gram113_run0 : Option (Grid 11) := box36647_2_gram113_run0Rows.map Grid.ofRows
private theorem box36647_2_gram113_run0_eq : (box36647_2_gram101_right.bind (run row36647Orientation.signs 4 0x6194915442a69564)) = box36647_2_gram113_run0 := by decide +kernel

private theorem box36647_2_gram113_run : box36647_2_gram101_right.bind (run row36647Orientation.signs 4 0x6194915442a69564) = box36647_2_gram113_run0 :=
  box36647_2_gram113_run0_eq

private def box36647_2_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram113_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram113_left : Option (Grid 11) := box36647_2_gram113_leftRows.map Grid.ofRows
private theorem box36647_2_gram113_left_eq : splitChild? row36647Orientation.signs box36647_2_gram113_run0 0 0 5 6 (118038431887946) false = box36647_2_gram113_left := by decide +kernel

private def box36647_2_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram113_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram113_right : Option (Grid 11) := box36647_2_gram113_rightRows.map Grid.ofRows
private theorem box36647_2_gram113_right_eq : splitChild? row36647Orientation.signs box36647_2_gram113_run0 0 0 5 6 (118038431887946) true = box36647_2_gram113_right := by decide +kernel

private def box36647_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram113_left.bind (run row36647Orientation.signs 4 0x6542425121a64265))).map Grid.toRows)
private def box36647_2_gram114_run0 : Option (Grid 11) := box36647_2_gram114_run0Rows.map Grid.ofRows
private theorem box36647_2_gram114_run0_eq : (box36647_2_gram113_left.bind (run row36647Orientation.signs 4 0x6542425121a64265)) = box36647_2_gram114_run0 := by decide +kernel

private theorem box36647_2_gram114_run : box36647_2_gram113_left.bind (run row36647Orientation.signs 4 0x6542425121a64265) = box36647_2_gram114_run0 :=
  box36647_2_gram114_run0_eq

def box36647_2_gram114 : Tree 11 := .close 4 0x6542425121a64265
private theorem box36647_2_gram114_checked : box36647_2_gram114.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram113_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram114_run (by decide +kernel)

private def box36647_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram113_right.bind (run row36647Orientation.signs 6 0x6542425121a6426542a6a265))).map Grid.toRows)
private def box36647_2_gram115_run0 : Option (Grid 11) := box36647_2_gram115_run0Rows.map Grid.ofRows
private theorem box36647_2_gram115_run0_eq : (box36647_2_gram113_right.bind (run row36647Orientation.signs 6 0x6542425121a6426542a6a265)) = box36647_2_gram115_run0 := by decide +kernel

private theorem box36647_2_gram115_run : box36647_2_gram113_right.bind (run row36647Orientation.signs 6 0x6542425121a6426542a6a265) = box36647_2_gram115_run0 :=
  box36647_2_gram115_run0_eq

def box36647_2_gram115 : Tree 11 := .close 6 0x6542425121a6426542a6a265
private theorem box36647_2_gram115_checked : box36647_2_gram115.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram113_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram115_run (by decide +kernel)

def box36647_2_gram113 : Tree 11 := .split 4 0x6194915442a69564 5 6 (118038431887946) box36647_2_gram114 box36647_2_gram115
private theorem box36647_2_gram113_checked : box36647_2_gram113.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram101_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram113_run box36647_2_gram113_left_eq box36647_2_gram113_right_eq box36647_2_gram114_checked box36647_2_gram115_checked

def box36647_2_gram101 : Tree 11 := .split 0 0x0 4 6 (-169684363381541) box36647_2_gram102 box36647_2_gram113
private theorem box36647_2_gram101_checked : box36647_2_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram100_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram101_run box36647_2_gram101_left_eq box36647_2_gram101_right_eq box36647_2_gram102_checked box36647_2_gram113_checked

private theorem box36647_2_gram116_run : box36647_2_gram100_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram100_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram100_right

private def box36647_2_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_right 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram116_left : Option (Grid 11) := box36647_2_gram116_leftRows.map Grid.ofRows
private theorem box36647_2_gram116_left_eq : splitChild? row36647Orientation.signs box36647_2_gram100_right 0 0 4 6 (-169684363381541) false = box36647_2_gram116_left := by decide +kernel

private def box36647_2_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram100_right 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram116_right : Option (Grid 11) := box36647_2_gram116_rightRows.map Grid.ofRows
private theorem box36647_2_gram116_right_eq : splitChild? row36647Orientation.signs box36647_2_gram100_right 0 0 4 6 (-169684363381541) true = box36647_2_gram116_right := by decide +kernel

private def box36647_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram116_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_2_gram117_run0 : Option (Grid 11) := box36647_2_gram117_run0Rows.map Grid.ofRows
private theorem box36647_2_gram117_run0_eq : (box36647_2_gram116_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_2_gram117_run0 := by decide +kernel

private theorem box36647_2_gram117_run : box36647_2_gram116_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_2_gram117_run0 :=
  box36647_2_gram117_run0_eq

private def box36647_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram117_run0 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram117_left : Option (Grid 11) := box36647_2_gram117_leftRows.map Grid.ofRows
private theorem box36647_2_gram117_left_eq : splitChild? row36647Orientation.signs box36647_2_gram117_run0 0 0 5 6 (118038431887946) false = box36647_2_gram117_left := by decide +kernel

private def box36647_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram117_run0 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram117_right : Option (Grid 11) := box36647_2_gram117_rightRows.map Grid.ofRows
private theorem box36647_2_gram117_right_eq : splitChild? row36647Orientation.signs box36647_2_gram117_run0 0 0 5 6 (118038431887946) true = box36647_2_gram117_right := by decide +kernel

private def box36647_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram117_left.bind (run row36647Orientation.signs 4 0x42a69276a2657652))).map Grid.toRows)
private def box36647_2_gram118_run0 : Option (Grid 11) := box36647_2_gram118_run0Rows.map Grid.ofRows
private theorem box36647_2_gram118_run0_eq : (box36647_2_gram117_left.bind (run row36647Orientation.signs 4 0x42a69276a2657652)) = box36647_2_gram118_run0 := by decide +kernel

private theorem box36647_2_gram118_run : box36647_2_gram117_left.bind (run row36647Orientation.signs 4 0x42a69276a2657652) = box36647_2_gram118_run0 :=
  box36647_2_gram118_run0_eq

private def box36647_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram118_run0 0 0 4 5 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram118_left : Option (Grid 11) := box36647_2_gram118_leftRows.map Grid.ofRows
private theorem box36647_2_gram118_left_eq : splitChild? row36647Orientation.signs box36647_2_gram118_run0 0 0 4 5 (79303983267751) false = box36647_2_gram118_left := by decide +kernel

private def box36647_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram118_run0 0 0 4 5 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram118_right : Option (Grid 11) := box36647_2_gram118_rightRows.map Grid.ofRows
private theorem box36647_2_gram118_right_eq : splitChild? row36647Orientation.signs box36647_2_gram118_run0 0 0 4 5 (79303983267751) true = box36647_2_gram118_right := by decide +kernel

private def box36647_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram118_left.bind (run row36647Orientation.signs 8 0xa654a461a1656154a46264526152654242a6a4652154a4526542425121a66194915442659564))).map Grid.toRows)
private def box36647_2_gram119_run0 : Option (Grid 11) := box36647_2_gram119_run0Rows.map Grid.ofRows
private theorem box36647_2_gram119_run0_eq : (box36647_2_gram118_left.bind (run row36647Orientation.signs 8 0xa654a461a1656154a46264526152654242a6a4652154a4526542425121a66194915442659564)) = box36647_2_gram119_run0 := by decide +kernel

private def box36647_2_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram119_run0.bind (run row36647Orientation.signs 8 0xa654a461a1656154a46264526152654242a6a4652154))).map Grid.toRows)
private def box36647_2_gram119_run8 : Option (Grid 11) := box36647_2_gram119_run8Rows.map Grid.ofRows
private theorem box36647_2_gram119_run8_eq : (box36647_2_gram119_run0.bind (run row36647Orientation.signs 8 0xa654a461a1656154a46264526152654242a6a4652154)) = box36647_2_gram119_run8 := by decide +kernel

private def box36647_2_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram119_run8.bind (run row36647Orientation.signs 3 0xa654a461a165))).map Grid.toRows)
private def box36647_2_gram119_run16 : Option (Grid 11) := box36647_2_gram119_run16Rows.map Grid.ofRows
private theorem box36647_2_gram119_run16_eq : (box36647_2_gram119_run8.bind (run row36647Orientation.signs 3 0xa654a461a165)) = box36647_2_gram119_run16 := by decide +kernel

private theorem box36647_2_gram119_run : box36647_2_gram118_left.bind (run row36647Orientation.signs 19 0xa654a461a1656154a46264526152654242a6a4652154a4526542425121a66194915442659564) = box36647_2_gram119_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa654a461a1656154a46264526152654242a6a4652154a4526542425121a66194915442659564 box36647_2_gram119_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa654a461a1656154a46264526152654242a6a4652154 box36647_2_gram119_run8_eq (box36647_2_gram119_run16_eq))

def box36647_2_gram119 : Tree 11 := .close 19 0xa654a461a1656154a46264526152654242a6a4652154a4526542425121a66194915442659564
private theorem box36647_2_gram119_checked : box36647_2_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram118_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram119_run (by decide +kernel)

private def box36647_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram118_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_2_gram120_run0 : Option (Grid 11) := box36647_2_gram120_run0Rows.map Grid.ofRows
private theorem box36647_2_gram120_run0_eq : (box36647_2_gram118_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_2_gram120_run0 := by decide +kernel

private theorem box36647_2_gram120_run : box36647_2_gram118_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_2_gram120_run0 :=
  box36647_2_gram120_run0_eq

private def box36647_2_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram120_run0 0 0 4 6 (-182595846254939) false).map Grid.toRows)
private def box36647_2_gram120_left : Option (Grid 11) := box36647_2_gram120_leftRows.map Grid.ofRows
private theorem box36647_2_gram120_left_eq : splitChild? row36647Orientation.signs box36647_2_gram120_run0 0 0 4 6 (-182595846254939) false = box36647_2_gram120_left := by decide +kernel

private def box36647_2_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram120_run0 0 0 4 6 (-182595846254939) true).map Grid.toRows)
private def box36647_2_gram120_right : Option (Grid 11) := box36647_2_gram120_rightRows.map Grid.ofRows
private theorem box36647_2_gram120_right_eq : splitChild? row36647Orientation.signs box36647_2_gram120_run0 0 0 4 6 (-182595846254939) true = box36647_2_gram120_right := by decide +kernel

private def box36647_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram120_left.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a4656194915482a6a4968694a96498649564))).map Grid.toRows)
private def box36647_2_gram121_run0 : Option (Grid 11) := box36647_2_gram121_run0Rows.map Grid.ofRows
private theorem box36647_2_gram121_run0_eq : (box36647_2_gram120_left.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a4656194915482a6a4968694a96498649564)) = box36647_2_gram121_run0 := by decide +kernel

private def box36647_2_gram121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run0.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a465))).map Grid.toRows)
private def box36647_2_gram121_run8 : Option (Grid 11) := box36647_2_gram121_run8Rows.map Grid.ofRows
private theorem box36647_2_gram121_run8_eq : (box36647_2_gram121_run0.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a465)) = box36647_2_gram121_run8 := by decide +kernel

private def box36647_2_gram121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run8.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154))).map Grid.toRows)
private def box36647_2_gram121_run16 : Option (Grid 11) := box36647_2_gram121_run16Rows.map Grid.ofRows
private theorem box36647_2_gram121_run16_eq : (box36647_2_gram121_run8.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154)) = box36647_2_gram121_run16 := by decide +kernel

private def box36647_2_gram121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run16.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a96195614051))).map Grid.toRows)
private def box36647_2_gram121_run24 : Option (Grid 11) := box36647_2_gram121_run24Rows.map Grid.ofRows
private theorem box36647_2_gram121_run24_eq : (box36647_2_gram121_run16.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a96195614051)) = box36647_2_gram121_run24 := by decide +kernel

private def box36647_2_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run24.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a1659864))).map Grid.toRows)
private def box36647_2_gram121_run32 : Option (Grid 11) := box36647_2_gram121_run32Rows.map Grid.ofRows
private theorem box36647_2_gram121_run32_eq : (box36647_2_gram121_run24.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a1659864)) = box36647_2_gram121_run32 := by decide +kernel

private def box36647_2_gram121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run32.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a9618041))).map Grid.toRows)
private def box36647_2_gram121_run40 : Option (Grid 11) := box36647_2_gram121_run40Rows.map Grid.ofRows
private theorem box36647_2_gram121_run40_eq : (box36647_2_gram121_run32.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a9618041)) = box36647_2_gram121_run40 := by decide +kernel

private def box36647_2_gram121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run40.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a1656184986492649562))).map Grid.toRows)
private def box36647_2_gram121_run48 : Option (Grid 11) := box36647_2_gram121_run48Rows.map Grid.ofRows
private theorem box36647_2_gram121_run48_eq : (box36647_2_gram121_run40.bind (run row36647Orientation.signs 8 0x438243523240821081a943a8539782a642969276a1656184986492649562)) = box36647_2_gram121_run48 := by decide +kernel

private def box36647_2_gram121_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram121_run48.bind (run row36647Orientation.signs 7 0x438243523240821081a943a85397))).map Grid.toRows)
private def box36647_2_gram121_run56 : Option (Grid 11) := box36647_2_gram121_run56Rows.map Grid.ofRows
private theorem box36647_2_gram121_run56_eq : (box36647_2_gram121_run48.bind (run row36647Orientation.signs 7 0x438243523240821081a943a85397)) = box36647_2_gram121_run56 := by decide +kernel

private theorem box36647_2_gram121_run : box36647_2_gram120_left.bind (run row36647Orientation.signs 63 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a4656194915482a6a4968694a96498649564) = box36647_2_gram121_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a4656194915482a6a4968694a96498649564 box36647_2_gram121_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a465 box36647_2_gram121_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154 box36647_2_gram121_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a96195614051 box36647_2_gram121_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a1659864 box36647_2_gram121_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a9618041 box36647_2_gram121_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x438243523240821081a943a8539782a642969276a1656184986492649562 box36647_2_gram121_run48_eq (box36647_2_gram121_run56_eq)))))))

def box36647_2_gram121 : Tree 11 := .close 63 0x438243523240821081a943a8539782a642969276a165618498649264956293a192a186917691a3914081a96180413120321081a9429692767195a165986491646154769292a18691a9619561405150213120321086a56184916481542154615285424251854181a942a621a6a4656194915482a6a4968694a96498649564
private theorem box36647_2_gram121_checked : box36647_2_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram120_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram121_run (by decide +kernel)

private def box36647_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram120_right.bind (run row36647Orientation.signs 8 0x4251542142a6a465a2652154a4526542425121a942a6a465a964))).map Grid.toRows)
private def box36647_2_gram122_run0 : Option (Grid 11) := box36647_2_gram122_run0Rows.map Grid.ofRows
private theorem box36647_2_gram122_run0_eq : (box36647_2_gram120_right.bind (run row36647Orientation.signs 8 0x4251542142a6a465a2652154a4526542425121a942a6a465a964)) = box36647_2_gram122_run0 := by decide +kernel

private def box36647_2_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram122_run0.bind (run row36647Orientation.signs 5 0x4251542142a6a465a265))).map Grid.toRows)
private def box36647_2_gram122_run8 : Option (Grid 11) := box36647_2_gram122_run8Rows.map Grid.ofRows
private theorem box36647_2_gram122_run8_eq : (box36647_2_gram122_run0.bind (run row36647Orientation.signs 5 0x4251542142a6a465a265)) = box36647_2_gram122_run8 := by decide +kernel

private theorem box36647_2_gram122_run : box36647_2_gram120_right.bind (run row36647Orientation.signs 13 0x4251542142a6a465a2652154a4526542425121a942a6a465a964) = box36647_2_gram122_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4251542142a6a465a2652154a4526542425121a942a6a465a964 box36647_2_gram122_run0_eq (box36647_2_gram122_run8_eq)

def box36647_2_gram122 : Tree 11 := .close 13 0x4251542142a6a465a2652154a4526542425121a942a6a465a964
private theorem box36647_2_gram122_checked : box36647_2_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram120_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram122_run (by decide +kernel)

def box36647_2_gram120 : Tree 11 := .split 3 0x9154a4659564 4 6 (-182595846254939) box36647_2_gram121 box36647_2_gram122
private theorem box36647_2_gram120_checked : box36647_2_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram118_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram120_run box36647_2_gram120_left_eq box36647_2_gram120_right_eq box36647_2_gram121_checked box36647_2_gram122_checked

def box36647_2_gram118 : Tree 11 := .split 4 0x42a69276a2657652 4 5 (79303983267751) box36647_2_gram119 box36647_2_gram120
private theorem box36647_2_gram118_checked : box36647_2_gram118.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram117_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram118_run box36647_2_gram118_left_eq box36647_2_gram118_right_eq box36647_2_gram119_checked box36647_2_gram120_checked

private def box36647_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram117_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a26595647652))).map Grid.toRows)
private def box36647_2_gram123_run0 : Option (Grid 11) := box36647_2_gram123_run0Rows.map Grid.ofRows
private theorem box36647_2_gram123_run0_eq : (box36647_2_gram117_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a26595647652)) = box36647_2_gram123_run0 := by decide +kernel

private def box36647_2_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram123_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9))).map Grid.toRows)
private def box36647_2_gram123_run8 : Option (Grid 11) := box36647_2_gram123_run8Rows.map Grid.ofRows
private theorem box36647_2_gram123_run8_eq : (box36647_2_gram123_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9)) = box36647_2_gram123_run8 := by decide +kernel

private def box36647_2_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram123_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964))).map Grid.toRows)
private def box36647_2_gram123_run16 : Option (Grid 11) := box36647_2_gram123_run16Rows.map Grid.ofRows
private theorem box36647_2_gram123_run16_eq : (box36647_2_gram123_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964)) = box36647_2_gram123_run16 := by decide +kernel

private def box36647_2_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram123_run16.bind (run row36647Orientation.signs 7 0x21a94296a964a45292a1425121a9))).map Grid.toRows)
private def box36647_2_gram123_run24 : Option (Grid 11) := box36647_2_gram123_run24Rows.map Grid.ofRows
private theorem box36647_2_gram123_run24_eq : (box36647_2_gram123_run16.bind (run row36647Orientation.signs 7 0x21a94296a964a45292a1425121a9)) = box36647_2_gram123_run24 := by decide +kernel

private theorem box36647_2_gram123_run : box36647_2_gram117_right.bind (run row36647Orientation.signs 31 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a26595647652) = box36647_2_gram123_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a26595647652 box36647_2_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9 box36647_2_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964 box36647_2_gram123_run16_eq (box36647_2_gram123_run24_eq)))

private def box36647_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram123_run24 0 0 4 5 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram123_left : Option (Grid 11) := box36647_2_gram123_leftRows.map Grid.ofRows
private theorem box36647_2_gram123_left_eq : splitChild? row36647Orientation.signs box36647_2_gram123_run24 0 0 4 5 (79303983267751) false = box36647_2_gram123_left := by decide +kernel

private def box36647_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram123_run24 0 0 4 5 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram123_right : Option (Grid 11) := box36647_2_gram123_rightRows.map Grid.ofRows
private theorem box36647_2_gram123_right_eq : splitChild? row36647Orientation.signs box36647_2_gram123_run24 0 0 4 5 (79303983267751) true = box36647_2_gram123_right := by decide +kernel

private def box36647_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram123_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a452615292a1425121a9a96495649154a4524251))).map Grid.toRows)
private def box36647_2_gram124_run0 : Option (Grid 11) := box36647_2_gram124_run0Rows.map Grid.ofRows
private theorem box36647_2_gram124_run0_eq : (box36647_2_gram123_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a452615292a1425121a9a96495649154a4524251)) = box36647_2_gram124_run0 := by decide +kernel

private def box36647_2_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a4526152))).map Grid.toRows)
private def box36647_2_gram124_run8 : Option (Grid 11) := box36647_2_gram124_run8Rows.map Grid.ofRows
private theorem box36647_2_gram124_run8_eq : (box36647_2_gram124_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a4526152)) = box36647_2_gram124_run8 := by decide +kernel

private def box36647_2_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961))).map Grid.toRows)
private def box36647_2_gram124_run16 : Option (Grid 11) := box36647_2_gram124_run16Rows.map Grid.ofRows
private theorem box36647_2_gram124_run16_eq : (box36647_2_gram124_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961)) = box36647_2_gram124_run16 := by decide +kernel

private def box36647_2_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a9))).map Grid.toRows)
private def box36647_2_gram124_run24 : Option (Grid 11) := box36647_2_gram124_run24Rows.map Grid.ofRows
private theorem box36647_2_gram124_run24_eq : (box36647_2_gram124_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a9)) = box36647_2_gram124_run24 := by decide +kernel

private def box36647_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152))).map Grid.toRows)
private def box36647_2_gram124_run32 : Option (Grid 11) := box36647_2_gram124_run32Rows.map Grid.ofRows
private theorem box36647_2_gram124_run32_eq : (box36647_2_gram124_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152)) = box36647_2_gram124_run32 := by decide +kernel

private def box36647_2_gram124_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a961854131203210))).map Grid.toRows)
private def box36647_2_gram124_run40 : Option (Grid 11) := box36647_2_gram124_run40Rows.map Grid.ofRows
private theorem box36647_2_gram124_run40_eq : (box36647_2_gram124_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a961854131203210)) = box36647_2_gram124_run40 := by decide +kernel

private def box36647_2_gram124_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a492))).map Grid.toRows)
private def box36647_2_gram124_run48 : Option (Grid 11) := box36647_2_gram124_run48Rows.map Grid.ofRows
private theorem box36647_2_gram124_run48_eq : (box36647_2_gram124_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a492)) = box36647_2_gram124_run48 := by decide +kernel

private def box36647_2_gram124_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120))).map Grid.toRows)
private def box36647_2_gram124_run56 : Option (Grid 11) := box36647_2_gram124_run56Rows.map Grid.ofRows
private theorem box36647_2_gram124_run56_eq : (box36647_2_gram124_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120)) = box36647_2_gram124_run56 := by decide +kernel

private def box36647_2_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542))).map Grid.toRows)
private def box36647_2_gram124_run64 : Option (Grid 11) := box36647_2_gram124_run64Rows.map Grid.ofRows
private theorem box36647_2_gram124_run64_eq : (box36647_2_gram124_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542)) = box36647_2_gram124_run64 := by decide +kernel

private def box36647_2_gram124_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run64.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a5618498549154))).map Grid.toRows)
private def box36647_2_gram124_run72 : Option (Grid 11) := box36647_2_gram124_run72Rows.map Grid.ofRows
private theorem box36647_2_gram124_run72_eq : (box36647_2_gram124_run64.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a5618498549154)) = box36647_2_gram124_run72 := by decide +kernel

private def box36647_2_gram124_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram124_run72.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021))).map Grid.toRows)
private def box36647_2_gram124_run80 : Option (Grid 11) := box36647_2_gram124_run80Rows.map Grid.ofRows
private theorem box36647_2_gram124_run80_eq : (box36647_2_gram124_run72.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a34280618041a021)) = box36647_2_gram124_run80 := by decide +kernel

private theorem box36647_2_gram124_run : box36647_2_gram123_left.bind (run row36647Orientation.signs 88 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a452615292a1425121a9a96495649154a4524251) = box36647_2_gram124_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a452615292a1425121a9a96495649154a4524251 box36647_2_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a4526152 box36647_2_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961 box36647_2_gram124_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a9 box36647_2_gram124_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152 box36647_2_gram124_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a961854131203210 box36647_2_gram124_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a492 box36647_2_gram124_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120 box36647_2_gram124_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542 box36647_2_gram124_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x21a0a120a210a083a34280618041a021321081a943a8429686a5618498549154 box36647_2_gram124_run72_eq (box36647_2_gram124_run80_eq))))))))))

def box36647_2_gram124 : Tree 11 := .close 88 0x21a0a120a210a083a34280618041a021321081a943a8429686a561849854915481542154a3929562a452615260529542504293a192a18691a961405150213120321085a9429686a5986491542154a49295626152854292a1a96185413120321081a982a6429686a59154215495626152a05292a1a961425185415021312081a942966194915421549562615292a1a961425121a942966194a9649154a452615292a1425121a9a96495649154a4524251
private theorem box36647_2_gram124_checked : box36647_2_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram123_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram124_run (by decide +kernel)

private def box36647_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram123_right.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a6a964986486549154a4524251))).map Grid.toRows)
private def box36647_2_gram125_run0 : Option (Grid 11) := box36647_2_gram125_run0Rows.map Grid.ofRows
private theorem box36647_2_gram125_run0_eq : (box36647_2_gram123_right.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a6a964986486549154a4524251)) = box36647_2_gram125_run0 := by decide +kernel

private def box36647_2_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run0.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9))).map Grid.toRows)
private def box36647_2_gram125_run8 : Option (Grid 11) := box36647_2_gram125_run8Rows.map Grid.ofRows
private theorem box36647_2_gram125_run8_eq : (box36647_2_gram125_run0.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9)) = box36647_2_gram125_run8 := by decide +kernel

private def box36647_2_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run8.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a964865491542154))).map Grid.toRows)
private def box36647_2_gram125_run16 : Option (Grid 11) := box36647_2_gram125_run16Rows.map Grid.ofRows
private theorem box36647_2_gram125_run16_eq : (box36647_2_gram125_run8.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a964865491542154)) = box36647_2_gram125_run16 := by decide +kernel

private def box36647_2_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run16.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6))).map Grid.toRows)
private def box36647_2_gram125_run24 : Option (Grid 11) := box36647_2_gram125_run24Rows.map Grid.ofRows
private theorem box36647_2_gram125_run24_eq : (box36647_2_gram125_run16.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6)) = box36647_2_gram125_run24 := by decide +kernel

private def box36647_2_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run24.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a57195618486548254915481542154769295626152))).map Grid.toRows)
private def box36647_2_gram125_run32 : Option (Grid 11) := box36647_2_gram125_run32Rows.map Grid.ofRows
private theorem box36647_2_gram125_run32_eq : (box36647_2_gram125_run24.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a57195618486548254915481542154769295626152)) = box36647_2_gram125_run32 := by decide +kernel

private def box36647_2_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run32.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184))).map Grid.toRows)
private def box36647_2_gram125_run40 : Option (Grid 11) := box36647_2_gram125_run40Rows.map Grid.ofRows
private theorem box36647_2_gram125_run40_eq : (box36647_2_gram125_run32.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184)) = box36647_2_gram125_run40 := by decide +kernel

private def box36647_2_gram125_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run40.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a96140515021))).map Grid.toRows)
private def box36647_2_gram125_run48 : Option (Grid 11) := box36647_2_gram125_run48Rows.map Grid.ofRows
private theorem box36647_2_gram125_run48_eq : (box36647_2_gram125_run40.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a96140515021)) = box36647_2_gram125_run48 := by decide +kernel

private def box36647_2_gram125_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run48.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a165806561843184926498549154815495628652615260529542))).map Grid.toRows)
private def box36647_2_gram125_run56 : Option (Grid 11) := box36647_2_gram125_run56Rows.map Grid.ofRows
private theorem box36647_2_gram125_run56_eq : (box36647_2_gram125_run48.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a165806561843184926498549154815495628652615260529542)) = box36647_2_gram125_run56 := by decide +kernel

private def box36647_2_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run56.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264))).map Grid.toRows)
private def box36647_2_gram125_run64 : Option (Grid 11) := box36647_2_gram125_run64Rows.map Grid.ofRows
private theorem box36647_2_gram125_run64_eq : (box36647_2_gram125_run56.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264)) = box36647_2_gram125_run64 := by decide +kernel

private def box36647_2_gram125_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run64.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296))).map Grid.toRows)
private def box36647_2_gram125_run72 : Option (Grid 11) := box36647_2_gram125_run72Rows.map Grid.ofRows
private theorem box36647_2_gram125_run72_eq : (box36647_2_gram125_run64.bind (run row36647Orientation.signs 8 0x4083405353824382508240824372408180618210321085a981a9539782964296)) = box36647_2_gram125_run72 := by decide +kernel

private def box36647_2_gram125_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram125_run72.bind (run row36647Orientation.signs 8 0x40834053538243825082408243724081))).map Grid.toRows)
private def box36647_2_gram125_run80 : Option (Grid 11) := box36647_2_gram125_run80Rows.map Grid.ofRows
private theorem box36647_2_gram125_run80_eq : (box36647_2_gram125_run72.bind (run row36647Orientation.signs 8 0x40834053538243825082408243724081)) = box36647_2_gram125_run80 := by decide +kernel

private theorem box36647_2_gram125_run : box36647_2_gram123_right.bind (run row36647Orientation.signs 88 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a6a964986486549154a4524251) = box36647_2_gram125_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a6a964986486549154a4524251 box36647_2_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a9 box36647_2_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a964865491542154 box36647_2_gram125_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6 box36647_2_gram125_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a57195618486548254915481542154769295626152 box36647_2_gram125_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184 box36647_2_gram125_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a96140515021 box36647_2_gram125_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a165806561843184926498549154815495628652615260529542 box36647_2_gram125_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264 box36647_2_gram125_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x4083405353824382508240824372408180618210321085a981a9539782964296 box36647_2_gram125_run72_eq (box36647_2_gram125_run80_eq))))))))))

def box36647_2_gram125 : Tree 11 := .close 88 0x4083405353824382508240824372408180618210321085a981a9539782964296927686a57495a1658065618431849264985491548154956286526152605295428542504293a192a17691a961405150213120321082a64296927686a571956184865482549154815421547692956261529542854292a1a9618541312081a982a6429686a592a46184a9648654915421549562a4526152854292a14251854181a921a982a6a964986486549154a4524251
private theorem box36647_2_gram125_checked : box36647_2_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram123_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram125_run (by decide +kernel)

def box36647_2_gram123 : Tree 11 := .split 31 0x21a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452425121a9429692a1a96491549276a26595647652 4 5 (79303983267751) box36647_2_gram124 box36647_2_gram125
private theorem box36647_2_gram123_checked : box36647_2_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram117_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram123_run box36647_2_gram123_left_eq box36647_2_gram123_right_eq box36647_2_gram124_checked box36647_2_gram125_checked

def box36647_2_gram117 : Tree 11 := .split 3 0x9864a4968694 5 6 (118038431887946) box36647_2_gram118 box36647_2_gram123
private theorem box36647_2_gram117_checked : box36647_2_gram117.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram116_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram117_run box36647_2_gram117_left_eq box36647_2_gram117_right_eq box36647_2_gram118_checked box36647_2_gram123_checked

private theorem box36647_2_gram126_run : box36647_2_gram116_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram116_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram116_right

private def box36647_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram116_right 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram126_left : Option (Grid 11) := box36647_2_gram126_leftRows.map Grid.ofRows
private theorem box36647_2_gram126_left_eq : splitChild? row36647Orientation.signs box36647_2_gram116_right 0 0 5 6 (118038431887946) false = box36647_2_gram126_left := by decide +kernel

private def box36647_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram116_right 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram126_right : Option (Grid 11) := box36647_2_gram126_rightRows.map Grid.ofRows
private theorem box36647_2_gram126_right_eq : splitChild? row36647Orientation.signs box36647_2_gram116_right 0 0 5 6 (118038431887946) true = box36647_2_gram126_right := by decide +kernel

private def box36647_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram126_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_2_gram127_run0 : Option (Grid 11) := box36647_2_gram127_run0Rows.map Grid.ofRows
private theorem box36647_2_gram127_run0_eq : (box36647_2_gram126_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_2_gram127_run0 := by decide +kernel

private def box36647_2_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram127_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_2_gram127_run8 : Option (Grid 11) := box36647_2_gram127_run8Rows.map Grid.ofRows
private theorem box36647_2_gram127_run8_eq : (box36647_2_gram127_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_2_gram127_run8 := by decide +kernel

private theorem box36647_2_gram127_run : box36647_2_gram126_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_2_gram127_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_2_gram127_run0_eq (box36647_2_gram127_run8_eq)

def box36647_2_gram127 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_2_gram127_checked : box36647_2_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram126_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram127_run (by decide +kernel)

private def box36647_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram126_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a9649154a4526152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_2_gram128_run0 : Option (Grid 11) := box36647_2_gram128_run0Rows.map Grid.ofRows
private theorem box36647_2_gram128_run0_eq : (box36647_2_gram126_right.bind (run row36647Orientation.signs 8 0xa964a452429692a1a9649154a4526152425142a6927621a5a26595647652)) = box36647_2_gram128_run0 := by decide +kernel

private def box36647_2_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram128_run0.bind (run row36647Orientation.signs 7 0xa964a452429692a1a9649154a452))).map Grid.toRows)
private def box36647_2_gram128_run8 : Option (Grid 11) := box36647_2_gram128_run8Rows.map Grid.ofRows
private theorem box36647_2_gram128_run8_eq : (box36647_2_gram128_run0.bind (run row36647Orientation.signs 7 0xa964a452429692a1a9649154a452)) = box36647_2_gram128_run8 := by decide +kernel

private theorem box36647_2_gram128_run : box36647_2_gram126_right.bind (run row36647Orientation.signs 15 0xa964a452429692a1a9649154a4526152425142a6927621a5a26595647652) = box36647_2_gram128_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa964a452429692a1a9649154a4526152425142a6927621a5a26595647652 box36647_2_gram128_run0_eq (box36647_2_gram128_run8_eq)

private def box36647_2_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram128_run8 0 0 4 5 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram128_left : Option (Grid 11) := box36647_2_gram128_leftRows.map Grid.ofRows
private theorem box36647_2_gram128_left_eq : splitChild? row36647Orientation.signs box36647_2_gram128_run8 0 0 4 5 (79303983267751) false = box36647_2_gram128_left := by decide +kernel

private def box36647_2_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram128_run8 0 0 4 5 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram128_right : Option (Grid 11) := box36647_2_gram128_rightRows.map Grid.ofRows
private theorem box36647_2_gram128_right_eq : splitChild? row36647Orientation.signs box36647_2_gram128_run8 0 0 4 5 (79303983267751) true = box36647_2_gram128_right := by decide +kernel

private def box36647_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram128_left.bind (run row36647Orientation.signs 4 0x5264645265424265))).map Grid.toRows)
private def box36647_2_gram129_run0 : Option (Grid 11) := box36647_2_gram129_run0Rows.map Grid.ofRows
private theorem box36647_2_gram129_run0_eq : (box36647_2_gram128_left.bind (run row36647Orientation.signs 4 0x5264645265424265)) = box36647_2_gram129_run0 := by decide +kernel

private theorem box36647_2_gram129_run : box36647_2_gram128_left.bind (run row36647Orientation.signs 4 0x5264645265424265) = box36647_2_gram129_run0 :=
  box36647_2_gram129_run0_eq

def box36647_2_gram129 : Tree 11 := .close 4 0x5264645265424265
private theorem box36647_2_gram129_checked : box36647_2_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram128_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram129_run (by decide +kernel)

private def box36647_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram128_right.bind (run row36647Orientation.signs 8 0x4251429692a42154a462a452a961425121a942966194a9649154a45292a14251))).map Grid.toRows)
private def box36647_2_gram130_run0 : Option (Grid 11) := box36647_2_gram130_run0Rows.map Grid.ofRows
private theorem box36647_2_gram130_run0_eq : (box36647_2_gram128_right.bind (run row36647Orientation.signs 8 0x4251429692a42154a462a452a961425121a942966194a9649154a45292a14251)) = box36647_2_gram130_run0 := by decide +kernel

private def box36647_2_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram130_run0.bind (run row36647Orientation.signs 8 0x4251429692a42154a462a452a9614251))).map Grid.toRows)
private def box36647_2_gram130_run8 : Option (Grid 11) := box36647_2_gram130_run8Rows.map Grid.ofRows
private theorem box36647_2_gram130_run8_eq : (box36647_2_gram130_run0.bind (run row36647Orientation.signs 8 0x4251429692a42154a462a452a9614251)) = box36647_2_gram130_run8 := by decide +kernel

private theorem box36647_2_gram130_run : box36647_2_gram128_right.bind (run row36647Orientation.signs 16 0x4251429692a42154a462a452a961425121a942966194a9649154a45292a14251) = box36647_2_gram130_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4251429692a42154a462a452a961425121a942966194a9649154a45292a14251 box36647_2_gram130_run0_eq (box36647_2_gram130_run8_eq)

def box36647_2_gram130 : Tree 11 := .close 16 0x4251429692a42154a462a452a961425121a942966194a9649154a45292a14251
private theorem box36647_2_gram130_checked : box36647_2_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram130_run (by decide +kernel)

def box36647_2_gram128 : Tree 11 := .split 15 0xa964a452429692a1a9649154a4526152425142a6927621a5a26595647652 4 5 (79303983267751) box36647_2_gram129 box36647_2_gram130
private theorem box36647_2_gram128_checked : box36647_2_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram128_run box36647_2_gram128_left_eq box36647_2_gram128_right_eq box36647_2_gram129_checked box36647_2_gram130_checked

def box36647_2_gram126 : Tree 11 := .split 0 0x0 5 6 (118038431887946) box36647_2_gram127 box36647_2_gram128
private theorem box36647_2_gram126_checked : box36647_2_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram116_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram126_run box36647_2_gram126_left_eq box36647_2_gram126_right_eq box36647_2_gram127_checked box36647_2_gram128_checked

def box36647_2_gram116 : Tree 11 := .split 0 0x0 4 6 (-169684363381541) box36647_2_gram117 box36647_2_gram126
private theorem box36647_2_gram116_checked : box36647_2_gram116.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram100_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram116_run box36647_2_gram116_left_eq box36647_2_gram116_right_eq box36647_2_gram117_checked box36647_2_gram126_checked

def box36647_2_gram100 : Tree 11 := .split 1 0xa496 4 5 (66392500394353) box36647_2_gram101 box36647_2_gram116
private theorem box36647_2_gram100_checked : box36647_2_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram100_run box36647_2_gram100_left_eq box36647_2_gram100_right_eq box36647_2_gram101_checked box36647_2_gram116_checked

private def box36647_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram99_right.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_2_gram131_run0 : Option (Grid 11) := box36647_2_gram131_run0Rows.map Grid.ofRows
private theorem box36647_2_gram131_run0_eq : (box36647_2_gram99_right.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_2_gram131_run0 := by decide +kernel

private theorem box36647_2_gram131_run : box36647_2_gram99_right.bind (run row36647Orientation.signs 1 0x42a6) = box36647_2_gram131_run0 :=
  box36647_2_gram131_run0_eq

private def box36647_2_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram131_run0 0 0 4 5 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram131_left : Option (Grid 11) := box36647_2_gram131_leftRows.map Grid.ofRows
private theorem box36647_2_gram131_left_eq : splitChild? row36647Orientation.signs box36647_2_gram131_run0 0 0 4 5 (66392500394353) false = box36647_2_gram131_left := by decide +kernel

private def box36647_2_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram131_run0 0 0 4 5 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram131_right : Option (Grid 11) := box36647_2_gram131_rightRows.map Grid.ofRows
private theorem box36647_2_gram131_right_eq : splitChild? row36647Orientation.signs box36647_2_gram131_run0 0 0 4 5 (66392500394353) true = box36647_2_gram131_right := by decide +kernel

private def box36647_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram131_left.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6645242a6645242a6645242a664524251))).map Grid.toRows)
private def box36647_2_gram132_run0 : Option (Grid 11) := box36647_2_gram132_run0Rows.map Grid.ofRows
private theorem box36647_2_gram132_run0_eq : (box36647_2_gram131_left.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6645242a6645242a6645242a664524251)) = box36647_2_gram132_run0 := by decide +kernel

private def box36647_2_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run0.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6))).map Grid.toRows)
private def box36647_2_gram132_run8 : Option (Grid 11) := box36647_2_gram132_run8Rows.map Grid.ofRows
private theorem box36647_2_gram132_run8_eq : (box36647_2_gram132_run0.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6)) = box36647_2_gram132_run8 := by decide +kernel

private def box36647_2_gram132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run8.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a661949564))).map Grid.toRows)
private def box36647_2_gram132_run16 : Option (Grid 11) := box36647_2_gram132_run16Rows.map Grid.ofRows
private theorem box36647_2_gram132_run16_eq : (box36647_2_gram132_run8.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a661949564)) = box36647_2_gram132_run16 := by decide +kernel

private def box36647_2_gram132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run16.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194))).map Grid.toRows)
private def box36647_2_gram132_run24 : Option (Grid 11) := box36647_2_gram132_run24Rows.map Grid.ofRows
private theorem box36647_2_gram132_run24_eq : (box36647_2_gram132_run16.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194)) = box36647_2_gram132_run24 := by decide +kernel

private def box36647_2_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run24.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6))).map Grid.toRows)
private def box36647_2_gram132_run32 : Option (Grid 11) := box36647_2_gram132_run32Rows.map Grid.ofRows
private theorem box36647_2_gram132_run32_eq : (box36647_2_gram132_run24.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6)) = box36647_2_gram132_run32 := by decide +kernel

private def box36647_2_gram132_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run32.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a6))).map Grid.toRows)
private def box36647_2_gram132_run40 : Option (Grid 11) := box36647_2_gram132_run40Rows.map Grid.ofRows
private theorem box36647_2_gram132_run40_eq : (box36647_2_gram132_run32.bind (run row36647Orientation.signs 8 0x42a621a6619491546452425142a621a66194956491546452425142a6)) = box36647_2_gram132_run40 := by decide +kernel

private def box36647_2_gram132_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_run40.bind (run row36647Orientation.signs 6 0x42a621a66194915464524251))).map Grid.toRows)
private def box36647_2_gram132_run48 : Option (Grid 11) := box36647_2_gram132_run48Rows.map Grid.ofRows
private theorem box36647_2_gram132_run48_eq : (box36647_2_gram132_run40.bind (run row36647Orientation.signs 6 0x42a621a66194915464524251)) = box36647_2_gram132_run48 := by decide +kernel

private theorem box36647_2_gram132_run : box36647_2_gram131_left.bind (run row36647Orientation.signs 54 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6645242a6645242a6645242a664524251) = box36647_2_gram132_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6645242a6645242a6645242a664524251 box36647_2_gram132_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6 box36647_2_gram132_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a661949564 box36647_2_gram132_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194 box36647_2_gram132_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6 box36647_2_gram132_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x42a621a6619491546452425142a621a66194956491546452425142a6 box36647_2_gram132_run40_eq (box36647_2_gram132_run48_eq))))))

private def box36647_2_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram132_run48 0 0 5 6 (118038431887946) false).map Grid.toRows)
private def box36647_2_gram132_left : Option (Grid 11) := box36647_2_gram132_leftRows.map Grid.ofRows
private theorem box36647_2_gram132_left_eq : splitChild? row36647Orientation.signs box36647_2_gram132_run48 0 0 5 6 (118038431887946) false = box36647_2_gram132_left := by decide +kernel

private def box36647_2_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram132_run48 0 0 5 6 (118038431887946) true).map Grid.toRows)
private def box36647_2_gram132_right : Option (Grid 11) := box36647_2_gram132_rightRows.map Grid.ofRows
private theorem box36647_2_gram132_right_eq : splitChild? row36647Orientation.signs box36647_2_gram132_run48 0 0 5 6 (118038431887946) true = box36647_2_gram132_right := by decide +kernel

private def box36647_2_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_left.bind (run row36647Orientation.signs 5 0x42655462645265424251))).map Grid.toRows)
private def box36647_2_gram133_run0 : Option (Grid 11) := box36647_2_gram133_run0Rows.map Grid.ofRows
private theorem box36647_2_gram133_run0_eq : (box36647_2_gram132_left.bind (run row36647Orientation.signs 5 0x42655462645265424251)) = box36647_2_gram133_run0 := by decide +kernel

private theorem box36647_2_gram133_run : box36647_2_gram132_left.bind (run row36647Orientation.signs 5 0x42655462645265424251) = box36647_2_gram133_run0 :=
  box36647_2_gram133_run0_eq

def box36647_2_gram133 : Tree 11 := .close 5 0x42655462645265424251
private theorem box36647_2_gram133_checked : box36647_2_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram132_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram133_run (by decide +kernel)

private def box36647_2_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram132_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_2_gram134_run0 : Option (Grid 11) := box36647_2_gram134_run0Rows.map Grid.ofRows
private theorem box36647_2_gram134_run0_eq : (box36647_2_gram132_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_2_gram134_run0 := by decide +kernel

private theorem box36647_2_gram134_run : box36647_2_gram132_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265) = box36647_2_gram134_run0 :=
  box36647_2_gram134_run0_eq

def box36647_2_gram134 : Tree 11 := .close 4 0x425121a5a2654265
private theorem box36647_2_gram134_checked : box36647_2_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram134_run (by decide +kernel)

def box36647_2_gram132 : Tree 11 := .split 54 0x42a621a6619491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a66194956491546452425142a621a6619495649154645242a69564645242a6645242a6645242a6645242a6645242a664524251 5 6 (118038431887946) box36647_2_gram133 box36647_2_gram134
private theorem box36647_2_gram132_checked : box36647_2_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram131_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram132_run box36647_2_gram132_left_eq box36647_2_gram132_right_eq box36647_2_gram133_checked box36647_2_gram134_checked

private theorem box36647_2_gram135_run : box36647_2_gram131_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram131_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram131_right

private def box36647_2_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram131_right 0 0 4 6 (-118038431887948) false).map Grid.toRows)
private def box36647_2_gram135_left : Option (Grid 11) := box36647_2_gram135_leftRows.map Grid.ofRows
private theorem box36647_2_gram135_left_eq : splitChild? row36647Orientation.signs box36647_2_gram131_right 0 0 4 6 (-118038431887948) false = box36647_2_gram135_left := by decide +kernel

private def box36647_2_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram131_right 0 0 4 6 (-118038431887948) true).map Grid.toRows)
private def box36647_2_gram135_right : Option (Grid 11) := box36647_2_gram135_rightRows.map Grid.ofRows
private theorem box36647_2_gram135_right_eq : splitChild? row36647Orientation.signs box36647_2_gram131_right 0 0 4 6 (-118038431887948) true = box36647_2_gram135_right := by decide +kernel

private def box36647_2_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram135_left.bind (run row36647Orientation.signs 8 0x42656542425142a621a6a2656542425121a66194915442a69564))).map Grid.toRows)
private def box36647_2_gram136_run0 : Option (Grid 11) := box36647_2_gram136_run0Rows.map Grid.ofRows
private theorem box36647_2_gram136_run0_eq : (box36647_2_gram135_left.bind (run row36647Orientation.signs 8 0x42656542425142a621a6a2656542425121a66194915442a69564)) = box36647_2_gram136_run0 := by decide +kernel

private def box36647_2_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram136_run0.bind (run row36647Orientation.signs 5 0x42656542425142a621a6))).map Grid.toRows)
private def box36647_2_gram136_run8 : Option (Grid 11) := box36647_2_gram136_run8Rows.map Grid.ofRows
private theorem box36647_2_gram136_run8_eq : (box36647_2_gram136_run0.bind (run row36647Orientation.signs 5 0x42656542425142a621a6)) = box36647_2_gram136_run8 := by decide +kernel

private theorem box36647_2_gram136_run : box36647_2_gram135_left.bind (run row36647Orientation.signs 13 0x42656542425142a621a6a2656542425121a66194915442a69564) = box36647_2_gram136_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42656542425142a621a6a2656542425121a66194915442a69564 box36647_2_gram136_run0_eq (box36647_2_gram136_run8_eq)

def box36647_2_gram136 : Tree 11 := .close 13 0x42656542425142a621a6a2656542425121a66194915442a69564
private theorem box36647_2_gram136_checked : box36647_2_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram135_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram136_run (by decide +kernel)

private def box36647_2_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram135_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465))).map Grid.toRows)
private def box36647_2_gram137_run0 : Option (Grid 11) := box36647_2_gram137_run0Rows.map Grid.ofRows
private theorem box36647_2_gram137_run0_eq : (box36647_2_gram135_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465)) = box36647_2_gram137_run0 := by decide +kernel

private theorem box36647_2_gram137_run : box36647_2_gram135_right.bind (run row36647Orientation.signs 4 0x6542425142a6a465) = box36647_2_gram137_run0 :=
  box36647_2_gram137_run0_eq

def box36647_2_gram137 : Tree 11 := .close 4 0x6542425142a6a465
private theorem box36647_2_gram137_checked : box36647_2_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram135_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram137_run (by decide +kernel)

def box36647_2_gram135 : Tree 11 := .split 0 0x0 4 6 (-118038431887948) box36647_2_gram136 box36647_2_gram137
private theorem box36647_2_gram135_checked : box36647_2_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram131_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram135_run box36647_2_gram135_left_eq box36647_2_gram135_right_eq box36647_2_gram136_checked box36647_2_gram137_checked

def box36647_2_gram131 : Tree 11 := .split 1 0x42a6 4 5 (66392500394353) box36647_2_gram132 box36647_2_gram135
private theorem box36647_2_gram131_checked : box36647_2_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram99_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram131_run box36647_2_gram131_left_eq box36647_2_gram131_right_eq box36647_2_gram132_checked box36647_2_gram135_checked

def box36647_2_gram99 : Tree 11 := .split 0 0x0 4 6 (-143861397634744) box36647_2_gram100 box36647_2_gram131
theorem box36647_2_gram99_checked : box36647_2_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram65_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram99_run box36647_2_gram99_left_eq box36647_2_gram99_right_eq box36647_2_gram100_checked box36647_2_gram131_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
