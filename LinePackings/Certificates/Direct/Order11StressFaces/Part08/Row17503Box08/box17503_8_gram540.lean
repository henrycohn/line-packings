module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram520_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_8_gram540_run0 : Option (Grid 11) := box17503_8_gram540_run0Rows.map Grid.ofRows
private theorem box17503_8_gram540_run0_eq : (box17503_8_gram520_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_8_gram540_run0 := by decide +kernel

private theorem box17503_8_gram540_run : box17503_8_gram520_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_8_gram540_run0 :=
  box17503_8_gram540_run0_eq

private def box17503_8_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram540_run0 0 0 8 10 (-122349429750259) false).map Grid.toRows)
private def box17503_8_gram540_left : Option (Grid 11) := box17503_8_gram540_leftRows.map Grid.ofRows
private theorem box17503_8_gram540_left_eq : splitChild? row17503Orientation.signs box17503_8_gram540_run0 0 0 8 10 (-122349429750259) false = box17503_8_gram540_left := by decide +kernel

private def box17503_8_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram540_run0 0 0 8 10 (-122349429750259) true).map Grid.toRows)
private def box17503_8_gram540_right : Option (Grid 11) := box17503_8_gram540_rightRows.map Grid.ofRows
private theorem box17503_8_gram540_right_eq : splitChild? row17503Orientation.signs box17503_8_gram540_run0 0 0 8 10 (-122349429750259) true = box17503_8_gram540_right := by decide +kernel

private def box17503_8_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram540_left.bind (run row17503Orientation.signs 8 0x90a4a981408182a5a28591a484a1a981))).map Grid.toRows)
private def box17503_8_gram541_run0 : Option (Grid 11) := box17503_8_gram541_run0Rows.map Grid.ofRows
private theorem box17503_8_gram541_run0_eq : (box17503_8_gram540_left.bind (run row17503Orientation.signs 8 0x90a4a981408182a5a28591a484a1a981)) = box17503_8_gram541_run0 := by decide +kernel

private theorem box17503_8_gram541_run : box17503_8_gram540_left.bind (run row17503Orientation.signs 8 0x90a4a981408182a5a28591a484a1a981) = box17503_8_gram541_run0 :=
  box17503_8_gram541_run0_eq

private def box17503_8_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram541_run0 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram541_left : Option (Grid 11) := box17503_8_gram541_leftRows.map Grid.ofRows
private theorem box17503_8_gram541_left_eq : splitChild? row17503Orientation.signs box17503_8_gram541_run0 0 0 1 8 (75712822480597) false = box17503_8_gram541_left := by decide +kernel

private def box17503_8_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram541_run0 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram541_right : Option (Grid 11) := box17503_8_gram541_rightRows.map Grid.ofRows
private theorem box17503_8_gram541_right_eq : splitChild? row17503Orientation.signs box17503_8_gram541_run0 0 0 1 8 (75712822480597) true = box17503_8_gram541_right := by decide +kernel

private def box17503_8_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram541_left.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321218053a891a484a1a981a38170818031))).map Grid.toRows)
private def box17503_8_gram542_run0 : Option (Grid 11) := box17503_8_gram542_run0Rows.map Grid.ofRows
private theorem box17503_8_gram542_run0_eq : (box17503_8_gram541_left.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321218053a891a484a1a981a38170818031)) = box17503_8_gram542_run0 := by decide +kernel

private def box17503_8_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run0.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321))).map Grid.toRows)
private def box17503_8_gram542_run8 : Option (Grid 11) := box17503_8_gram542_run8Rows.map Grid.ofRows
private theorem box17503_8_gram542_run8_eq : (box17503_8_gram542_run0.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321)) = box17503_8_gram542_run8 := by decide +kernel

private def box17503_8_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run8.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a253))).map Grid.toRows)
private def box17503_8_gram542_run16 : Option (Grid 11) := box17503_8_gram542_run16Rows.map Grid.ofRows
private theorem box17503_8_gram542_run16_eq : (box17503_8_gram542_run8.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a253)) = box17503_8_gram542_run16 := by decide +kernel

private def box17503_8_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run16.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a8))).map Grid.toRows)
private def box17503_8_gram542_run24 : Option (Grid 11) := box17503_8_gram542_run24Rows.map Grid.ofRows
private theorem box17503_8_gram542_run24_eq : (box17503_8_gram542_run16.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a8)) = box17503_8_gram542_run24 := by decide +kernel

private def box17503_8_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run24.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a3))).map Grid.toRows)
private def box17503_8_gram542_run32 : Option (Grid 11) := box17503_8_gram542_run32Rows.map Grid.ofRows
private theorem box17503_8_gram542_run32_eq : (box17503_8_gram542_run24.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a3)) = box17503_8_gram542_run32 := by decide +kernel

private def box17503_8_gram542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run32.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a25390526052))).map Grid.toRows)
private def box17503_8_gram542_run40 : Option (Grid 11) := box17503_8_gram542_run40Rows.map Grid.ofRows
private theorem box17503_8_gram542_run40_eq : (box17503_8_gram542_run32.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a25390526052)) = box17503_8_gram542_run40 := by decide +kernel

private def box17503_8_gram542_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run40.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a980))).map Grid.toRows)
private def box17503_8_gram542_run48 : Option (Grid 11) := box17503_8_gram542_run48Rows.map Grid.ofRows
private theorem box17503_8_gram542_run48_eq : (box17503_8_gram542_run40.bind (run row17503Orientation.signs 8 0x53a891a482a3a253905292819081a321a980)) = box17503_8_gram542_run48 := by decide +kernel

private def box17503_8_gram542_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_run48.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_8_gram542_run56 : Option (Grid 11) := box17503_8_gram542_run56Rows.map Grid.ofRows
private theorem box17503_8_gram542_run56_eq : (box17503_8_gram542_run48.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_8_gram542_run56 := by decide +kernel

private theorem box17503_8_gram542_run : box17503_8_gram541_left.bind (run row17503Orientation.signs 57 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321218053a891a484a1a981a38170818031) = box17503_8_gram542_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321218053a891a484a1a981a38170818031 box17503_8_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321 box17503_8_gram542_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a253 box17503_8_gram542_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a8 box17503_8_gram542_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a3 box17503_8_gram542_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a25390526052 box17503_8_gram542_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x53a891a482a3a253905292819081a321a980 box17503_8_gram542_run48_eq (box17503_8_gram542_run56_eq)))))))

private def box17503_8_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram542_run56 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram542_left : Option (Grid 11) := box17503_8_gram542_leftRows.map Grid.ofRows
private theorem box17503_8_gram542_left_eq : splitChild? row17503Orientation.signs box17503_8_gram542_run56 0 0 1 10 (185463671228634) false = box17503_8_gram542_left := by decide +kernel

private def box17503_8_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram542_run56 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram542_right : Option (Grid 11) := box17503_8_gram542_rightRows.map Grid.ofRows
private theorem box17503_8_gram542_right_eq : splitChild? row17503Orientation.signs box17503_8_gram542_run56 0 0 1 10 (185463671228634) true = box17503_8_gram542_right := by decide +kernel

private def box17503_8_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a253905292a142a1a071a321a980918021803210))).map Grid.toRows)
private def box17503_8_gram543_run0 : Option (Grid 11) := box17503_8_gram543_run0Rows.map Grid.ofRows
private theorem box17503_8_gram543_run0_eq : (box17503_8_gram542_left.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a253905292a142a1a071a321a980918021803210)) = box17503_8_gram543_run0 := by decide +kernel

private def box17503_8_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram543_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a2539052))).map Grid.toRows)
private def box17503_8_gram543_run8 : Option (Grid 11) := box17503_8_gram543_run8Rows.map Grid.ofRows
private theorem box17503_8_gram543_run8_eq : (box17503_8_gram543_run0.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a2539052)) = box17503_8_gram543_run8 := by decide +kernel

private def box17503_8_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram543_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a980))).map Grid.toRows)
private def box17503_8_gram543_run16 : Option (Grid 11) := box17503_8_gram543_run16Rows.map Grid.ofRows
private theorem box17503_8_gram543_run16_eq : (box17503_8_gram543_run8.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a980)) = box17503_8_gram543_run16 := by decide +kernel

private def box17503_8_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram543_run16.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a9418490428091806120))).map Grid.toRows)
private def box17503_8_gram543_run24 : Option (Grid 11) := box17503_8_gram543_run24Rows.map Grid.ofRows
private theorem box17503_8_gram543_run24_eq : (box17503_8_gram543_run16.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480642040818671a9418490428091806120)) = box17503_8_gram543_run24 := by decide +kernel

private def box17503_8_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram543_run24.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480))).map Grid.toRows)
private def box17503_8_gram543_run32 : Option (Grid 11) := box17503_8_gram543_run32Rows.map Grid.ofRows
private theorem box17503_8_gram543_run32_eq : (box17503_8_gram543_run24.bind (run row17503Orientation.signs 8 0x82919281218082408420429691a46480)) = box17503_8_gram543_run32 := by decide +kernel

private theorem box17503_8_gram543_run : box17503_8_gram542_left.bind (run row17503Orientation.signs 40 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a253905292a142a1a071a321a980918021803210) = box17503_8_gram543_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a253905292a142a1a071a321a980918021803210 box17503_8_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a2539052 box17503_8_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a980 box17503_8_gram543_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x82919281218082408420429691a46480642040818671a9418490428091806120 box17503_8_gram543_run24_eq (box17503_8_gram543_run32_eq))))

def box17503_8_gram543 : Tree 11 := .close 40 0x82919281218082408420429691a46480642040818671a941849042809180612087a39052605292a14081a3218490a9809180218050a891a4619482a3a253905292a142a1a071a321a980918021803210
private theorem box17503_8_gram543_checked : box17503_8_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram542_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram543_run (by decide +kernel)

private def box17503_8_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram542_right.bind (run row17503Orientation.signs 8 0xa142218082404296648086a787a184a1))).map Grid.toRows)
private def box17503_8_gram544_run0 : Option (Grid 11) := box17503_8_gram544_run0Rows.map Grid.ofRows
private theorem box17503_8_gram544_run0_eq : (box17503_8_gram542_right.bind (run row17503Orientation.signs 8 0xa142218082404296648086a787a184a1)) = box17503_8_gram544_run0 := by decide +kernel

private theorem box17503_8_gram544_run : box17503_8_gram542_right.bind (run row17503Orientation.signs 8 0xa142218082404296648086a787a184a1) = box17503_8_gram544_run0 :=
  box17503_8_gram544_run0_eq

def box17503_8_gram544 : Tree 11 := .close 8 0xa142218082404296648086a787a184a1
private theorem box17503_8_gram544_checked : box17503_8_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram542_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram544_run (by decide +kernel)

def box17503_8_gram542 : Tree 11 := .split 57 0x53a891a482a3a253905292819081a321a9802180321053a891a482a3a253905260529281a321a9802180321053a850a895a382a35083a2539081a3212180321053a891a482a3a253a321218092a382a3a2539381a9804210321090814081a071a321218053a891a484a1a981a38170818031 1 10 (185463671228634) box17503_8_gram543 box17503_8_gram544
private theorem box17503_8_gram542_checked : box17503_8_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram541_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram542_run box17503_8_gram542_left_eq box17503_8_gram542_right_eq box17503_8_gram543_checked box17503_8_gram544_checked

private def box17503_8_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram541_right.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a891a4718387a184a1a981a381a0818031))).map Grid.toRows)
private def box17503_8_gram545_run0 : Option (Grid 11) := box17503_8_gram545_run0Rows.map Grid.ofRows
private theorem box17503_8_gram545_run0_eq : (box17503_8_gram541_right.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a891a4718387a184a1a981a381a0818031)) = box17503_8_gram545_run0 := by decide +kernel

private def box17503_8_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run0.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a8))).map Grid.toRows)
private def box17503_8_gram545_run8 : Option (Grid 11) := box17503_8_gram545_run8Rows.map Grid.ofRows
private theorem box17503_8_gram545_run8_eq : (box17503_8_gram545_run0.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a8)) = box17503_8_gram545_run8 := by decide +kernel

private def box17503_8_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run8.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a980))).map Grid.toRows)
private def box17503_8_gram545_run16 : Option (Grid 11) := box17503_8_gram545_run16Rows.map Grid.ofRows
private theorem box17503_8_gram545_run16_eq : (box17503_8_gram545_run8.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a980)) = box17503_8_gram545_run16 := by decide +kernel

private def box17503_8_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run16.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a321))).map Grid.toRows)
private def box17503_8_gram545_run24 : Option (Grid 11) := box17503_8_gram545_run24Rows.map Grid.ofRows
private theorem box17503_8_gram545_run24_eq : (box17503_8_gram545_run16.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a321)) = box17503_8_gram545_run24 := by decide +kernel

private def box17503_8_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run24.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a8))).map Grid.toRows)
private def box17503_8_gram545_run32 : Option (Grid 11) := box17503_8_gram545_run32Rows.map Grid.ofRows
private theorem box17503_8_gram545_run32_eq : (box17503_8_gram545_run24.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a8)) = box17503_8_gram545_run32 := by decide +kernel

private def box17503_8_gram545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run32.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a253))).map Grid.toRows)
private def box17503_8_gram545_run40 : Option (Grid 11) := box17503_8_gram545_run40Rows.map Grid.ofRows
private theorem box17503_8_gram545_run40_eq : (box17503_8_gram545_run32.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a253)) = box17503_8_gram545_run40 := by decide +kernel

private def box17503_8_gram545_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run40.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271))).map Grid.toRows)
private def box17503_8_gram545_run48 : Option (Grid 11) := box17503_8_gram545_run48Rows.map Grid.ofRows
private theorem box17503_8_gram545_run48_eq : (box17503_8_gram545_run40.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271)) = box17503_8_gram545_run48 := by decide +kernel

private def box17503_8_gram545_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run48.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a321))).map Grid.toRows)
private def box17503_8_gram545_run56 : Option (Grid 11) := box17503_8_gram545_run56Rows.map Grid.ofRows
private theorem box17503_8_gram545_run56_eq : (box17503_8_gram545_run48.bind (run row17503Orientation.signs 8 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a321)) = box17503_8_gram545_run56 := by decide +kernel

private def box17503_8_gram545_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_run56.bind (run row17503Orientation.signs 7 0x53a891a482a3a253a321a9802180))).map Grid.toRows)
private def box17503_8_gram545_run64 : Option (Grid 11) := box17503_8_gram545_run64Rows.map Grid.ofRows
private theorem box17503_8_gram545_run64_eq : (box17503_8_gram545_run56.bind (run row17503Orientation.signs 7 0x53a891a482a3a253a321a9802180)) = box17503_8_gram545_run64 := by decide +kernel

private theorem box17503_8_gram545_run : box17503_8_gram541_right.bind (run row17503Orientation.signs 71 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a891a4718387a184a1a981a381a0818031) = box17503_8_gram545_run64 :=
  run_from_eq row17503Orientation.signs 8 63 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a891a4718387a184a1a981a381a0818031 box17503_8_gram545_run0_eq (run_from_eq row17503Orientation.signs 8 55 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a8 box17503_8_gram545_run8_eq (run_from_eq row17503Orientation.signs 8 47 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a980 box17503_8_gram545_run16_eq (run_from_eq row17503Orientation.signs 8 39 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a321 box17503_8_gram545_run24_eq (run_from_eq row17503Orientation.signs 8 31 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a8 box17503_8_gram545_run32_eq (run_from_eq row17503Orientation.signs 8 23 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a253 box17503_8_gram545_run40_eq (run_from_eq row17503Orientation.signs 8 15 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271 box17503_8_gram545_run48_eq (run_from_eq row17503Orientation.signs 8 7 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a321 box17503_8_gram545_run56_eq (box17503_8_gram545_run64_eq))))))))

private def box17503_8_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram545_run64 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram545_left : Option (Grid 11) := box17503_8_gram545_leftRows.map Grid.ofRows
private theorem box17503_8_gram545_left_eq : splitChild? row17503Orientation.signs box17503_8_gram545_run64 0 0 1 10 (185463671228634) false = box17503_8_gram545_left := by decide +kernel

private def box17503_8_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram545_run64 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram545_right : Option (Grid 11) := box17503_8_gram545_rightRows.map Grid.ofRows
private theorem box17503_8_gram545_right_eq : splitChild? row17503Orientation.signs box17503_8_gram545_run64 0 0 1 10 (185463671228634) true = box17503_8_gram545_right := by decide +kernel

private def box17503_8_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_left.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a482a3a253905292a1a981a32121803210))).map Grid.toRows)
private def box17503_8_gram546_run0 : Option (Grid 11) := box17503_8_gram546_run0Rows.map Grid.ofRows
private theorem box17503_8_gram546_run0_eq : (box17503_8_gram545_left.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a482a3a253905292a1a981a32121803210)) = box17503_8_gram546_run0 := by decide +kernel

private def box17503_8_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram546_run0.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4))).map Grid.toRows)
private def box17503_8_gram546_run8 : Option (Grid 11) := box17503_8_gram546_run8Rows.map Grid.ofRows
private theorem box17503_8_gram546_run8_eq : (box17503_8_gram546_run0.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4)) = box17503_8_gram546_run8 := by decide +kernel

private def box17503_8_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram546_run8.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a1))).map Grid.toRows)
private def box17503_8_gram546_run16 : Option (Grid 11) := box17503_8_gram546_run16Rows.map Grid.ofRows
private theorem box17503_8_gram546_run16_eq : (box17503_8_gram546_run8.bind (run row17503Orientation.signs 8 0xa932a29193819231a92191802130321032a921a991a4a253905292a1)) = box17503_8_gram546_run16 := by decide +kernel

private def box17503_8_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram546_run16.bind (run row17503Orientation.signs 6 0xa932a29193819231a9219180))).map Grid.toRows)
private def box17503_8_gram546_run24 : Option (Grid 11) := box17503_8_gram546_run24Rows.map Grid.ofRows
private theorem box17503_8_gram546_run24_eq : (box17503_8_gram546_run16.bind (run row17503Orientation.signs 6 0xa932a29193819231a9219180)) = box17503_8_gram546_run24 := by decide +kernel

private theorem box17503_8_gram546_run : box17503_8_gram545_left.bind (run row17503Orientation.signs 30 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a482a3a253905292a1a981a32121803210) = box17503_8_gram546_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a482a3a253905292a1a981a32121803210 box17503_8_gram546_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a4 box17503_8_gram546_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa932a29193819231a92191802130321032a921a991a4a253905292a1 box17503_8_gram546_run16_eq (box17503_8_gram546_run24_eq)))

def box17503_8_gram546 : Tree 11 := .close 30 0xa932a29193819231a92191802130321032a921a991a4a253905292a19381a941a32191802180321053a891a482a3a253905292a1a981a32121803210
private theorem box17503_8_gram546_checked : box17503_8_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram545_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram546_run (by decide +kernel)

private def box17503_8_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram545_right.bind (run row17503Orientation.signs 8 0x906260529081927150a891a4608497837183867387a184a1a981a0814081a031))).map Grid.toRows)
private def box17503_8_gram547_run0 : Option (Grid 11) := box17503_8_gram547_run0Rows.map Grid.ofRows
private theorem box17503_8_gram547_run0_eq : (box17503_8_gram545_right.bind (run row17503Orientation.signs 8 0x906260529081927150a891a4608497837183867387a184a1a981a0814081a031)) = box17503_8_gram547_run0 := by decide +kernel

private def box17503_8_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram547_run0.bind (run row17503Orientation.signs 8 0x906260529081927150a891a460849783))).map Grid.toRows)
private def box17503_8_gram547_run8 : Option (Grid 11) := box17503_8_gram547_run8Rows.map Grid.ofRows
private theorem box17503_8_gram547_run8_eq : (box17503_8_gram547_run0.bind (run row17503Orientation.signs 8 0x906260529081927150a891a460849783)) = box17503_8_gram547_run8 := by decide +kernel

private theorem box17503_8_gram547_run : box17503_8_gram545_right.bind (run row17503Orientation.signs 16 0x906260529081927150a891a4608497837183867387a184a1a981a0814081a031) = box17503_8_gram547_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x906260529081927150a891a4608497837183867387a184a1a981a0814081a031 box17503_8_gram547_run0_eq (box17503_8_gram547_run8_eq)

def box17503_8_gram547 : Tree 11 := .close 16 0x906260529081927150a891a4608497837183867387a184a1a981a0814081a031
private theorem box17503_8_gram547_checked : box17503_8_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram545_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram547_run (by decide +kernel)

def box17503_8_gram545 : Tree 11 := .split 71 0x53a891a482a3a253a321a9802180321053a882a3a253905290819271a3212180321053a8729691a482a3a2539271a321a9802180321053a8729682a3a25390529781928190819271a321218050a882a3a2535043321053a854a354a1a3212180519891a495a382a3a2539781a9803210938143819081a371218053a891a891a4718387a184a1a981a381a0818031 1 10 (185463671228634) box17503_8_gram546 box17503_8_gram547
private theorem box17503_8_gram545_checked : box17503_8_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram541_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram545_run box17503_8_gram545_left_eq box17503_8_gram545_right_eq box17503_8_gram546_checked box17503_8_gram547_checked

def box17503_8_gram541 : Tree 11 := .split 8 0x90a4a981408182a5a28591a484a1a981 1 8 (75712822480597) box17503_8_gram542 box17503_8_gram545
private theorem box17503_8_gram541_checked : box17503_8_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram541_run box17503_8_gram541_left_eq box17503_8_gram541_right_eq box17503_8_gram542_checked box17503_8_gram545_checked

private theorem box17503_8_gram548_run : box17503_8_gram540_right.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram540_right :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram540_right

private def box17503_8_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram540_right 0 0 1 8 (75712822480597) false).map Grid.toRows)
private def box17503_8_gram548_left : Option (Grid 11) := box17503_8_gram548_leftRows.map Grid.ofRows
private theorem box17503_8_gram548_left_eq : splitChild? row17503Orientation.signs box17503_8_gram540_right 0 0 1 8 (75712822480597) false = box17503_8_gram548_left := by decide +kernel

private def box17503_8_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram540_right 0 0 1 8 (75712822480597) true).map Grid.toRows)
private def box17503_8_gram548_right : Option (Grid 11) := box17503_8_gram548_rightRows.map Grid.ofRows
private theorem box17503_8_gram548_right_eq : splitChild? row17503Orientation.signs box17503_8_gram540_right 0 0 1 8 (75712822480597) true = box17503_8_gram548_right := by decide +kernel

private def box17503_8_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram548_left.bind (run row17503Orientation.signs 8 0x9081a28591a482a0a285904182a0a980a25050a891a490a4a981a0814081a07191a484a170818031))).map Grid.toRows)
private def box17503_8_gram549_run0 : Option (Grid 11) := box17503_8_gram549_run0Rows.map Grid.ofRows
private theorem box17503_8_gram549_run0_eq : (box17503_8_gram548_left.bind (run row17503Orientation.signs 8 0x9081a28591a482a0a285904182a0a980a25050a891a490a4a981a0814081a07191a484a170818031)) = box17503_8_gram549_run0 := by decide +kernel

private def box17503_8_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram549_run0.bind (run row17503Orientation.signs 8 0x9081a28591a482a0a285904182a0a980a25050a891a490a4))).map Grid.toRows)
private def box17503_8_gram549_run8 : Option (Grid 11) := box17503_8_gram549_run8Rows.map Grid.ofRows
private theorem box17503_8_gram549_run8_eq : (box17503_8_gram549_run0.bind (run row17503Orientation.signs 8 0x9081a28591a482a0a285904182a0a980a25050a891a490a4)) = box17503_8_gram549_run8 := by decide +kernel

private def box17503_8_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram549_run8.bind (run row17503Orientation.signs 4 0x9081a28591a482a0))).map Grid.toRows)
private def box17503_8_gram549_run16 : Option (Grid 11) := box17503_8_gram549_run16Rows.map Grid.ofRows
private theorem box17503_8_gram549_run16_eq : (box17503_8_gram549_run8.bind (run row17503Orientation.signs 4 0x9081a28591a482a0)) = box17503_8_gram549_run16 := by decide +kernel

private theorem box17503_8_gram549_run : box17503_8_gram548_left.bind (run row17503Orientation.signs 20 0x9081a28591a482a0a285904182a0a980a25050a891a490a4a981a0814081a07191a484a170818031) = box17503_8_gram549_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9081a28591a482a0a285904182a0a980a25050a891a490a4a981a0814081a07191a484a170818031 box17503_8_gram549_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9081a28591a482a0a285904182a0a980a25050a891a490a4 box17503_8_gram549_run8_eq (box17503_8_gram549_run16_eq))

private def box17503_8_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram549_run16 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram549_left : Option (Grid 11) := box17503_8_gram549_leftRows.map Grid.ofRows
private theorem box17503_8_gram549_left_eq : splitChild? row17503Orientation.signs box17503_8_gram549_run16 0 0 1 10 (185463671228634) false = box17503_8_gram549_left := by decide +kernel

private def box17503_8_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram549_run16 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram549_right : Option (Grid 11) := box17503_8_gram549_rightRows.map Grid.ofRows
private theorem box17503_8_gram549_right_eq : splitChild? row17503Orientation.signs box17503_8_gram549_run16 0 0 1 10 (185463671228634) true = box17503_8_gram549_right := by decide +kernel

private def box17503_8_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram549_left.bind (run row17503Orientation.signs 8 0x809490a290529281408184a082a021a0958050a891a492a1a08121a0a980))).map Grid.toRows)
private def box17503_8_gram550_run0 : Option (Grid 11) := box17503_8_gram550_run0Rows.map Grid.ofRows
private theorem box17503_8_gram550_run0_eq : (box17503_8_gram549_left.bind (run row17503Orientation.signs 8 0x809490a290529281408184a082a021a0958050a891a492a1a08121a0a980)) = box17503_8_gram550_run0 := by decide +kernel

private def box17503_8_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram550_run0.bind (run row17503Orientation.signs 7 0x809490a290529281408184a082a0))).map Grid.toRows)
private def box17503_8_gram550_run8 : Option (Grid 11) := box17503_8_gram550_run8Rows.map Grid.ofRows
private theorem box17503_8_gram550_run8_eq : (box17503_8_gram550_run0.bind (run row17503Orientation.signs 7 0x809490a290529281408184a082a0)) = box17503_8_gram550_run8 := by decide +kernel

private theorem box17503_8_gram550_run : box17503_8_gram549_left.bind (run row17503Orientation.signs 15 0x809490a290529281408184a082a021a0958050a891a492a1a08121a0a980) = box17503_8_gram550_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x809490a290529281408184a082a021a0958050a891a492a1a08121a0a980 box17503_8_gram550_run0_eq (box17503_8_gram550_run8_eq)

def box17503_8_gram550 : Tree 11 := .close 15 0x809490a290529281408184a082a021a0958050a891a492a1a08121a0a980
private theorem box17503_8_gram550_checked : box17503_8_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram550_run (by decide +kernel)

private def box17503_8_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram549_right.bind (run row17503Orientation.signs 8 0xa24042966480642092814081867184a042a0619487a3605292a1408121a0a31050a891a4a04184a0a980))).map Grid.toRows)
private def box17503_8_gram551_run0 : Option (Grid 11) := box17503_8_gram551_run0Rows.map Grid.ofRows
private theorem box17503_8_gram551_run0_eq : (box17503_8_gram549_right.bind (run row17503Orientation.signs 8 0xa24042966480642092814081867184a042a0619487a3605292a1408121a0a31050a891a4a04184a0a980)) = box17503_8_gram551_run0 := by decide +kernel

private def box17503_8_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram551_run0.bind (run row17503Orientation.signs 8 0xa24042966480642092814081867184a042a0619487a3605292a1))).map Grid.toRows)
private def box17503_8_gram551_run8 : Option (Grid 11) := box17503_8_gram551_run8Rows.map Grid.ofRows
private theorem box17503_8_gram551_run8_eq : (box17503_8_gram551_run0.bind (run row17503Orientation.signs 8 0xa24042966480642092814081867184a042a0619487a3605292a1)) = box17503_8_gram551_run8 := by decide +kernel

private def box17503_8_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram551_run8.bind (run row17503Orientation.signs 5 0xa2404296648064209281))).map Grid.toRows)
private def box17503_8_gram551_run16 : Option (Grid 11) := box17503_8_gram551_run16Rows.map Grid.ofRows
private theorem box17503_8_gram551_run16_eq : (box17503_8_gram551_run8.bind (run row17503Orientation.signs 5 0xa2404296648064209281)) = box17503_8_gram551_run16 := by decide +kernel

private theorem box17503_8_gram551_run : box17503_8_gram549_right.bind (run row17503Orientation.signs 21 0xa24042966480642092814081867184a042a0619487a3605292a1408121a0a31050a891a4a04184a0a980) = box17503_8_gram551_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa24042966480642092814081867184a042a0619487a3605292a1408121a0a31050a891a4a04184a0a980 box17503_8_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa24042966480642092814081867184a042a0619487a3605292a1 box17503_8_gram551_run8_eq (box17503_8_gram551_run16_eq))

def box17503_8_gram551 : Tree 11 := .close 21 0xa24042966480642092814081867184a042a0619487a3605292a1408121a0a31050a891a4a04184a0a980
private theorem box17503_8_gram551_checked : box17503_8_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram551_run (by decide +kernel)

def box17503_8_gram549 : Tree 11 := .split 20 0x9081a28591a482a0a285904182a0a980a25050a891a490a4a981a0814081a07191a484a170818031 1 10 (185463671228634) box17503_8_gram550 box17503_8_gram551
private theorem box17503_8_gram549_checked : box17503_8_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram548_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram549_run box17503_8_gram549_left_eq box17503_8_gram549_right_eq box17503_8_gram550_checked box17503_8_gram551_checked

private def box17503_8_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram548_right.bind (run row17503Orientation.signs 8 0xa981904191a4a98191a4a981408191a484a1a9818031))).map Grid.toRows)
private def box17503_8_gram552_run0 : Option (Grid 11) := box17503_8_gram552_run0Rows.map Grid.ofRows
private theorem box17503_8_gram552_run0_eq : (box17503_8_gram548_right.bind (run row17503Orientation.signs 8 0xa981904191a4a98191a4a981408191a484a1a9818031)) = box17503_8_gram552_run0 := by decide +kernel

private def box17503_8_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram552_run0.bind (run row17503Orientation.signs 3 0xa981904191a4))).map Grid.toRows)
private def box17503_8_gram552_run8 : Option (Grid 11) := box17503_8_gram552_run8Rows.map Grid.ofRows
private theorem box17503_8_gram552_run8_eq : (box17503_8_gram552_run0.bind (run row17503Orientation.signs 3 0xa981904191a4)) = box17503_8_gram552_run8 := by decide +kernel

private theorem box17503_8_gram552_run : box17503_8_gram548_right.bind (run row17503Orientation.signs 11 0xa981904191a4a98191a4a981408191a484a1a9818031) = box17503_8_gram552_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa981904191a4a98191a4a981408191a484a1a9818031 box17503_8_gram552_run0_eq (box17503_8_gram552_run8_eq)

private def box17503_8_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram552_run8 0 0 1 10 (185463671228634) false).map Grid.toRows)
private def box17503_8_gram552_left : Option (Grid 11) := box17503_8_gram552_leftRows.map Grid.ofRows
private theorem box17503_8_gram552_left_eq : splitChild? row17503Orientation.signs box17503_8_gram552_run8 0 0 1 10 (185463671228634) false = box17503_8_gram552_left := by decide +kernel

private def box17503_8_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram552_run8 0 0 1 10 (185463671228634) true).map Grid.toRows)
private def box17503_8_gram552_right : Option (Grid 11) := box17503_8_gram552_rightRows.map Grid.ofRows
private theorem box17503_8_gram552_right_eq : splitChild? row17503Orientation.signs box17503_8_gram552_run8 0 0 1 10 (185463671228634) true = box17503_8_gram552_right := by decide +kernel

private def box17503_8_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram552_left.bind (run row17503Orientation.signs 4 0x908191a4a081a031))).map Grid.toRows)
private def box17503_8_gram553_run0 : Option (Grid 11) := box17503_8_gram553_run0Rows.map Grid.ofRows
private theorem box17503_8_gram553_run0_eq : (box17503_8_gram552_left.bind (run row17503Orientation.signs 4 0x908191a4a081a031)) = box17503_8_gram553_run0 := by decide +kernel

private theorem box17503_8_gram553_run : box17503_8_gram552_left.bind (run row17503Orientation.signs 4 0x908191a4a081a031) = box17503_8_gram553_run0 :=
  box17503_8_gram553_run0_eq

private def box17503_8_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram553_run0 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram553_left : Option (Grid 11) := box17503_8_gram553_leftRows.map Grid.ofRows
private theorem box17503_8_gram553_left_eq : splitChild? row17503Orientation.signs box17503_8_gram553_run0 0 0 8 10 (-109726581454584) false = box17503_8_gram553_left := by decide +kernel

private def box17503_8_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram553_run0 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram553_right : Option (Grid 11) := box17503_8_gram553_rightRows.map Grid.ofRows
private theorem box17503_8_gram553_right_eq : splitChild? row17503Orientation.signs box17503_8_gram553_run0 0 0 8 10 (-109726581454584) true = box17503_8_gram553_right := by decide +kernel

private def box17503_8_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram553_left.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052408182a050a886a782a5a28587a184a1))).map Grid.toRows)
private def box17503_8_gram554_run0 : Option (Grid 11) := box17503_8_gram554_run0Rows.map Grid.ofRows
private theorem box17503_8_gram554_run0_eq : (box17503_8_gram553_left.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052408182a050a886a782a5a28587a184a1)) = box17503_8_gram554_run0 := by decide +kernel

private def box17503_8_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram554_run0.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052))).map Grid.toRows)
private def box17503_8_gram554_run8 : Option (Grid 11) := box17503_8_gram554_run8Rows.map Grid.ofRows
private theorem box17503_8_gram554_run8_eq : (box17503_8_gram554_run0.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052)) = box17503_8_gram554_run8 := by decide +kernel

private def box17503_8_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram554_run8.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a980958021809081))).map Grid.toRows)
private def box17503_8_gram554_run16 : Option (Grid 11) := box17503_8_gram554_run16Rows.map Grid.ofRows
private theorem box17503_8_gram554_run16_eq : (box17503_8_gram554_run8.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a980958021809081)) = box17503_8_gram554_run16 := by decide +kernel

private def box17503_8_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram554_run16.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a1648091806420))).map Grid.toRows)
private def box17503_8_gram554_run24 : Option (Grid 11) := box17503_8_gram554_run24Rows.map Grid.ofRows
private theorem box17503_8_gram554_run24_eq : (box17503_8_gram554_run16.bind (run row17503Orientation.signs 8 0x904242a192814081a2418421218082404296905292a1648091806420)) = box17503_8_gram554_run24 := by decide +kernel

private def box17503_8_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram554_run24.bind (run row17503Orientation.signs 6 0x904242a192814081a2418421))).map Grid.toRows)
private def box17503_8_gram554_run32 : Option (Grid 11) := box17503_8_gram554_run32Rows.map Grid.ofRows
private theorem box17503_8_gram554_run32_eq : (box17503_8_gram554_run24.bind (run row17503Orientation.signs 6 0x904242a192814081a2418421)) = box17503_8_gram554_run32 := by decide +kernel

private theorem box17503_8_gram554_run : box17503_8_gram553_left.bind (run row17503Orientation.signs 38 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052408182a050a886a782a5a28587a184a1) = box17503_8_gram554_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052408182a050a886a782a5a28587a184a1 box17503_8_gram554_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052 box17503_8_gram554_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a980958021809081 box17503_8_gram554_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x904242a192814081a2418421218082404296905292a1648091806420 box17503_8_gram554_run24_eq (box17503_8_gram554_run32_eq))))

def box17503_8_gram554 : Tree 11 := .close 38 0x904242a192814081a2418421218082404296905292a164809180642091a4905292a142a1a98095802180908142a021a0a28591a482a0a980a2856052408182a050a886a782a5a28587a184a1
private theorem box17503_8_gram554_checked : box17503_8_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram553_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram554_run (by decide +kernel)

private def box17503_8_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram553_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285908182a0a28591a482a0a98050a8a081))).map Grid.toRows)
private def box17503_8_gram555_run0 : Option (Grid 11) := box17503_8_gram555_run0Rows.map Grid.ofRows
private theorem box17503_8_gram555_run0_eq : (box17503_8_gram553_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285908182a0a28591a482a0a98050a8a081)) = box17503_8_gram555_run0 := by decide +kernel

private def box17503_8_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram555_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285))).map Grid.toRows)
private def box17503_8_gram555_run8 : Option (Grid 11) := box17503_8_gram555_run8Rows.map Grid.ofRows
private theorem box17503_8_gram555_run8_eq : (box17503_8_gram555_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285)) = box17503_8_gram555_run8 := by decide +kernel

private def box17503_8_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram555_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a941a92091a2))).map Grid.toRows)
private def box17503_8_gram555_run16 : Option (Grid 11) := box17503_8_gram555_run16Rows.map Grid.ofRows
private theorem box17503_8_gram555_run16_eq : (box17503_8_gram555_run8.bind (run row17503Orientation.signs 7 0x809490a2905292a1a941a92091a2)) = box17503_8_gram555_run16 := by decide +kernel

private theorem box17503_8_gram555_run : box17503_8_gram553_right.bind (run row17503Orientation.signs 23 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285908182a0a28591a482a0a98050a8a081) = box17503_8_gram555_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285908182a0a28591a482a0a98050a8a081 box17503_8_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285 box17503_8_gram555_run8_eq (box17503_8_gram555_run16_eq))

def box17503_8_gram555 : Tree 11 := .close 23 0x809490a2905292a1a941a92091a2905292a1408184a021a0a9809580a285908182a0a28591a482a0a98050a8a081
private theorem box17503_8_gram555_checked : box17503_8_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram553_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram555_run (by decide +kernel)

def box17503_8_gram553 : Tree 11 := .split 4 0x908191a4a081a031 8 10 (-109726581454584) box17503_8_gram554 box17503_8_gram555
private theorem box17503_8_gram553_checked : box17503_8_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram552_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram553_run box17503_8_gram553_left_eq box17503_8_gram553_right_eq box17503_8_gram554_checked box17503_8_gram555_checked

private def box17503_8_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram552_right.bind (run row17503Orientation.signs 8 0x91a4a98054a14381908153a891a851a487a184a1a381a041a031))).map Grid.toRows)
private def box17503_8_gram556_run0 : Option (Grid 11) := box17503_8_gram556_run0Rows.map Grid.ofRows
private theorem box17503_8_gram556_run0_eq : (box17503_8_gram552_right.bind (run row17503Orientation.signs 8 0x91a4a98054a14381908153a891a851a487a184a1a381a041a031)) = box17503_8_gram556_run0 := by decide +kernel

private def box17503_8_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram556_run0.bind (run row17503Orientation.signs 5 0x91a4a98054a143819081))).map Grid.toRows)
private def box17503_8_gram556_run8 : Option (Grid 11) := box17503_8_gram556_run8Rows.map Grid.ofRows
private theorem box17503_8_gram556_run8_eq : (box17503_8_gram556_run0.bind (run row17503Orientation.signs 5 0x91a4a98054a143819081)) = box17503_8_gram556_run8 := by decide +kernel

private theorem box17503_8_gram556_run : box17503_8_gram552_right.bind (run row17503Orientation.signs 13 0x91a4a98054a14381908153a891a851a487a184a1a381a041a031) = box17503_8_gram556_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91a4a98054a14381908153a891a851a487a184a1a381a041a031 box17503_8_gram556_run0_eq (box17503_8_gram556_run8_eq)

private def box17503_8_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram556_run8 0 0 8 10 (-109726581454584) false).map Grid.toRows)
private def box17503_8_gram556_left : Option (Grid 11) := box17503_8_gram556_leftRows.map Grid.ofRows
private theorem box17503_8_gram556_left_eq : splitChild? row17503Orientation.signs box17503_8_gram556_run8 0 0 8 10 (-109726581454584) false = box17503_8_gram556_left := by decide +kernel

private def box17503_8_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram556_run8 0 0 8 10 (-109726581454584) true).map Grid.toRows)
private def box17503_8_gram556_right : Option (Grid 11) := box17503_8_gram556_rightRows.map Grid.ofRows
private theorem box17503_8_gram556_right_eq : splitChild? row17503Orientation.signs box17503_8_gram556_run8 0 0 8 10 (-109726581454584) true = box17503_8_gram556_right := by decide +kernel

private def box17503_8_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram556_left.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a451a454a3718387a184a1a981a3814081))).map Grid.toRows)
private def box17503_8_gram557_run0 : Option (Grid 11) := box17503_8_gram557_run0Rows.map Grid.ofRows
private theorem box17503_8_gram557_run0_eq : (box17503_8_gram556_left.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a451a454a3718387a184a1a981a3814081)) = box17503_8_gram557_run0 := by decide +kernel

private def box17503_8_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram557_run0.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a4))).map Grid.toRows)
private def box17503_8_gram557_run8 : Option (Grid 11) := box17503_8_gram557_run8Rows.map Grid.ofRows
private theorem box17503_8_gram557_run8_eq : (box17503_8_gram557_run0.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a4)) = box17503_8_gram557_run8 := by decide +kernel

private def box17503_8_gram557_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram557_run8.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a371))).map Grid.toRows)
private def box17503_8_gram557_run16 : Option (Grid 11) := box17503_8_gram557_run16Rows.map Grid.ofRows
private theorem box17503_8_gram557_run16_eq : (box17503_8_gram557_run8.bind (run row17503Orientation.signs 8 0x50424081429654a392a3a253a98193814381a371)) = box17503_8_gram557_run16 := by decide +kernel

private def box17503_8_gram557_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram557_run16.bind (run row17503Orientation.signs 2 0x50424081))).map Grid.toRows)
private def box17503_8_gram557_run24 : Option (Grid 11) := box17503_8_gram557_run24Rows.map Grid.ofRows
private theorem box17503_8_gram557_run24_eq : (box17503_8_gram557_run16.bind (run row17503Orientation.signs 2 0x50424081)) = box17503_8_gram557_run24 := by decide +kernel

private theorem box17503_8_gram557_run : box17503_8_gram556_left.bind (run row17503Orientation.signs 26 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a451a454a3718387a184a1a981a3814081) = box17503_8_gram557_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a451a454a3718387a184a1a981a3814081 box17503_8_gram557_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a4 box17503_8_gram557_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x50424081429654a392a3a253a98193814381a371 box17503_8_gram557_run16_eq (box17503_8_gram557_run24_eq)))

def box17503_8_gram557 : Tree 11 := .close 26 0x50424081429654a392a3a253a98193814381a3714251648053a851a850a886a7a28591a451a454a3718387a184a1a981a3814081
private theorem box17503_8_gram557_checked : box17503_8_gram557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram556_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram557_run (by decide +kernel)

private def box17503_8_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram556_right.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a850a886a751a454a384a1a381a0819081))).map Grid.toRows)
private def box17503_8_gram558_run0 : Option (Grid 11) := box17503_8_gram558_run0Rows.map Grid.ofRows
private theorem box17503_8_gram558_run0_eq : (box17503_8_gram556_right.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a850a886a751a454a384a1a381a0819081)) = box17503_8_gram558_run0 := by decide +kernel

private def box17503_8_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram558_run0.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a8))).map Grid.toRows)
private def box17503_8_gram558_run8 : Option (Grid 11) := box17503_8_gram558_run8Rows.map Grid.ofRows
private theorem box17503_8_gram558_run8_eq : (box17503_8_gram558_run0.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a8)) = box17503_8_gram558_run8 := by decide +kernel

private def box17503_8_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram558_run8.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a4608460524081))).map Grid.toRows)
private def box17503_8_gram558_run16 : Option (Grid 11) := box17503_8_gram558_run16Rows.map Grid.ofRows
private theorem box17503_8_gram558_run16_eq : (box17503_8_gram558_run8.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a4608460524081)) = box17503_8_gram558_run16 := by decide +kernel

private def box17503_8_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram558_run16.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0))).map Grid.toRows)
private def box17503_8_gram558_run24 : Option (Grid 11) := box17503_8_gram558_run24Rows.map Grid.ofRows
private theorem box17503_8_gram558_run24_eq : (box17503_8_gram558_run16.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0)) = box17503_8_gram558_run24 := by decide +kernel

private def box17503_8_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram558_run24.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296))).map Grid.toRows)
private def box17503_8_gram558_run32 : Option (Grid 11) := box17503_8_gram558_run32Rows.map Grid.ofRows
private theorem box17503_8_gram558_run32_eq : (box17503_8_gram558_run24.bind (run row17503Orientation.signs 8 0xa24042964096a285609492a382a3a25390626052a0426480324065204296)) = box17503_8_gram558_run32 := by decide +kernel

private def box17503_8_gram558_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram558_run32.bind (run row17503Orientation.signs 7 0xa24042964096a285609492a382a3))).map Grid.toRows)
private def box17503_8_gram558_run40 : Option (Grid 11) := box17503_8_gram558_run40Rows.map Grid.ofRows
private theorem box17503_8_gram558_run40_eq : (box17503_8_gram558_run32.bind (run row17503Orientation.signs 7 0xa24042964096a285609492a382a3)) = box17503_8_gram558_run40 := by decide +kernel

private theorem box17503_8_gram558_run : box17503_8_gram556_right.bind (run row17503Orientation.signs 47 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a850a886a751a454a384a1a381a0819081) = box17503_8_gram558_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a850a886a751a454a384a1a381a0819081 box17503_8_gram558_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a8 box17503_8_gram558_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a4608460524081 box17503_8_gram558_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0 box17503_8_gram558_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa24042964096a285609492a382a3a25390626052a0426480324065204296 box17503_8_gram558_run32_eq (box17503_8_gram558_run40_eq)))))

def box17503_8_gram558 : Tree 11 := .close 47 0xa24042964096a285609492a382a3a25390626052a0426480324065204296a285608492a3a2536052938182a042a0648065203210a28591a460846052408182a0a9806480a250215053a891a851a850a886a751a454a384a1a381a0819081
private theorem box17503_8_gram558_checked : box17503_8_gram558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram556_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram558_run (by decide +kernel)

def box17503_8_gram556 : Tree 11 := .split 13 0x91a4a98054a14381908153a891a851a487a184a1a381a041a031 8 10 (-109726581454584) box17503_8_gram557 box17503_8_gram558
private theorem box17503_8_gram556_checked : box17503_8_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram556_run box17503_8_gram556_left_eq box17503_8_gram556_right_eq box17503_8_gram557_checked box17503_8_gram558_checked

def box17503_8_gram552 : Tree 11 := .split 11 0xa981904191a4a98191a4a981408191a484a1a9818031 1 10 (185463671228634) box17503_8_gram553 box17503_8_gram556
private theorem box17503_8_gram552_checked : box17503_8_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram548_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram552_run box17503_8_gram552_left_eq box17503_8_gram552_right_eq box17503_8_gram553_checked box17503_8_gram556_checked

def box17503_8_gram548 : Tree 11 := .split 0 0x0 1 8 (75712822480597) box17503_8_gram549 box17503_8_gram552
private theorem box17503_8_gram548_checked : box17503_8_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram540_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram548_run box17503_8_gram548_left_eq box17503_8_gram548_right_eq box17503_8_gram549_checked box17503_8_gram552_checked

def box17503_8_gram540 : Tree 11 := .split 2 0xa041a031 8 10 (-122349429750259) box17503_8_gram541 box17503_8_gram548
theorem box17503_8_gram540_checked : box17503_8_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram520_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram540_run box17503_8_gram540_left_eq box17503_8_gram540_right_eq box17503_8_gram541_checked box17503_8_gram548_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
