module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_13_gram948_run : box17503_13_gram912_right.bind (run row17503Orientation.signs 0 0x0) = box17503_13_gram912_right :=
  run_from_zero row17503Orientation.signs 0 box17503_13_gram912_right

private def box17503_13_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram912_right 0 0 1 8 (128102879811978) false).map Grid.toRows)
private def box17503_13_gram948_left : Option (Grid 11) := box17503_13_gram948_leftRows.map Grid.ofRows
private theorem box17503_13_gram948_left_eq : splitChild? row17503Orientation.signs box17503_13_gram912_right 0 0 1 8 (128102879811978) false = box17503_13_gram948_left := by decide +kernel

private def box17503_13_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram912_right 0 0 1 8 (128102879811978) true).map Grid.toRows)
private def box17503_13_gram948_right : Option (Grid 11) := box17503_13_gram948_rightRows.map Grid.ofRows
private theorem box17503_13_gram948_right_eq : splitChild? row17503Orientation.signs box17503_13_gram912_right 0 0 1 8 (128102879811978) true = box17503_13_gram948_right := by decide +kernel

private def box17503_13_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram948_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_13_gram949_run0 : Option (Grid 11) := box17503_13_gram949_run0Rows.map Grid.ofRows
private theorem box17503_13_gram949_run0_eq : (box17503_13_gram948_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_13_gram949_run0 := by decide +kernel

private theorem box17503_13_gram949_run : box17503_13_gram948_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_13_gram949_run0 :=
  box17503_13_gram949_run0_eq

private def box17503_13_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram949_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram949_left : Option (Grid 11) := box17503_13_gram949_leftRows.map Grid.ofRows
private theorem box17503_13_gram949_left_eq : splitChild? row17503Orientation.signs box17503_13_gram949_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram949_left := by decide +kernel

private def box17503_13_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram949_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram949_right : Option (Grid 11) := box17503_13_gram949_rightRows.map Grid.ofRows
private theorem box17503_13_gram949_right_eq : splitChild? row17503Orientation.signs box17503_13_gram949_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram949_right := by decide +kernel

private def box17503_13_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram949_left.bind (run row17503Orientation.signs 5 0x84a0408184a0a0814081))).map Grid.toRows)
private def box17503_13_gram950_run0 : Option (Grid 11) := box17503_13_gram950_run0Rows.map Grid.ofRows
private theorem box17503_13_gram950_run0_eq : (box17503_13_gram949_left.bind (run row17503Orientation.signs 5 0x84a0408184a0a0814081)) = box17503_13_gram950_run0 := by decide +kernel

private theorem box17503_13_gram950_run : box17503_13_gram949_left.bind (run row17503Orientation.signs 5 0x84a0408184a0a0814081) = box17503_13_gram950_run0 :=
  box17503_13_gram950_run0_eq

private def box17503_13_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram950_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram950_left : Option (Grid 11) := box17503_13_gram950_leftRows.map Grid.ofRows
private theorem box17503_13_gram950_left_eq : splitChild? row17503Orientation.signs box17503_13_gram950_run0 0 0 1 10 (113591201807175) false = box17503_13_gram950_left := by decide +kernel

private def box17503_13_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram950_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram950_right : Option (Grid 11) := box17503_13_gram950_rightRows.map Grid.ofRows
private theorem box17503_13_gram950_right_eq : splitChild? row17503Orientation.signs box17503_13_gram950_run0 0 0 1 10 (113591201807175) true = box17503_13_gram950_right := by decide +kernel

private def box17503_13_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram950_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a075a851a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_13_gram951_run0 : Option (Grid 11) := box17503_13_gram951_run0Rows.map Grid.ofRows
private theorem box17503_13_gram951_run0_eq : (box17503_13_gram950_left.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a075a851a850a8918487a384a1a381a081)) = box17503_13_gram951_run0 := by decide +kernel

private def box17503_13_gram951_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram951_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a0))).map Grid.toRows)
private def box17503_13_gram951_run8 : Option (Grid 11) := box17503_13_gram951_run8Rows.map Grid.ofRows
private theorem box17503_13_gram951_run8_eq : (box17503_13_gram951_run0.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a0)) = box17503_13_gram951_run8 := by decide +kernel

private def box17503_13_gram951_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram951_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a0))).map Grid.toRows)
private def box17503_13_gram951_run16 : Option (Grid 11) := box17503_13_gram951_run16Rows.map Grid.ofRows
private theorem box17503_13_gram951_run16_eq : (box17503_13_gram951_run8.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a0)) = box17503_13_gram951_run16 := by decide +kernel

private def box17503_13_gram951_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram951_run16.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276))).map Grid.toRows)
private def box17503_13_gram951_run24 : Option (Grid 11) := box17503_13_gram951_run24Rows.map Grid.ofRows
private theorem box17503_13_gram951_run24_eq : (box17503_13_gram951_run16.bind (run row17503Orientation.signs 8 0x50929582905292a1a98182a021a095809276)) = box17503_13_gram951_run24 := by decide +kernel

private def box17503_13_gram951_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram951_run24.bind (run row17503Orientation.signs 1 0x5092))).map Grid.toRows)
private def box17503_13_gram951_run32 : Option (Grid 11) := box17503_13_gram951_run32Rows.map Grid.ofRows
private theorem box17503_13_gram951_run32_eq : (box17503_13_gram951_run24.bind (run row17503Orientation.signs 1 0x5092)) = box17503_13_gram951_run32 := by decide +kernel

private theorem box17503_13_gram951_run : box17503_13_gram950_left.bind (run row17503Orientation.signs 33 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a075a851a850a8918487a384a1a381a081) = box17503_13_gram951_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a075a851a850a8918487a384a1a381a081 box17503_13_gram951_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a0 box17503_13_gram951_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a0 box17503_13_gram951_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x50929582905292a1a98182a021a095809276 box17503_13_gram951_run24_eq (box17503_13_gram951_run32_eq))))

def box17503_13_gram951 : Tree 11 := .close 33 0x50929582905292a1a98182a021a095809276a2857285908475a19781873184a082a082a59184718387a14081a251904184a075a851a850a8918487a384a1a381a081
private theorem box17503_13_gram951_checked : box17503_13_gram951.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram950_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram951_run (by decide +kernel)

private def box17503_13_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram950_right.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081a25153a851a850a851a484a1a381a081))).map Grid.toRows)
private def box17503_13_gram952_run0 : Option (Grid 11) := box17503_13_gram952_run0Rows.map Grid.ofRows
private theorem box17503_13_gram952_run0_eq : (box17503_13_gram950_right.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081a25153a851a850a851a484a1a381a081)) = box17503_13_gram952_run0 := by decide +kernel

private def box17503_13_gram952_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram952_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081))).map Grid.toRows)
private def box17503_13_gram952_run8 : Option (Grid 11) := box17503_13_gram952_run8Rows.map Grid.ofRows
private theorem box17503_13_gram952_run8_eq : (box17503_13_gram952_run0.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081)) = box17503_13_gram952_run8 := by decide +kernel

private def box17503_13_gram952_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram952_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a2859184))).map Grid.toRows)
private def box17503_13_gram952_run16 : Option (Grid 11) := box17503_13_gram952_run16Rows.map Grid.ofRows
private theorem box17503_13_gram952_run16_eq : (box17503_13_gram952_run8.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a2859184)) = box17503_13_gram952_run16 := by decide +kernel

private def box17503_13_gram952_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram952_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a19381))).map Grid.toRows)
private def box17503_13_gram952_run24 : Option (Grid 11) := box17503_13_gram952_run24Rows.map Grid.ofRows
private theorem box17503_13_gram952_run24_eq : (box17503_13_gram952_run16.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a19381)) = box17503_13_gram952_run24 := by decide +kernel

private def box17503_13_gram952_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram952_run24.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0))).map Grid.toRows)
private def box17503_13_gram952_run32 : Option (Grid 11) := box17503_13_gram952_run32Rows.map Grid.ofRows
private theorem box17503_13_gram952_run32_eq : (box17503_13_gram952_run24.bind (run row17503Orientation.signs 8 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0)) = box17503_13_gram952_run32 := by decide +kernel

private def box17503_13_gram952_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram952_run32.bind (run row17503Orientation.signs 5 0xa09292a190a1a941a041))).map Grid.toRows)
private def box17503_13_gram952_run40 : Option (Grid 11) := box17503_13_gram952_run40Rows.map Grid.ofRows
private theorem box17503_13_gram952_run40_eq : (box17503_13_gram952_run32.bind (run row17503Orientation.signs 5 0xa09292a190a1a941a041)) = box17503_13_gram952_run40 := by decide +kernel

private theorem box17503_13_gram952_run : box17503_13_gram950_right.bind (run row17503Orientation.signs 45 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081a25153a851a850a851a484a1a381a081) = box17503_13_gram952_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081a25153a851a850a851a484a1a381a081 box17503_13_gram952_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081 box17503_13_gram952_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a2859184 box17503_13_gram952_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a19381 box17503_13_gram952_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0 box17503_13_gram952_run32_eq (box17503_13_gram952_run40_eq)))))

def box17503_13_gram952 : Tree 11 := .close 45 0xa09292a190a1a941a041a9809180409891a290a2905292a121a0a980a2859184954350a2906292a193814381904184a082a021a0a980a28591844081904184a082a082a5605254a14081a25153a851a850a851a484a1a381a081
private theorem box17503_13_gram952_checked : box17503_13_gram952.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram950_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram952_run (by decide +kernel)

def box17503_13_gram950 : Tree 11 := .split 5 0x84a0408184a0a0814081 1 10 (113591201807175) box17503_13_gram951 box17503_13_gram952
private theorem box17503_13_gram950_checked : box17503_13_gram950.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram949_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram950_run box17503_13_gram950_left_eq box17503_13_gram950_right_eq box17503_13_gram951_checked box17503_13_gram952_checked

private def box17503_13_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram949_right.bind (run row17503Orientation.signs 8 0x4081904184a051a85183408184a053a8a0814081))).map Grid.toRows)
private def box17503_13_gram953_run0 : Option (Grid 11) := box17503_13_gram953_run0Rows.map Grid.ofRows
private theorem box17503_13_gram953_run0_eq : (box17503_13_gram949_right.bind (run row17503Orientation.signs 8 0x4081904184a051a85183408184a053a8a0814081)) = box17503_13_gram953_run0 := by decide +kernel

private def box17503_13_gram953_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram953_run0.bind (run row17503Orientation.signs 2 0x40819041))).map Grid.toRows)
private def box17503_13_gram953_run8 : Option (Grid 11) := box17503_13_gram953_run8Rows.map Grid.ofRows
private theorem box17503_13_gram953_run8_eq : (box17503_13_gram953_run0.bind (run row17503Orientation.signs 2 0x40819041)) = box17503_13_gram953_run8 := by decide +kernel

private theorem box17503_13_gram953_run : box17503_13_gram949_right.bind (run row17503Orientation.signs 10 0x4081904184a051a85183408184a053a8a0814081) = box17503_13_gram953_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x4081904184a051a85183408184a053a8a0814081 box17503_13_gram953_run0_eq (box17503_13_gram953_run8_eq)

private def box17503_13_gram953_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram953_run8 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram953_left : Option (Grid 11) := box17503_13_gram953_leftRows.map Grid.ofRows
private theorem box17503_13_gram953_left_eq : splitChild? row17503Orientation.signs box17503_13_gram953_run8 0 0 1 10 (113591201807175) false = box17503_13_gram953_left := by decide +kernel

private def box17503_13_gram953_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram953_run8 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram953_right : Option (Grid 11) := box17503_13_gram953_rightRows.map Grid.ofRows
private theorem box17503_13_gram953_right_eq : splitChild? row17503Orientation.signs box17503_13_gram953_run8 0 0 1 10 (113591201807175) true = box17503_13_gram953_right := by decide +kernel

private def box17503_13_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram953_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a184a082a075a887a384a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram954_run0 : Option (Grid 11) := box17503_13_gram954_run0Rows.map Grid.ofRows
private theorem box17503_13_gram954_run0_eq : (box17503_13_gram953_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a184a082a075a887a384a1a381a081a251)) = box17503_13_gram954_run0 := by decide +kernel

private def box17503_13_gram954_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram954_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a1))).map Grid.toRows)
private def box17503_13_gram954_run8 : Option (Grid 11) := box17503_13_gram954_run8Rows.map Grid.ofRows
private theorem box17503_13_gram954_run8_eq : (box17503_13_gram954_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a1)) = box17503_13_gram954_run8 := by decide +kernel

private def box17503_13_gram954_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram954_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1))).map Grid.toRows)
private def box17503_13_gram954_run16 : Option (Grid 11) := box17503_13_gram954_run16Rows.map Grid.ofRows
private theorem box17503_13_gram954_run16_eq : (box17503_13_gram954_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285728575a192a1)) = box17503_13_gram954_run16 := by decide +kernel

private theorem box17503_13_gram954_run : box17503_13_gram953_left.bind (run row17503Orientation.signs 24 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a184a082a075a887a384a1a381a081a251) = box17503_13_gram954_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a184a082a075a887a384a1a381a081a251 box17503_13_gram954_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a1 box17503_13_gram954_run8_eq (box17503_13_gram954_run16_eq))

def box17503_13_gram954 : Tree 11 := .close 24 0x21a7219772969276a285728575a192a1a9819781873182a0a2859184718387a184a082a075a887a384a1a381a081a251
private theorem box17503_13_gram954_checked : box17503_13_gram954.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram953_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram954_run (by decide +kernel)

private def box17503_13_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram953_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a075a851a850a887a384a1a381a081a251))).map Grid.toRows)
private def box17503_13_gram955_run0 : Option (Grid 11) := box17503_13_gram955_run0Rows.map Grid.ofRows
private theorem box17503_13_gram955_run0_eq : (box17503_13_gram953_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a075a851a850a887a384a1a381a081a251)) = box17503_13_gram955_run0 := by decide +kernel

private def box17503_13_gram955_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram955_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a0))).map Grid.toRows)
private def box17503_13_gram955_run8 : Option (Grid 11) := box17503_13_gram955_run8Rows.map Grid.ofRows
private theorem box17503_13_gram955_run8_eq : (box17503_13_gram955_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a0)) = box17503_13_gram955_run8 := by decide +kernel

private def box17503_13_gram955_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram955_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a0))).map Grid.toRows)
private def box17503_13_gram955_run16 : Option (Grid 11) := box17503_13_gram955_run16Rows.map Grid.ofRows
private theorem box17503_13_gram955_run16_eq : (box17503_13_gram955_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a0)) = box17503_13_gram955_run16 := by decide +kernel

private def box17503_13_gram955_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram955_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276))).map Grid.toRows)
private def box17503_13_gram955_run24 : Option (Grid 11) := box17503_13_gram955_run24Rows.map Grid.ofRows
private theorem box17503_13_gram955_run24_eq : (box17503_13_gram955_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a98184a021a09276)) = box17503_13_gram955_run24 := by decide +kernel

private theorem box17503_13_gram955_run : box17503_13_gram953_right.bind (run row17503Orientation.signs 32 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a075a851a850a887a384a1a381a081a251) = box17503_13_gram955_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a075a851a850a887a384a1a381a081a251 box17503_13_gram955_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a0 box17503_13_gram955_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a0 box17503_13_gram955_run16_eq (box17503_13_gram955_run24_eq)))

def box17503_13_gram955 : Tree 11 := .close 32 0x809490a2905292a1a98184a021a09276a2857285918475a197814081873184a082a0a2859184718387a1408184a082a075a851a850a887a384a1a381a081a251
private theorem box17503_13_gram955_checked : box17503_13_gram955.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram953_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram955_run (by decide +kernel)

def box17503_13_gram953 : Tree 11 := .split 10 0x4081904184a051a85183408184a053a8a0814081 1 10 (113591201807175) box17503_13_gram954 box17503_13_gram955
private theorem box17503_13_gram953_checked : box17503_13_gram953.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram949_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram953_run box17503_13_gram953_left_eq box17503_13_gram953_right_eq box17503_13_gram954_checked box17503_13_gram955_checked

def box17503_13_gram949 : Tree 11 := .split 3 0xa083a3818031 8 10 (-113591201807177) box17503_13_gram950 box17503_13_gram953
private theorem box17503_13_gram949_checked : box17503_13_gram949.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram948_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram949_run box17503_13_gram949_left_eq box17503_13_gram949_right_eq box17503_13_gram950_checked box17503_13_gram953_checked

private def box17503_13_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram948_right.bind (run row17503Orientation.signs 3 0x408184a18031))).map Grid.toRows)
private def box17503_13_gram956_run0 : Option (Grid 11) := box17503_13_gram956_run0Rows.map Grid.ofRows
private theorem box17503_13_gram956_run0_eq : (box17503_13_gram948_right.bind (run row17503Orientation.signs 3 0x408184a18031)) = box17503_13_gram956_run0 := by decide +kernel

private theorem box17503_13_gram956_run : box17503_13_gram948_right.bind (run row17503Orientation.signs 3 0x408184a18031) = box17503_13_gram956_run0 :=
  box17503_13_gram956_run0_eq

private def box17503_13_gram956_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram956_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram956_left : Option (Grid 11) := box17503_13_gram956_leftRows.map Grid.ofRows
private theorem box17503_13_gram956_left_eq : splitChild? row17503Orientation.signs box17503_13_gram956_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram956_left := by decide +kernel

private def box17503_13_gram956_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram956_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram956_right : Option (Grid 11) := box17503_13_gram956_rightRows.map Grid.ofRows
private theorem box17503_13_gram956_right_eq : splitChild? row17503Orientation.signs box17503_13_gram956_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram956_right := by decide +kernel

private def box17503_13_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram956_left.bind (run row17503Orientation.signs 2 0x9381a285))).map Grid.toRows)
private def box17503_13_gram957_run0 : Option (Grid 11) := box17503_13_gram957_run0Rows.map Grid.ofRows
private theorem box17503_13_gram957_run0_eq : (box17503_13_gram956_left.bind (run row17503Orientation.signs 2 0x9381a285)) = box17503_13_gram957_run0 := by decide +kernel

private theorem box17503_13_gram957_run : box17503_13_gram956_left.bind (run row17503Orientation.signs 2 0x9381a285) = box17503_13_gram957_run0 :=
  box17503_13_gram957_run0_eq

private def box17503_13_gram957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram957_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram957_left : Option (Grid 11) := box17503_13_gram957_leftRows.map Grid.ofRows
private theorem box17503_13_gram957_left_eq : splitChild? row17503Orientation.signs box17503_13_gram957_run0 0 0 1 10 (113591201807175) false = box17503_13_gram957_left := by decide +kernel

private def box17503_13_gram957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram957_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram957_right : Option (Grid 11) := box17503_13_gram957_rightRows.map Grid.ofRows
private theorem box17503_13_gram957_right_eq : splitChild? row17503Orientation.signs box17503_13_gram957_run0 0 0 1 10 (113591201807175) true = box17503_13_gram957_right := by decide +kernel

private def box17503_13_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram957_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081a041))).map Grid.toRows)
private def box17503_13_gram958_run0 : Option (Grid 11) := box17503_13_gram958_run0Rows.map Grid.ofRows
private theorem box17503_13_gram958_run0_eq : (box17503_13_gram957_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a25151a8a081a041)) = box17503_13_gram958_run0 := by decide +kernel

private def box17503_13_gram958_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram958_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_13_gram958_run8 : Option (Grid 11) := box17503_13_gram958_run8Rows.map Grid.ofRows
private theorem box17503_13_gram958_run8_eq : (box17503_13_gram958_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_13_gram958_run8 := by decide +kernel

private theorem box17503_13_gram958_run : box17503_13_gram957_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a25151a8a081a041) = box17503_13_gram958_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a25151a8a081a041 box17503_13_gram958_run0_eq (box17503_13_gram958_run8_eq)

private def box17503_13_gram958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram958_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram958_left : Option (Grid 11) := box17503_13_gram958_leftRows.map Grid.ofRows
private theorem box17503_13_gram958_left_eq : splitChild? row17503Orientation.signs box17503_13_gram958_run8 0 0 1 8 (140125040652363) false = box17503_13_gram958_left := by decide +kernel

private def box17503_13_gram958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram958_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram958_right : Option (Grid 11) := box17503_13_gram958_rightRows.map Grid.ofRows
private theorem box17503_13_gram958_right_eq : splitChild? row17503Orientation.signs box17503_13_gram958_run8 0 0 1 8 (140125040652363) true = box17503_13_gram958_right := by decide +kernel

private def box17503_13_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram958_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a98121a0918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram959_run0 : Option (Grid 11) := box17503_13_gram959_run0Rows.map Grid.ofRows
private theorem box17503_13_gram959_run0_eq : (box17503_13_gram958_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a98121a0918484a1a0818031)) = box17503_13_gram959_run0 := by decide +kernel

private def box17503_13_gram959_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram959_run0.bind (run row17503Orientation.signs 2 0x927697a1))).map Grid.toRows)
private def box17503_13_gram959_run8 : Option (Grid 11) := box17503_13_gram959_run8Rows.map Grid.ofRows
private theorem box17503_13_gram959_run8_eq : (box17503_13_gram959_run0.bind (run row17503Orientation.signs 2 0x927697a1)) = box17503_13_gram959_run8 := by decide +kernel

private theorem box17503_13_gram959_run : box17503_13_gram958_left.bind (run row17503Orientation.signs 10 0x927697a192a172a1a98121a0918484a1a0818031) = box17503_13_gram959_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x927697a192a172a1a98121a0918484a1a0818031 box17503_13_gram959_run0_eq (box17503_13_gram959_run8_eq)

def box17503_13_gram959 : Tree 11 := .close 10 0x927697a192a172a1a98121a0918484a1a0818031
private theorem box17503_13_gram959_checked : box17503_13_gram959.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram958_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram959_run (by decide +kernel)

private def box17503_13_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram958_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081903182a021a050a8918484a1a0818031))).map Grid.toRows)
private def box17503_13_gram960_run0 : Option (Grid 11) := box17503_13_gram960_run0Rows.map Grid.ofRows
private theorem box17503_13_gram960_run0_eq : (box17503_13_gram958_right.bind (run row17503Orientation.signs 8 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081903182a021a050a8918484a1a0818031)) = box17503_13_gram960_run0 := by decide +kernel

private def box17503_13_gram960_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram960_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081))).map Grid.toRows)
private def box17503_13_gram960_run8 : Option (Grid 11) := box17503_13_gram960_run8Rows.map Grid.ofRows
private theorem box17503_13_gram960_run8_eq : (box17503_13_gram960_run0.bind (run row17503Orientation.signs 8 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081)) = box17503_13_gram960_run8 := by decide +kernel

private def box17503_13_gram960_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram960_run8.bind (run row17503Orientation.signs 5 0x409890a2905292a1a941))).map Grid.toRows)
private def box17503_13_gram960_run16 : Option (Grid 11) := box17503_13_gram960_run16Rows.map Grid.ofRows
private theorem box17503_13_gram960_run16_eq : (box17503_13_gram960_run8.bind (run row17503Orientation.signs 5 0x409890a2905292a1a941)) = box17503_13_gram960_run16 := by decide +kernel

private theorem box17503_13_gram960_run : box17503_13_gram958_right.bind (run row17503Orientation.signs 21 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081903182a021a050a8918484a1a0818031) = box17503_13_gram960_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081903182a021a050a8918484a1a0818031 box17503_13_gram960_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081 box17503_13_gram960_run8_eq (box17503_13_gram960_run16_eq))

def box17503_13_gram960 : Tree 11 := .close 21 0x409890a2905292a1a94121a09276a28591a272a190a1a9814081903182a021a050a8918484a1a0818031
private theorem box17503_13_gram960_checked : box17503_13_gram960.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram958_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram960_run (by decide +kernel)

def box17503_13_gram958 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a25151a8a081a041 1 8 (140125040652363) box17503_13_gram959 box17503_13_gram960
private theorem box17503_13_gram958_checked : box17503_13_gram958.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram957_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram958_run box17503_13_gram958_left_eq box17503_13_gram958_right_eq box17503_13_gram959_checked box17503_13_gram960_checked

private def box17503_13_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram957_right.bind (run row17503Orientation.signs 5 0xa041903191a891a451a4))).map Grid.toRows)
private def box17503_13_gram961_run0 : Option (Grid 11) := box17503_13_gram961_run0Rows.map Grid.ofRows
private theorem box17503_13_gram961_run0_eq : (box17503_13_gram957_right.bind (run row17503Orientation.signs 5 0xa041903191a891a451a4)) = box17503_13_gram961_run0 := by decide +kernel

private theorem box17503_13_gram961_run : box17503_13_gram957_right.bind (run row17503Orientation.signs 5 0xa041903191a891a451a4) = box17503_13_gram961_run0 :=
  box17503_13_gram961_run0_eq

private def box17503_13_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram961_run0 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram961_left : Option (Grid 11) := box17503_13_gram961_leftRows.map Grid.ofRows
private theorem box17503_13_gram961_left_eq : splitChild? row17503Orientation.signs box17503_13_gram961_run0 0 0 1 8 (140125040652363) false = box17503_13_gram961_left := by decide +kernel

private def box17503_13_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram961_run0 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram961_right : Option (Grid 11) := box17503_13_gram961_rightRows.map Grid.ofRows
private theorem box17503_13_gram961_right_eq : splitChild? row17503Orientation.signs box17503_13_gram961_run0 0 0 1 8 (140125040652363) true = box17503_13_gram961_right := by decide +kernel

private def box17503_13_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram961_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a980a285408182a0958050a8908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram962_run0 : Option (Grid 11) := box17503_13_gram962_run0Rows.map Grid.ofRows
private theorem box17503_13_gram962_run0_eq : (box17503_13_gram961_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a980a285408182a0958050a8908484a190a140a1a981a0818031)) = box17503_13_gram962_run0 := by decide +kernel

private def box17503_13_gram962_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram962_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a980a285408182a09580))).map Grid.toRows)
private def box17503_13_gram962_run8 : Option (Grid 11) := box17503_13_gram962_run8Rows.map Grid.ofRows
private theorem box17503_13_gram962_run8_eq : (box17503_13_gram962_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a28582a0a980a285408182a09580)) = box17503_13_gram962_run8 := by decide +kernel

private def box17503_13_gram962_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram962_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_13_gram962_run16 : Option (Grid 11) := box17503_13_gram962_run16Rows.map Grid.ofRows
private theorem box17503_13_gram962_run16_eq : (box17503_13_gram962_run8.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_13_gram962_run16 := by decide +kernel

private theorem box17503_13_gram962_run : box17503_13_gram961_left.bind (run row17503Orientation.signs 20 0x809490a2905292a121a0a28582a0a980a285408182a0958050a8908484a190a140a1a981a0818031) = box17503_13_gram962_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2905292a121a0a28582a0a980a285408182a0958050a8908484a190a140a1a981a0818031 box17503_13_gram962_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a121a0a28582a0a980a285408182a09580 box17503_13_gram962_run8_eq (box17503_13_gram962_run16_eq))

def box17503_13_gram962 : Tree 11 := .close 20 0x809490a2905292a121a0a28582a0a980a285408182a0958050a8908484a190a140a1a981a0818031
private theorem box17503_13_gram962_checked : box17503_13_gram962.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram961_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram962_run (by decide +kernel)

private def box17503_13_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram961_right.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a25153a891a851a850a890a1a981a0818031))).map Grid.toRows)
private def box17503_13_gram963_run0 : Option (Grid 11) := box17503_13_gram963_run0Rows.map Grid.ofRows
private theorem box17503_13_gram963_run0_eq : (box17503_13_gram961_right.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a25153a891a851a850a890a1a981a0818031)) = box17503_13_gram963_run0 := by decide +kernel

private def box17503_13_gram963_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram963_run0.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a251))).map Grid.toRows)
private def box17503_13_gram963_run8 : Option (Grid 11) := box17503_13_gram963_run8Rows.map Grid.ofRows
private theorem box17503_13_gram963_run8_eq : (box17503_13_gram963_run0.bind (run row17503Orientation.signs 8 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a251)) = box17503_13_gram963_run8 := by decide +kernel

private def box17503_13_gram963_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram963_run8.bind (run row17503Orientation.signs 6 0x905292a121a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram963_run16 : Option (Grid 11) := box17503_13_gram963_run16Rows.map Grid.ofRows
private theorem box17503_13_gram963_run16_eq : (box17503_13_gram963_run8.bind (run row17503Orientation.signs 6 0x905292a121a0a28582a0a285)) = box17503_13_gram963_run16 := by decide +kernel

private theorem box17503_13_gram963_run : box17503_13_gram961_right.bind (run row17503Orientation.signs 22 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a25153a891a851a850a890a1a981a0818031) = box17503_13_gram963_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a25153a891a851a850a890a1a981a0818031 box17503_13_gram963_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a251 box17503_13_gram963_run8_eq (box17503_13_gram963_run16_eq))

private def box17503_13_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram963_run16 0 0 1 10 (119780104881968) false).map Grid.toRows)
private def box17503_13_gram963_left : Option (Grid 11) := box17503_13_gram963_leftRows.map Grid.ofRows
private theorem box17503_13_gram963_left_eq : splitChild? row17503Orientation.signs box17503_13_gram963_run16 0 0 1 10 (119780104881968) false = box17503_13_gram963_left := by decide +kernel

private def box17503_13_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram963_run16 0 0 1 10 (119780104881968) true).map Grid.toRows)
private def box17503_13_gram963_right : Option (Grid 11) := box17503_13_gram963_rightRows.map Grid.ofRows
private theorem box17503_13_gram963_right_eq : splitChild? row17503Orientation.signs box17503_13_gram963_run16 0 0 1 10 (119780104881968) true = box17503_13_gram963_right := by decide +kernel

private def box17503_13_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram963_left.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905284a192a140a1a081a9419180))).map Grid.toRows)
private def box17503_13_gram964_run0 : Option (Grid 11) := box17503_13_gram964_run0Rows.map Grid.ofRows
private theorem box17503_13_gram964_run0_eq : (box17503_13_gram963_left.bind (run row17503Orientation.signs 8 0x908490a2a94184909180409890a2905284a192a140a1a081a9419180)) = box17503_13_gram964_run0 := by decide +kernel

private def box17503_13_gram964_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram964_run0.bind (run row17503Orientation.signs 6 0x908490a2a941849091804098))).map Grid.toRows)
private def box17503_13_gram964_run8 : Option (Grid 11) := box17503_13_gram964_run8Rows.map Grid.ofRows
private theorem box17503_13_gram964_run8_eq : (box17503_13_gram964_run0.bind (run row17503Orientation.signs 6 0x908490a2a941849091804098)) = box17503_13_gram964_run8 := by decide +kernel

private theorem box17503_13_gram964_run : box17503_13_gram963_left.bind (run row17503Orientation.signs 14 0x908490a2a94184909180409890a2905284a192a140a1a081a9419180) = box17503_13_gram964_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x908490a2a94184909180409890a2905284a192a140a1a081a9419180 box17503_13_gram964_run0_eq (box17503_13_gram964_run8_eq)

def box17503_13_gram964 : Tree 11 := .close 14 0x908490a2a94184909180409890a2905284a192a140a1a081a9419180
private theorem box17503_13_gram964_checked : box17503_13_gram964.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram963_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram964_run (by decide +kernel)

private def box17503_13_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram963_right.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762905287a192a172a1a381a081a9419180))).map Grid.toRows)
private def box17503_13_gram965_run0 : Option (Grid 11) := box17503_13_gram965_run0Rows.map Grid.ofRows
private theorem box17503_13_gram965_run0_eq : (box17503_13_gram963_right.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762905287a192a172a1a381a081a9419180)) = box17503_13_gram965_run0 := by decide +kernel

private def box17503_13_gram965_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram965_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762))).map Grid.toRows)
private def box17503_13_gram965_run8 : Option (Grid 11) := box17503_13_gram965_run8Rows.map Grid.ofRows
private theorem box17503_13_gram965_run8_eq : (box17503_13_gram965_run0.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762)) = box17503_13_gram965_run8 := by decide +kernel

private def box17503_13_gram965_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram965_run8.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1))).map Grid.toRows)
private def box17503_13_gram965_run16 : Option (Grid 11) := box17503_13_gram965_run16Rows.map Grid.ofRows
private theorem box17503_13_gram965_run16_eq : (box17503_13_gram965_run8.bind (run row17503Orientation.signs 8 0x21a72197729692767183976297a187a192a1)) = box17503_13_gram965_run16 := by decide +kernel

private def box17503_13_gram965_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram965_run16.bind (run row17503Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box17503_13_gram965_run24 : Option (Grid 11) := box17503_13_gram965_run24Rows.map Grid.ofRows
private theorem box17503_13_gram965_run24_eq : (box17503_13_gram965_run16.bind (run row17503Orientation.signs 1 0x21a7)) = box17503_13_gram965_run24 := by decide +kernel

private theorem box17503_13_gram965_run : box17503_13_gram963_right.bind (run row17503Orientation.signs 25 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762905287a192a172a1a381a081a9419180) = box17503_13_gram965_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762905287a192a172a1a381a081a9419180 box17503_13_gram965_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762 box17503_13_gram965_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x21a72197729692767183976297a187a192a1 box17503_13_gram965_run16_eq (box17503_13_gram965_run24_eq)))

def box17503_13_gram965 : Tree 11 := .close 25 0x21a72197729692767183976297a187a192a172a121a09180729691a487a371839762905287a192a172a1a381a081a9419180
private theorem box17503_13_gram965_checked : box17503_13_gram965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram963_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram965_run (by decide +kernel)

def box17503_13_gram963 : Tree 11 := .split 22 0x905292a121a0a28582a0a28582a0a980954354a1938143819081a25153a891a851a850a890a1a981a0818031 1 10 (119780104881968) box17503_13_gram964 box17503_13_gram965
private theorem box17503_13_gram963_checked : box17503_13_gram963.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram961_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram963_run box17503_13_gram963_left_eq box17503_13_gram963_right_eq box17503_13_gram964_checked box17503_13_gram965_checked

def box17503_13_gram961 : Tree 11 := .split 5 0xa041903191a891a451a4 1 8 (140125040652363) box17503_13_gram962 box17503_13_gram963
private theorem box17503_13_gram961_checked : box17503_13_gram961.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram957_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram961_run box17503_13_gram961_left_eq box17503_13_gram961_right_eq box17503_13_gram962_checked box17503_13_gram963_checked

def box17503_13_gram957 : Tree 11 := .split 2 0x9381a285 1 10 (113591201807175) box17503_13_gram958 box17503_13_gram961
private theorem box17503_13_gram957_checked : box17503_13_gram957.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram956_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram957_run box17503_13_gram957_left_eq box17503_13_gram957_right_eq box17503_13_gram958_checked box17503_13_gram961_checked

private def box17503_13_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram956_right.bind (run row17503Orientation.signs 2 0xa083a381))).map Grid.toRows)
private def box17503_13_gram966_run0 : Option (Grid 11) := box17503_13_gram966_run0Rows.map Grid.ofRows
private theorem box17503_13_gram966_run0_eq : (box17503_13_gram956_right.bind (run row17503Orientation.signs 2 0xa083a381)) = box17503_13_gram966_run0 := by decide +kernel

private theorem box17503_13_gram966_run : box17503_13_gram956_right.bind (run row17503Orientation.signs 2 0xa083a381) = box17503_13_gram966_run0 :=
  box17503_13_gram966_run0_eq

private def box17503_13_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram966_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram966_left : Option (Grid 11) := box17503_13_gram966_leftRows.map Grid.ofRows
private theorem box17503_13_gram966_left_eq : splitChild? row17503Orientation.signs box17503_13_gram966_run0 0 0 1 10 (113591201807175) false = box17503_13_gram966_left := by decide +kernel

private def box17503_13_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram966_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram966_right : Option (Grid 11) := box17503_13_gram966_rightRows.map Grid.ofRows
private theorem box17503_13_gram966_right_eq : splitChild? row17503Orientation.signs box17503_13_gram966_run0 0 0 1 10 (113591201807175) true = box17503_13_gram966_right := by decide +kernel

private def box17503_13_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram966_left.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a143814081a25151a850a8918484a1a081))).map Grid.toRows)
private def box17503_13_gram967_run0 : Option (Grid 11) := box17503_13_gram967_run0Rows.map Grid.ofRows
private theorem box17503_13_gram967_run0_eq : (box17503_13_gram966_left.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a143814081a25151a850a8918484a1a081)) = box17503_13_gram967_run0 := by decide +kernel

private def box17503_13_gram967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram967_run0.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a1))).map Grid.toRows)
private def box17503_13_gram967_run8 : Option (Grid 11) := box17503_13_gram967_run8Rows.map Grid.ofRows
private theorem box17503_13_gram967_run8_eq : (box17503_13_gram967_run0.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a1)) = box17503_13_gram967_run8 := by decide +kernel

private def box17503_13_gram967_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram967_run8.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a285))).map Grid.toRows)
private def box17503_13_gram967_run16 : Option (Grid 11) := box17503_13_gram967_run16Rows.map Grid.ofRows
private theorem box17503_13_gram967_run16_eq : (box17503_13_gram967_run8.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a285)) = box17503_13_gram967_run16 := by decide +kernel

private def box17503_13_gram967_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram967_run16.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a2))).map Grid.toRows)
private def box17503_13_gram967_run24 : Option (Grid 11) := box17503_13_gram967_run24Rows.map Grid.ofRows
private theorem box17503_13_gram967_run24_eq : (box17503_13_gram967_run16.bind (run row17503Orientation.signs 8 0xa041409890a2905292a1a941954391a29381a941927691a2)) = box17503_13_gram967_run24 := by decide +kernel

private def box17503_13_gram967_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram967_run24.bind (run row17503Orientation.signs 4 0xa041409890a29052))).map Grid.toRows)
private def box17503_13_gram967_run32 : Option (Grid 11) := box17503_13_gram967_run32Rows.map Grid.ofRows
private theorem box17503_13_gram967_run32_eq : (box17503_13_gram967_run24.bind (run row17503Orientation.signs 4 0xa041409890a29052)) = box17503_13_gram967_run32 := by decide +kernel

private theorem box17503_13_gram967_run : box17503_13_gram966_left.bind (run row17503Orientation.signs 36 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a143814081a25151a850a8918484a1a081) = box17503_13_gram967_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a143814081a25151a850a8918484a1a081 box17503_13_gram967_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a1 box17503_13_gram967_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a285 box17503_13_gram967_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa041409890a2905292a1a941954391a29381a941927691a2 box17503_13_gram967_run24_eq (box17503_13_gram967_run32_eq))))

def box17503_13_gram967 : Tree 11 := .close 36 0xa041409890a2905292a1a941954391a29381a941927691a272a153a89276a28572a182a021a0a28582a0a28582a0a980a285904182a054a143814081a25151a850a8918484a1a081
private theorem box17503_13_gram967_checked : box17503_13_gram967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram966_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram967_run (by decide +kernel)

private def box17503_13_gram968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram966_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25191a851a891a451a484a1a081))).map Grid.toRows)
private def box17503_13_gram968_run0 : Option (Grid 11) := box17503_13_gram968_run0Rows.map Grid.ofRows
private theorem box17503_13_gram968_run0_eq : (box17503_13_gram966_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25191a851a891a451a484a1a081)) = box17503_13_gram968_run0 := by decide +kernel

private def box17503_13_gram968_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram968_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram968_run8 : Option (Grid 11) := box17503_13_gram968_run8Rows.map Grid.ofRows
private theorem box17503_13_gram968_run8_eq : (box17503_13_gram968_run0.bind (run row17503Orientation.signs 7 0xa28582a0a28582a0a28582a0a285)) = box17503_13_gram968_run8 := by decide +kernel

private theorem box17503_13_gram968_run : box17503_13_gram966_right.bind (run row17503Orientation.signs 15 0xa28582a0a28582a0a28582a0a28582a0a25191a851a891a451a484a1a081) = box17503_13_gram968_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa28582a0a28582a0a28582a0a28582a0a25191a851a891a451a484a1a081 box17503_13_gram968_run0_eq (box17503_13_gram968_run8_eq)

private def box17503_13_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram968_run8 0 0 1 8 (140125040652363) false).map Grid.toRows)
private def box17503_13_gram968_left : Option (Grid 11) := box17503_13_gram968_leftRows.map Grid.ofRows
private theorem box17503_13_gram968_left_eq : splitChild? row17503Orientation.signs box17503_13_gram968_run8 0 0 1 8 (140125040652363) false = box17503_13_gram968_left := by decide +kernel

private def box17503_13_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram968_run8 0 0 1 8 (140125040652363) true).map Grid.toRows)
private def box17503_13_gram968_right : Option (Grid 11) := box17503_13_gram968_rightRows.map Grid.ofRows
private theorem box17503_13_gram968_right_eq : splitChild? row17503Orientation.signs box17503_13_gram968_run8 0 0 1 8 (140125040652363) true = box17503_13_gram968_right := by decide +kernel

private def box17503_13_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram968_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a980958050a891849084908384a19381a08140818031))).map Grid.toRows)
private def box17503_13_gram969_run0 : Option (Grid 11) := box17503_13_gram969_run0Rows.map Grid.ofRows
private theorem box17503_13_gram969_run0_eq : (box17503_13_gram968_left.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a980958050a891849084908384a19381a08140818031)) = box17503_13_gram969_run0 := by decide +kernel

private def box17503_13_gram969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram969_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a980958050a8))).map Grid.toRows)
private def box17503_13_gram969_run8 : Option (Grid 11) := box17503_13_gram969_run8Rows.map Grid.ofRows
private theorem box17503_13_gram969_run8_eq : (box17503_13_gram969_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1408121a0a980958050a8)) = box17503_13_gram969_run8 := by decide +kernel

private def box17503_13_gram969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram969_run8.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_13_gram969_run16 : Option (Grid 11) := box17503_13_gram969_run16Rows.map Grid.ofRows
private theorem box17503_13_gram969_run16_eq : (box17503_13_gram969_run8.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_13_gram969_run16 := by decide +kernel

private theorem box17503_13_gram969_run : box17503_13_gram968_left.bind (run row17503Orientation.signs 18 0x4098809490a2905292a1408121a0a980958050a891849084908384a19381a08140818031) = box17503_13_gram969_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x4098809490a2905292a1408121a0a980958050a891849084908384a19381a08140818031 box17503_13_gram969_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809490a2905292a1408121a0a980958050a8 box17503_13_gram969_run8_eq (box17503_13_gram969_run16_eq))

def box17503_13_gram969 : Tree 11 := .close 18 0x4098809490a2905292a1408121a0a980958050a891849084908384a19381a08140818031
private theorem box17503_13_gram969_checked : box17503_13_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram968_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram969_run (by decide +kernel)

private def box17503_13_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram968_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a891a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram970_run0 : Option (Grid 11) := box17503_13_gram970_run0Rows.map Grid.ofRows
private theorem box17503_13_gram970_run0_eq : (box17503_13_gram968_right.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a891a850a8918484a1a3819381a0818031)) = box17503_13_gram970_run0 := by decide +kernel

private def box17503_13_gram970_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram970_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a8))).map Grid.toRows)
private def box17503_13_gram970_run8 : Option (Grid 11) := box17503_13_gram970_run8Rows.map Grid.ofRows
private theorem box17503_13_gram970_run8_eq : (box17503_13_gram970_run0.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a8)) = box17503_13_gram970_run8 := by decide +kernel

private def box17503_13_gram970_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram970_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1))).map Grid.toRows)
private def box17503_13_gram970_run16 : Option (Grid 11) := box17503_13_gram970_run16Rows.map Grid.ofRows
private theorem box17503_13_gram970_run16_eq : (box17503_13_gram970_run8.bind (run row17503Orientation.signs 8 0x4098809490a2905292a1a285a943954354a1)) = box17503_13_gram970_run16 := by decide +kernel

private def box17503_13_gram970_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram970_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_13_gram970_run24 : Option (Grid 11) := box17503_13_gram970_run24Rows.map Grid.ofRows
private theorem box17503_13_gram970_run24_eq : (box17503_13_gram970_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_13_gram970_run24 := by decide +kernel

private theorem box17503_13_gram970_run : box17503_13_gram968_right.bind (run row17503Orientation.signs 25 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a891a850a8918484a1a3819381a0818031) = box17503_13_gram970_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a891a850a8918484a1a3819381a0818031 box17503_13_gram970_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a8 box17503_13_gram970_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x4098809490a2905292a1a285a943954354a1 box17503_13_gram970_run16_eq (box17503_13_gram970_run24_eq)))

def box17503_13_gram970 : Tree 11 := .close 25 0x4098809490a2905292a1a285a943954354a1a981938143814081903182a021a053a891a850a8918484a1a3819381a0818031
private theorem box17503_13_gram970_checked : box17503_13_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram968_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram970_run (by decide +kernel)

def box17503_13_gram968 : Tree 11 := .split 15 0xa28582a0a28582a0a28582a0a28582a0a25191a851a891a451a484a1a081 1 8 (140125040652363) box17503_13_gram969 box17503_13_gram970
private theorem box17503_13_gram968_checked : box17503_13_gram968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram966_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram968_run box17503_13_gram968_left_eq box17503_13_gram968_right_eq box17503_13_gram969_checked box17503_13_gram970_checked

def box17503_13_gram966 : Tree 11 := .split 2 0xa083a381 1 10 (113591201807175) box17503_13_gram967 box17503_13_gram968
private theorem box17503_13_gram966_checked : box17503_13_gram966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram956_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram966_run box17503_13_gram966_left_eq box17503_13_gram966_right_eq box17503_13_gram967_checked box17503_13_gram968_checked

def box17503_13_gram956 : Tree 11 := .split 3 0x408184a18031 8 10 (-113591201807177) box17503_13_gram957 box17503_13_gram966
private theorem box17503_13_gram956_checked : box17503_13_gram956.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram948_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram956_run box17503_13_gram956_left_eq box17503_13_gram956_right_eq box17503_13_gram957_checked box17503_13_gram966_checked

def box17503_13_gram948 : Tree 11 := .split 0 0x0 1 8 (128102879811978) box17503_13_gram949 box17503_13_gram956
theorem box17503_13_gram948_checked : box17503_13_gram948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram912_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram948_run box17503_13_gram948_left_eq box17503_13_gram948_right_eq box17503_13_gram949_checked box17503_13_gram956_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
