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
private def box17503_13_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram454_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_13_gram455_run0 : Option (Grid 11) := box17503_13_gram455_run0Rows.map Grid.ofRows
private theorem box17503_13_gram455_run0_eq : (box17503_13_gram454_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_13_gram455_run0 := by decide +kernel

private theorem box17503_13_gram455_run : box17503_13_gram454_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_13_gram455_run0 :=
  box17503_13_gram455_run0_eq

private def box17503_13_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram455_run0 0 0 8 10 (-113591201807177) false).map Grid.toRows)
private def box17503_13_gram455_left : Option (Grid 11) := box17503_13_gram455_leftRows.map Grid.ofRows
private theorem box17503_13_gram455_left_eq : splitChild? row17503Orientation.signs box17503_13_gram455_run0 0 0 8 10 (-113591201807177) false = box17503_13_gram455_left := by decide +kernel

private def box17503_13_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram455_run0 0 0 8 10 (-113591201807177) true).map Grid.toRows)
private def box17503_13_gram455_right : Option (Grid 11) := box17503_13_gram455_rightRows.map Grid.ofRows
private theorem box17503_13_gram455_right_eq : splitChild? row17503Orientation.signs box17503_13_gram455_run0 0 0 8 10 (-113591201807177) true = box17503_13_gram455_right := by decide +kernel

private def box17503_13_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram455_left.bind (run row17503Orientation.signs 8 0xa04140314381904191a8a28584a140a1a081))).map Grid.toRows)
private def box17503_13_gram456_run0 : Option (Grid 11) := box17503_13_gram456_run0Rows.map Grid.ofRows
private theorem box17503_13_gram456_run0_eq : (box17503_13_gram455_left.bind (run row17503Orientation.signs 8 0xa04140314381904191a8a28584a140a1a081)) = box17503_13_gram456_run0 := by decide +kernel

private def box17503_13_gram456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram456_run0.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_13_gram456_run8 : Option (Grid 11) := box17503_13_gram456_run8Rows.map Grid.ofRows
private theorem box17503_13_gram456_run8_eq : (box17503_13_gram456_run0.bind (run row17503Orientation.signs 1 0xa041)) = box17503_13_gram456_run8 := by decide +kernel

private theorem box17503_13_gram456_run : box17503_13_gram455_left.bind (run row17503Orientation.signs 9 0xa04140314381904191a8a28584a140a1a081) = box17503_13_gram456_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0xa04140314381904191a8a28584a140a1a081 box17503_13_gram456_run0_eq (box17503_13_gram456_run8_eq)

private def box17503_13_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram456_run8 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram456_left : Option (Grid 11) := box17503_13_gram456_leftRows.map Grid.ofRows
private theorem box17503_13_gram456_left_eq : splitChild? row17503Orientation.signs box17503_13_gram456_run8 0 0 1 8 (188213684013902) false = box17503_13_gram456_left := by decide +kernel

private def box17503_13_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram456_run8 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram456_right : Option (Grid 11) := box17503_13_gram456_rightRows.map Grid.ofRows
private theorem box17503_13_gram456_right_eq : splitChild? row17503Orientation.signs box17503_13_gram456_run8 0 0 1 8 (188213684013902) true = box17503_13_gram456_right := by decide +kernel

private def box17503_13_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram456_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031))).map Grid.toRows)
private def box17503_13_gram457_run0 : Option (Grid 11) := box17503_13_gram457_run0Rows.map Grid.ofRows
private theorem box17503_13_gram457_run0_eq : (box17503_13_gram456_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031)) = box17503_13_gram457_run0 := by decide +kernel

private theorem box17503_13_gram457_run : box17503_13_gram456_left.bind (run row17503Orientation.signs 4 0x512050a8a0818031) = box17503_13_gram457_run0 :=
  box17503_13_gram457_run0_eq

private def box17503_13_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram457_run0 0 0 1 10 (82646686433206) false).map Grid.toRows)
private def box17503_13_gram457_left : Option (Grid 11) := box17503_13_gram457_leftRows.map Grid.ofRows
private theorem box17503_13_gram457_left_eq : splitChild? row17503Orientation.signs box17503_13_gram457_run0 0 0 1 10 (82646686433206) false = box17503_13_gram457_left := by decide +kernel

private def box17503_13_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram457_run0 0 0 1 10 (82646686433206) true).map Grid.toRows)
private def box17503_13_gram457_right : Option (Grid 11) := box17503_13_gram457_rightRows.map Grid.ofRows
private theorem box17503_13_gram457_right_eq : splitChild? row17503Orientation.signs box17503_13_gram457_run0 0 0 1 10 (82646686433206) true = box17503_13_gram457_right := by decide +kernel

private def box17503_13_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram457_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251215051a8918484a1a081a941))).map Grid.toRows)
private def box17503_13_gram458_run0 : Option (Grid 11) := box17503_13_gram458_run0Rows.map Grid.ofRows
private theorem box17503_13_gram458_run0_eq : (box17503_13_gram457_left.bind (run row17503Orientation.signs 8 0xa21021a99276a251725121a097a175a1a251215051a8918484a1a081a941)) = box17503_13_gram458_run0 := by decide +kernel

private def box17503_13_gram458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram458_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a251725121a097a1))).map Grid.toRows)
private def box17503_13_gram458_run8 : Option (Grid 11) := box17503_13_gram458_run8Rows.map Grid.ofRows
private theorem box17503_13_gram458_run8_eq : (box17503_13_gram458_run0.bind (run row17503Orientation.signs 7 0xa21021a99276a251725121a097a1)) = box17503_13_gram458_run8 := by decide +kernel

private theorem box17503_13_gram458_run : box17503_13_gram457_left.bind (run row17503Orientation.signs 15 0xa21021a99276a251725121a097a175a1a251215051a8918484a1a081a941) = box17503_13_gram458_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a251725121a097a175a1a251215051a8918484a1a081a941 box17503_13_gram458_run0_eq (box17503_13_gram458_run8_eq)

def box17503_13_gram458 : Tree 11 := .close 15 0xa21021a99276a251725121a097a175a1a251215051a8918484a1a081a941
private theorem box17503_13_gram458_checked : box17503_13_gram458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram457_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram458_run (by decide +kernel)

private def box17503_13_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram457_right.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a94121a0512091a850a884a1a081))).map Grid.toRows)
private def box17503_13_gram459_run0 : Option (Grid 11) := box17503_13_gram459_run0Rows.map Grid.ofRows
private theorem box17503_13_gram459_run0_eq : (box17503_13_gram457_right.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a94121a0512091a850a884a1a081)) = box17503_13_gram459_run0 := by decide +kernel

private def box17503_13_gram459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram459_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a1))).map Grid.toRows)
private def box17503_13_gram459_run8 : Option (Grid 11) := box17503_13_gram459_run8Rows.map Grid.ofRows
private theorem box17503_13_gram459_run8_eq : (box17503_13_gram459_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a1)) = box17503_13_gram459_run8 := by decide +kernel

private def box17503_13_gram459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram459_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251))).map Grid.toRows)
private def box17503_13_gram459_run16 : Option (Grid 11) := box17503_13_gram459_run16Rows.map Grid.ofRows
private theorem box17503_13_gram459_run16_eq : (box17503_13_gram459_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251)) = box17503_13_gram459_run16 := by decide +kernel

private def box17503_13_gram459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram459_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a2))).map Grid.toRows)
private def box17503_13_gram459_run24 : Option (Grid 11) := box17503_13_gram459_run24Rows.map Grid.ofRows
private theorem box17503_13_gram459_run24_eq : (box17503_13_gram459_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276329491a2)) = box17503_13_gram459_run24 := by decide +kernel

private theorem box17503_13_gram459_run : box17503_13_gram457_right.bind (run row17503Orientation.signs 32 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a94121a0512091a850a884a1a081) = box17503_13_gram459_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a94121a0512091a850a884a1a081 box17503_13_gram459_run0_eq (run_from_eq row17503Orientation.signs 8 16 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a1 box17503_13_gram459_run8_eq (run_from_eq row17503Orientation.signs 8 8 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251 box17503_13_gram459_run16_eq (box17503_13_gram459_run24_eq)))

def box17503_13_gram459 : Tree 11 := .close 32 0xa941a9212130321021a99276329491a292a142a1a251725121a09276a2517251425121a075a154a1a25151a8938497a14381a94121a0512091a850a884a1a081
private theorem box17503_13_gram459_checked : box17503_13_gram459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram457_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram459_run (by decide +kernel)

def box17503_13_gram457 : Tree 11 := .split 4 0x512050a8a0818031 1 10 (82646686433206) box17503_13_gram458 box17503_13_gram459
private theorem box17503_13_gram457_checked : box17503_13_gram457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram456_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram457_run box17503_13_gram457_left_eq box17503_13_gram457_right_eq box17503_13_gram458_checked box17503_13_gram459_checked

private def box17503_13_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram456_right.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_13_gram460_run0 : Option (Grid 11) := box17503_13_gram460_run0Rows.map Grid.ofRows
private theorem box17503_13_gram460_run0_eq : (box17503_13_gram456_right.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031)) = box17503_13_gram460_run0 := by decide +kernel

private def box17503_13_gram460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run0.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8))).map Grid.toRows)
private def box17503_13_gram460_run8 : Option (Grid 11) := box17503_13_gram460_run8Rows.map Grid.ofRows
private theorem box17503_13_gram460_run8_eq : (box17503_13_gram460_run0.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8)) = box17503_13_gram460_run8 := by decide +kernel

private def box17503_13_gram460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run8.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1))).map Grid.toRows)
private def box17503_13_gram460_run16 : Option (Grid 11) := box17503_13_gram460_run16Rows.map Grid.ofRows
private theorem box17503_13_gram460_run16_eq : (box17503_13_gram460_run8.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1)) = box17503_13_gram460_run16 := by decide +kernel

private def box17503_13_gram460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run16.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1))).map Grid.toRows)
private def box17503_13_gram460_run24 : Option (Grid 11) := box17503_13_gram460_run24Rows.map Grid.ofRows
private theorem box17503_13_gram460_run24_eq : (box17503_13_gram460_run16.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1)) = box17503_13_gram460_run24 := by decide +kernel

private def box17503_13_gram460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run24.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198))).map Grid.toRows)
private def box17503_13_gram460_run32 : Option (Grid 11) := box17503_13_gram460_run32Rows.map Grid.ofRows
private theorem box17503_13_gram460_run32_eq : (box17503_13_gram460_run24.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198)) = box17503_13_gram460_run32 := by decide +kernel

private def box17503_13_gram460_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run32.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0))).map Grid.toRows)
private def box17503_13_gram460_run40 : Option (Grid 11) := box17503_13_gram460_run40Rows.map Grid.ofRows
private theorem box17503_13_gram460_run40_eq : (box17503_13_gram460_run32.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0)) = box17503_13_gram460_run40 := by decide +kernel

private def box17503_13_gram460_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run40.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a0))).map Grid.toRows)
private def box17503_13_gram460_run48 : Option (Grid 11) := box17503_13_gram460_run48Rows.map Grid.ofRows
private theorem box17503_13_gram460_run48_eq : (box17503_13_gram460_run40.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a0)) = box17503_13_gram460_run48 := by decide +kernel

private def box17503_13_gram460_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run48.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a285))).map Grid.toRows)
private def box17503_13_gram460_run56 : Option (Grid 11) := box17503_13_gram460_run56Rows.map Grid.ofRows
private theorem box17503_13_gram460_run56_eq : (box17503_13_gram460_run48.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a285)) = box17503_13_gram460_run56 := by decide +kernel

private def box17503_13_gram460_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run56.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a285))).map Grid.toRows)
private def box17503_13_gram460_run64 : Option (Grid 11) := box17503_13_gram460_run64Rows.map Grid.ofRows
private theorem box17503_13_gram460_run64_eq : (box17503_13_gram460_run56.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a285)) = box17503_13_gram460_run64 := by decide +kernel

private def box17503_13_gram460_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram460_run64.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a2419241))).map Grid.toRows)
private def box17503_13_gram460_run72 : Option (Grid 11) := box17503_13_gram460_run72Rows.map Grid.ofRows
private theorem box17503_13_gram460_run72_eq : (box17503_13_gram460_run64.bind (run row17503Orientation.signs 8 0xa09290829052a942a04242a1a2419241)) = box17503_13_gram460_run72 := by decide +kernel

private theorem box17503_13_gram460_run : box17503_13_gram456_right.bind (run row17503Orientation.signs 80 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031) = box17503_13_gram460_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031 box17503_13_gram460_run0_eq (run_from_eq row17503Orientation.signs 8 64 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8 box17503_13_gram460_run8_eq (run_from_eq row17503Orientation.signs 8 56 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a1 box17503_13_gram460_run16_eq (run_from_eq row17503Orientation.signs 8 48 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1 box17503_13_gram460_run24_eq (run_from_eq row17503Orientation.signs 8 40 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198 box17503_13_gram460_run32_eq (run_from_eq row17503Orientation.signs 8 32 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0 box17503_13_gram460_run40_eq (run_from_eq row17503Orientation.signs 8 24 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a0 box17503_13_gram460_run48_eq (run_from_eq row17503Orientation.signs 8 16 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a285 box17503_13_gram460_run56_eq (run_from_eq row17503Orientation.signs 8 8 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a285 box17503_13_gram460_run64_eq (box17503_13_gram460_run72_eq)))))))))

def box17503_13_gram460 : Tree 11 := .close 80 0xa09290829052a942a04242a1a241924182314280213032a84298927682a5a28572a142a1a2718231321072969276a28592a172a1823121a03210a285823142a021a03210a285823121a03210a25121a0a25121a05198954354a1a25121a05198954354a1a25121a051989084954354a1a041403153a851989384954397a154a14381a941a341512053a891a851a850a8938484a140a1a3814381a08184318031
private theorem box17503_13_gram460_checked : box17503_13_gram460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram456_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram460_run (by decide +kernel)

def box17503_13_gram456 : Tree 11 := .split 9 0xa04140314381904191a8a28584a140a1a081 1 8 (188213684013902) box17503_13_gram457 box17503_13_gram460
private theorem box17503_13_gram456_checked : box17503_13_gram456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram455_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram456_run box17503_13_gram456_left_eq box17503_13_gram456_right_eq box17503_13_gram457_checked box17503_13_gram460_checked

private def box17503_13_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram455_right.bind (run row17503Orientation.signs 2 0xa04191a8))).map Grid.toRows)
private def box17503_13_gram461_run0 : Option (Grid 11) := box17503_13_gram461_run0Rows.map Grid.ofRows
private theorem box17503_13_gram461_run0_eq : (box17503_13_gram455_right.bind (run row17503Orientation.signs 2 0xa04191a8)) = box17503_13_gram461_run0 := by decide +kernel

private theorem box17503_13_gram461_run : box17503_13_gram455_right.bind (run row17503Orientation.signs 2 0xa04191a8) = box17503_13_gram461_run0 :=
  box17503_13_gram461_run0_eq

private def box17503_13_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram461_run0 0 0 1 8 (188213684013902) false).map Grid.toRows)
private def box17503_13_gram461_left : Option (Grid 11) := box17503_13_gram461_leftRows.map Grid.ofRows
private theorem box17503_13_gram461_left_eq : splitChild? row17503Orientation.signs box17503_13_gram461_run0 0 0 1 8 (188213684013902) false = box17503_13_gram461_left := by decide +kernel

private def box17503_13_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram461_run0 0 0 1 8 (188213684013902) true).map Grid.toRows)
private def box17503_13_gram461_right : Option (Grid 11) := box17503_13_gram461_rightRows.map Grid.ofRows
private theorem box17503_13_gram461_right_eq : splitChild? row17503Orientation.signs box17503_13_gram461_run0 0 0 1 8 (188213684013902) true = box17503_13_gram461_right := by decide +kernel

private def box17503_13_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram461_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram462_run0 : Option (Grid 11) := box17503_13_gram462_run0Rows.map Grid.ofRows
private theorem box17503_13_gram462_run0_eq : (box17503_13_gram461_left.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031)) = box17503_13_gram462_run0 := by decide +kernel

private def box17503_13_gram462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a8))).map Grid.toRows)
private def box17503_13_gram462_run8 : Option (Grid 11) := box17503_13_gram462_run8Rows.map Grid.ofRows
private theorem box17503_13_gram462_run8_eq : (box17503_13_gram462_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a8)) = box17503_13_gram462_run8 := by decide +kernel

private def box17503_13_gram462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a89384))).map Grid.toRows)
private def box17503_13_gram462_run16 : Option (Grid 11) := box17503_13_gram462_run16Rows.map Grid.ofRows
private theorem box17503_13_gram462_run16_eq : (box17503_13_gram462_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a89384)) = box17503_13_gram462_run16 := by decide +kernel

private def box17503_13_gram462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0))).map Grid.toRows)
private def box17503_13_gram462_run24 : Option (Grid 11) := box17503_13_gram462_run24Rows.map Grid.ofRows
private theorem box17503_13_gram462_run24_eq : (box17503_13_gram462_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0)) = box17503_13_gram462_run24 := by decide +kernel

private def box17503_13_gram462_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276))).map Grid.toRows)
private def box17503_13_gram462_run32 : Option (Grid 11) := box17503_13_gram462_run32Rows.map Grid.ofRows
private theorem box17503_13_gram462_run32_eq : (box17503_13_gram462_run24.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276)) = box17503_13_gram462_run32 := by decide +kernel

private def box17503_13_gram462_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a29052))).map Grid.toRows)
private def box17503_13_gram462_run40 : Option (Grid 11) := box17503_13_gram462_run40Rows.map Grid.ofRows
private theorem box17503_13_gram462_run40_eq : (box17503_13_gram462_run32.bind (run row17503Orientation.signs 8 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a29052)) = box17503_13_gram462_run40 := by decide +kernel

private def box17503_13_gram462_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram462_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1))).map Grid.toRows)
private def box17503_13_gram462_run48 : Option (Grid 11) := box17503_13_gram462_run48Rows.map Grid.ofRows
private theorem box17503_13_gram462_run48_eq : (box17503_13_gram462_run40.bind (run row17503Orientation.signs 7 0x21a7219772969276976297a192a1)) = box17503_13_gram462_run48 := by decide +kernel

private theorem box17503_13_gram462_run : box17503_13_gram461_left.bind (run row17503Orientation.signs 55 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031) = box17503_13_gram462_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031 box17503_13_gram462_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a8 box17503_13_gram462_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a89384 box17503_13_gram462_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0 box17503_13_gram462_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276 box17503_13_gram462_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a29052 box17503_13_gram462_run40_eq (box17503_13_gram462_run48_eq))))))

def box17503_13_gram462 : Tree 11 := .close 55 0x21a7219772969276976297a192a1a94121a0a92072969276a28591a2905292a1a2517251502182a021a072969276a28592a1a251725182a021a0a25121a0954397a175a154a1a251a98051a893849084518390a14381a9419041215053a851a850a8918484a140a1a381a0818031
private theorem box17503_13_gram462_checked : box17503_13_gram462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram461_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram462_run (by decide +kernel)

private def box17503_13_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram461_right.bind (run row17503Orientation.signs 8 0xa0419041403140a14381a08184318031))).map Grid.toRows)
private def box17503_13_gram463_run0 : Option (Grid 11) := box17503_13_gram463_run0Rows.map Grid.ofRows
private theorem box17503_13_gram463_run0_eq : (box17503_13_gram461_right.bind (run row17503Orientation.signs 8 0xa0419041403140a14381a08184318031)) = box17503_13_gram463_run0 := by decide +kernel

private theorem box17503_13_gram463_run : box17503_13_gram461_right.bind (run row17503Orientation.signs 8 0xa0419041403140a14381a08184318031) = box17503_13_gram463_run0 :=
  box17503_13_gram463_run0_eq

private def box17503_13_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram463_run0 0 0 8 10 (-107402298732383) false).map Grid.toRows)
private def box17503_13_gram463_left : Option (Grid 11) := box17503_13_gram463_leftRows.map Grid.ofRows
private theorem box17503_13_gram463_left_eq : splitChild? row17503Orientation.signs box17503_13_gram463_run0 0 0 8 10 (-107402298732383) false = box17503_13_gram463_left := by decide +kernel

private def box17503_13_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram463_run0 0 0 8 10 (-107402298732383) true).map Grid.toRows)
private def box17503_13_gram463_right : Option (Grid 11) := box17503_13_gram463_rightRows.map Grid.ofRows
private theorem box17503_13_gram463_right_eq : splitChild? row17503Orientation.signs box17503_13_gram463_run0 0 0 8 10 (-107402298732383) true = box17503_13_gram463_right := by decide +kernel

private def box17503_13_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram463_left.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram464_run0 : Option (Grid 11) := box17503_13_gram464_run0Rows.map Grid.ofRows
private theorem box17503_13_gram464_run0_eq : (box17503_13_gram463_left.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a140a1a381a081)) = box17503_13_gram464_run0 := by decide +kernel

private def box17503_13_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run0.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a94121505120))).map Grid.toRows)
private def box17503_13_gram464_run8 : Option (Grid 11) := box17503_13_gram464_run8Rows.map Grid.ofRows
private theorem box17503_13_gram464_run8_eq : (box17503_13_gram464_run0.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a94121505120)) = box17503_13_gram464_run8 := by decide +kernel

private def box17503_13_gram464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run8.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041))).map Grid.toRows)
private def box17503_13_gram464_run16 : Option (Grid 11) := box17503_13_gram464_run16Rows.map Grid.ofRows
private theorem box17503_13_gram464_run16_eq : (box17503_13_gram464_run8.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041)) = box17503_13_gram464_run16 := by decide +kernel

private def box17503_13_gram464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run16.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a0))).map Grid.toRows)
private def box17503_13_gram464_run24 : Option (Grid 11) := box17503_13_gram464_run24Rows.map Grid.ofRows
private theorem box17503_13_gram464_run24_eq : (box17503_13_gram464_run16.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a0)) = box17503_13_gram464_run24 := by decide +kernel

private def box17503_13_gram464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run24.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1))).map Grid.toRows)
private def box17503_13_gram464_run32 : Option (Grid 11) := box17503_13_gram464_run32Rows.map Grid.ofRows
private theorem box17503_13_gram464_run32_eq : (box17503_13_gram464_run24.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1)) = box17503_13_gram464_run32 := by decide +kernel

private def box17503_13_gram464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run32.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a084903210409890529276))).map Grid.toRows)
private def box17503_13_gram464_run40 : Option (Grid 11) := box17503_13_gram464_run40Rows.map Grid.ofRows
private theorem box17503_13_gram464_run40_eq : (box17503_13_gram464_run32.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a084903210409890529276)) = box17503_13_gram464_run40 := by decide +kernel

private def box17503_13_gram464_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run40.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084))).map Grid.toRows)
private def box17503_13_gram464_run48 : Option (Grid 11) := box17503_13_gram464_run48Rows.map Grid.ofRows
private theorem box17503_13_gram464_run48_eq : (box17503_13_gram464_run40.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084)) = box17503_13_gram464_run48 := by decide +kernel

private def box17503_13_gram464_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run48.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a941849093809180429892769084))).map Grid.toRows)
private def box17503_13_gram464_run56 : Option (Grid 11) := box17503_13_gram464_run56Rows.map Grid.ofRows
private theorem box17503_13_gram464_run56_eq : (box17503_13_gram464_run48.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a14381a941849093809180429892769084)) = box17503_13_gram464_run56 := by decide +kernel

private def box17503_13_gram464_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run56.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a1))).map Grid.toRows)
private def box17503_13_gram464_run64 : Option (Grid 11) := box17503_13_gram464_run64Rows.map Grid.ofRows
private theorem box17503_13_gram464_run64_eq : (box17503_13_gram464_run56.bind (run row17503Orientation.signs 8 0x321032a8a28521a4829482544293824392a142a1)) = box17503_13_gram464_run64 := by decide +kernel

private def box17503_13_gram464_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram464_run64.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_13_gram464_run72 : Option (Grid 11) := box17503_13_gram464_run72Rows.map Grid.ofRows
private theorem box17503_13_gram464_run72_eq : (box17503_13_gram464_run64.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_13_gram464_run72 := by decide +kernel

private theorem box17503_13_gram464_run : box17503_13_gram463_left.bind (run row17503Orientation.signs 74 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a140a1a381a081) = box17503_13_gram464_run72 :=
  run_from_eq row17503Orientation.signs 8 66 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a140a1a381a081 box17503_13_gram464_run0_eq (run_from_eq row17503Orientation.signs 8 58 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a94121505120 box17503_13_gram464_run8_eq (run_from_eq row17503Orientation.signs 8 50 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041 box17503_13_gram464_run16_eq (run_from_eq row17503Orientation.signs 8 42 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a0 box17503_13_gram464_run24_eq (run_from_eq row17503Orientation.signs 8 34 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1 box17503_13_gram464_run32_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a084903210409890529276 box17503_13_gram464_run40_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084 box17503_13_gram464_run48_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a8a28521a4829482544293824392a142a14381a941849093809180429892769084 box17503_13_gram464_run56_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a8a28521a4829482544293824392a142a1 box17503_13_gram464_run64_eq (box17503_13_gram464_run72_eq)))))))))

def box17503_13_gram464 : Tree 11 := .close 74 0x321032a8a28521a4829482544293824392a142a14381a94184909380918042989276908490a297a192a1a9418231849091809084905292a121a0849032104098905292769543a2517251502121a09380905292a1a251927672514251502121a0a25121a050a882a59084954375a154a1a251a041403151a897a193814381a9412150512053a891a851a850a884a140a1a381a081
private theorem box17503_13_gram464_checked : box17503_13_gram464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram463_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram464_run (by decide +kernel)

private def box17503_13_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram463_right.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150512053a891a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram465_run0 : Option (Grid 11) := box17503_13_gram465_run0Rows.map Grid.ofRows
private theorem box17503_13_gram465_run0_eq : (box17503_13_gram463_right.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150512053a891a851a850a884a1a381a081)) = box17503_13_gram465_run0 := by decide +kernel

private def box17503_13_gram465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run0.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150))).map Grid.toRows)
private def box17503_13_gram465_run8 : Option (Grid 11) := box17503_13_gram465_run8Rows.map Grid.ofRows
private theorem box17503_13_gram465_run8_eq : (box17503_13_gram465_run0.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150)) = box17503_13_gram465_run8 := by decide +kernel

private def box17503_13_gram465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run8.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1))).map Grid.toRows)
private def box17503_13_gram465_run16 : Option (Grid 11) := box17503_13_gram465_run16Rows.map Grid.ofRows
private theorem box17503_13_gram465_run16_eq : (box17503_13_gram465_run8.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1)) = box17503_13_gram465_run16 := by decide +kernel

private def box17503_13_gram465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run16.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a0))).map Grid.toRows)
private def box17503_13_gram465_run24 : Option (Grid 11) := box17503_13_gram465_run24Rows.map Grid.ofRows
private theorem box17503_13_gram465_run24_eq : (box17503_13_gram465_run16.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a0)) = box17503_13_gram465_run24 := by decide +kernel

private def box17503_13_gram465_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run24.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a0938042989276))).map Grid.toRows)
private def box17503_13_gram465_run32 : Option (Grid 11) := box17503_13_gram465_run32Rows.map Grid.ofRows
private theorem box17503_13_gram465_run32_eq : (box17503_13_gram465_run24.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a0938042989276)) = box17503_13_gram465_run32 := by decide +kernel

private def box17503_13_gram465_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run32.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2))).map Grid.toRows)
private def box17503_13_gram465_run40 : Option (Grid 11) := box17503_13_gram465_run40Rows.map Grid.ofRows
private theorem box17503_13_gram465_run40_eq : (box17503_13_gram465_run32.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2)) = box17503_13_gram465_run40 := by decide +kernel

private def box17503_13_gram465_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run40.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490))).map Grid.toRows)
private def box17503_13_gram465_run48 : Option (Grid 11) := box17503_13_gram465_run48Rows.map Grid.ofRows
private theorem box17503_13_gram465_run48_eq : (box17503_13_gram465_run40.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490)) = box17503_13_gram465_run48 := by decide +kernel

private def box17503_13_gram465_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run48.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a1))).map Grid.toRows)
private def box17503_13_gram465_run56 : Option (Grid 11) := box17503_13_gram465_run56Rows.map Grid.ofRows
private theorem box17503_13_gram465_run56_eq : (box17503_13_gram465_run48.bind (run row17503Orientation.signs 8 0x2098927682a5829490848254429390a2a09297a1)) = box17503_13_gram465_run56 := by decide +kernel

private def box17503_13_gram465_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram465_run56.bind (run row17503Orientation.signs 2 0x20989276))).map Grid.toRows)
private def box17503_13_gram465_run64 : Option (Grid 11) := box17503_13_gram465_run64Rows.map Grid.ofRows
private theorem box17503_13_gram465_run64_eq : (box17503_13_gram465_run56.bind (run row17503Orientation.signs 2 0x20989276)) = box17503_13_gram465_run64 := by decide +kernel

private theorem box17503_13_gram465_run : box17503_13_gram463_right.bind (run row17503Orientation.signs 66 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150512053a891a851a850a884a1a381a081) = box17503_13_gram465_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150512053a891a851a850a884a1a381a081 box17503_13_gram465_run0_eq (run_from_eq row17503Orientation.signs 8 50 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150 box17503_13_gram465_run8_eq (run_from_eq row17503Orientation.signs 8 42 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1 box17503_13_gram465_run16_eq (run_from_eq row17503Orientation.signs 8 34 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a0 box17503_13_gram465_run24_eq (run_from_eq row17503Orientation.signs 8 26 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a0938042989276 box17503_13_gram465_run32_eq (run_from_eq row17503Orientation.signs 8 18 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2 box17503_13_gram465_run40_eq (run_from_eq row17503Orientation.signs 8 10 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490 box17503_13_gram465_run48_eq (run_from_eq row17503Orientation.signs 8 2 0x2098927682a5829490848254429390a2a09297a1 box17503_13_gram465_run56_eq (box17503_13_gram465_run64_eq))))))))

def box17503_13_gram465 : Tree 11 := .close 66 0x2098927682a5829490848254429390a2a09297a192a142a14381a2517251a941a0418490938091802130421032104098329491a2905242a1a251502121a093804298927682a5905292a1a25172514251502121a09276a251725121a09084954375a154a1a251403151a8938497a14381a9412150512053a891a851a850a884a1a381a081
private theorem box17503_13_gram465_checked : box17503_13_gram465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram463_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram465_run (by decide +kernel)

def box17503_13_gram463 : Tree 11 := .split 8 0xa0419041403140a14381a08184318031 8 10 (-107402298732383) box17503_13_gram464 box17503_13_gram465
private theorem box17503_13_gram463_checked : box17503_13_gram463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram461_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram463_run box17503_13_gram463_left_eq box17503_13_gram463_right_eq box17503_13_gram464_checked box17503_13_gram465_checked

def box17503_13_gram461 : Tree 11 := .split 2 0xa04191a8 1 8 (188213684013902) box17503_13_gram462 box17503_13_gram463
private theorem box17503_13_gram461_checked : box17503_13_gram461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram455_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram461_run box17503_13_gram461_left_eq box17503_13_gram461_right_eq box17503_13_gram462_checked box17503_13_gram463_checked

def box17503_13_gram455 : Tree 11 := .split 2 0x40314381 8 10 (-113591201807177) box17503_13_gram456 box17503_13_gram461
theorem box17503_13_gram455_checked : box17503_13_gram455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram454_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram455_run box17503_13_gram455_left_eq box17503_13_gram455_right_eq box17503_13_gram456_checked box17503_13_gram461_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
