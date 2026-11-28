module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram643_run : box17503_15_gram617_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram617_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram617_right

private def box17503_15_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_right 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram643_left : Option (Grid 11) := box17503_15_gram643_leftRows.map Grid.ofRows
private theorem box17503_15_gram643_left_eq : splitChild? row17503Orientation.signs box17503_15_gram617_right 0 0 1 8 (177226635255925) false = box17503_15_gram643_left := by decide +kernel

private def box17503_15_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram617_right 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram643_right : Option (Grid 11) := box17503_15_gram643_rightRows.map Grid.ofRows
private theorem box17503_15_gram643_right_eq : splitChild? row17503Orientation.signs box17503_15_gram617_right 0 0 1 8 (177226635255925) true = box17503_15_gram643_right := by decide +kernel

private def box17503_15_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram643_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183a08153a870a887a3a083a381a0818031))).map Grid.toRows)
private def box17503_15_gram644_run0 : Option (Grid 11) := box17503_15_gram644_run0Rows.map Grid.ofRows
private theorem box17503_15_gram644_run0_eq : (box17503_15_gram643_left.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183a08153a870a887a3a083a381a0818031)) = box17503_15_gram644_run0 := by decide +kernel

private def box17503_15_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183))).map Grid.toRows)
private def box17503_15_gram644_run8 : Option (Grid 11) := box17503_15_gram644_run8Rows.map Grid.ofRows
private theorem box17503_15_gram644_run8_eq : (box17503_15_gram644_run0.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183)) = box17503_15_gram644_run8 := by decide +kernel

private def box17503_15_gram644_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187))).map Grid.toRows)
private def box17503_15_gram644_run16 : Option (Grid 11) := box17503_15_gram644_run16Rows.map Grid.ofRows
private theorem box17503_15_gram644_run16_eq : (box17503_15_gram644_run8.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187)) = box17503_15_gram644_run16 := by decide +kernel

private def box17503_15_gram644_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a1))).map Grid.toRows)
private def box17503_15_gram644_run24 : Option (Grid 11) := box17503_15_gram644_run24Rows.map Grid.ofRows
private theorem box17503_15_gram644_run24_eq : (box17503_15_gram644_run16.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a1)) = box17503_15_gram644_run24 := by decide +kernel

private def box17503_15_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a0))).map Grid.toRows)
private def box17503_15_gram644_run32 : Option (Grid 11) := box17503_15_gram644_run32Rows.map Grid.ofRows
private theorem box17503_15_gram644_run32_eq : (box17503_15_gram644_run24.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a0)) = box17503_15_gram644_run32 := by decide +kernel

private def box17503_15_gram644_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184))).map Grid.toRows)
private def box17503_15_gram644_run40 : Option (Grid 11) := box17503_15_gram644_run40Rows.map Grid.ofRows
private theorem box17503_15_gram644_run40_eq : (box17503_15_gram644_run32.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184)) = box17503_15_gram644_run40 := by decide +kernel

private def box17503_15_gram644_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781))).map Grid.toRows)
private def box17503_15_gram644_run48 : Option (Grid 11) := box17503_15_gram644_run48Rows.map Grid.ofRows
private theorem box17503_15_gram644_run48_eq : (box17503_15_gram644_run40.bind (run row17503Orientation.signs 8 0x92a1a291a251a941a92121a0518792767285918491a275a19781)) = box17503_15_gram644_run48 := by decide +kernel

private def box17503_15_gram644_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram644_run48.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921))).map Grid.toRows)
private def box17503_15_gram644_run56 : Option (Grid 11) := box17503_15_gram644_run56Rows.map Grid.ofRows
private theorem box17503_15_gram644_run56_eq : (box17503_15_gram644_run48.bind (run row17503Orientation.signs 5 0x92a1a291a251a941a921)) = box17503_15_gram644_run56 := by decide +kernel

private theorem box17503_15_gram644_run : box17503_15_gram643_left.bind (run row17503Orientation.signs 61 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183a08153a870a887a3a083a381a0818031) = box17503_15_gram644_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183a08153a870a887a3a083a381a0818031 box17503_15_gram644_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183 box17503_15_gram644_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187 box17503_15_gram644_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a1 box17503_15_gram644_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a0 box17503_15_gram644_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184 box17503_15_gram644_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x92a1a291a251a941a92121a0518792767285918491a275a19781 box17503_15_gram644_run48_eq (box17503_15_gram644_run56_eq)))))))

def box17503_15_gram644 : Tree 11 := .close 61 0x92a1a291a251a941a92121a0518792767285918491a275a19781a25184a082a021a05187927672859184a97475a174a140a19781a25184a082a021a075a871a85187a0879183708387a175a184a140a193817451a25184a05187a08787a5918375a154a140a151a85183a08153a870a887a3a083a381a0818031
private theorem box17503_15_gram644_checked : box17503_15_gram644.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram643_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram644_run (by decide +kernel)

private def box17503_15_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram643_right.bind (run row17503Orientation.signs 4 0xa083a38184318031))).map Grid.toRows)
private def box17503_15_gram645_run0 : Option (Grid 11) := box17503_15_gram645_run0Rows.map Grid.ofRows
private theorem box17503_15_gram645_run0_eq : (box17503_15_gram643_right.bind (run row17503Orientation.signs 4 0xa083a38184318031)) = box17503_15_gram645_run0 := by decide +kernel

private theorem box17503_15_gram645_run : box17503_15_gram643_right.bind (run row17503Orientation.signs 4 0xa083a38184318031) = box17503_15_gram645_run0 :=
  box17503_15_gram645_run0_eq

private def box17503_15_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram645_run0 0 0 1 10 (66030530111298) false).map Grid.toRows)
private def box17503_15_gram645_left : Option (Grid 11) := box17503_15_gram645_leftRows.map Grid.ofRows
private theorem box17503_15_gram645_left_eq : splitChild? row17503Orientation.signs box17503_15_gram645_run0 0 0 1 10 (66030530111298) false = box17503_15_gram645_left := by decide +kernel

private def box17503_15_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram645_run0 0 0 1 10 (66030530111298) true).map Grid.toRows)
private def box17503_15_gram645_right : Option (Grid 11) := box17503_15_gram645_rightRows.map Grid.ofRows
private theorem box17503_15_gram645_right_eq : splitChild? row17503Orientation.signs box17503_15_gram645_run0 0 0 1 10 (66030530111298) true = box17503_15_gram645_right := by decide +kernel

private def box17503_15_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram645_left.bind (run row17503Orientation.signs 8 0x75a15183438175a853a851a887a384a1a381a371))).map Grid.toRows)
private def box17503_15_gram646_run0 : Option (Grid 11) := box17503_15_gram646_run0Rows.map Grid.ofRows
private theorem box17503_15_gram646_run0_eq : (box17503_15_gram645_left.bind (run row17503Orientation.signs 8 0x75a15183438175a853a851a887a384a1a381a371)) = box17503_15_gram646_run0 := by decide +kernel

private def box17503_15_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram646_run0.bind (run row17503Orientation.signs 2 0x75a15183))).map Grid.toRows)
private def box17503_15_gram646_run8 : Option (Grid 11) := box17503_15_gram646_run8Rows.map Grid.ofRows
private theorem box17503_15_gram646_run8_eq : (box17503_15_gram646_run0.bind (run row17503Orientation.signs 2 0x75a15183)) = box17503_15_gram646_run8 := by decide +kernel

private theorem box17503_15_gram646_run : box17503_15_gram645_left.bind (run row17503Orientation.signs 10 0x75a15183438175a853a851a887a384a1a381a371) = box17503_15_gram646_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x75a15183438175a853a851a887a384a1a381a371 box17503_15_gram646_run0_eq (box17503_15_gram646_run8_eq)

private def box17503_15_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram646_run8 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram646_left : Option (Grid 11) := box17503_15_gram646_leftRows.map Grid.ofRows
private theorem box17503_15_gram646_left_eq : splitChild? row17503Orientation.signs box17503_15_gram646_run8 0 0 8 10 (-66030530111298) false = box17503_15_gram646_left := by decide +kernel

private def box17503_15_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram646_run8 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram646_right : Option (Grid 11) := box17503_15_gram646_rightRows.map Grid.ofRows
private theorem box17503_15_gram646_right_eq : splitChild? row17503Orientation.signs box17503_15_gram646_run8 0 0 8 10 (-66030530111298) true = box17503_15_gram646_right := by decide +kernel

private def box17503_15_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram646_left.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381a25154a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram647_run0 : Option (Grid 11) := box17503_15_gram647_run0Rows.map Grid.ofRows
private theorem box17503_15_gram647_run0_eq : (box17503_15_gram646_left.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381a25154a851a8918487a384a1a381a081)) = box17503_15_gram647_run0 := by decide +kernel

private def box17503_15_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram647_run0.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381))).map Grid.toRows)
private def box17503_15_gram647_run8 : Option (Grid 11) := box17503_15_gram647_run8Rows.map Grid.ofRows
private theorem box17503_15_gram647_run8_eq : (box17503_15_gram647_run0.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381)) = box17503_15_gram647_run8 := by decide +kernel

private def box17503_15_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram647_run8.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a0))).map Grid.toRows)
private def box17503_15_gram647_run16 : Option (Grid 11) := box17503_15_gram647_run16Rows.map Grid.ofRows
private theorem box17503_15_gram647_run16_eq : (box17503_15_gram647_run8.bind (run row17503Orientation.signs 8 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a0)) = box17503_15_gram647_run16 := by decide +kernel

private def box17503_15_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram647_run16.bind (run row17503Orientation.signs 6 0x728582a0a28582a0a25121a0))).map Grid.toRows)
private def box17503_15_gram647_run24 : Option (Grid 11) := box17503_15_gram647_run24Rows.map Grid.ofRows
private theorem box17503_15_gram647_run24_eq : (box17503_15_gram647_run16.bind (run row17503Orientation.signs 6 0x728582a0a28582a0a25121a0)) = box17503_15_gram647_run24 := by decide +kernel

private theorem box17503_15_gram647_run : box17503_15_gram646_left.bind (run row17503Orientation.signs 30 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381a25154a851a8918487a384a1a381a081) = box17503_15_gram647_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381a25154a851a8918487a384a1a381a081 box17503_15_gram647_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381 box17503_15_gram647_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a0 box17503_15_gram647_run16_eq (box17503_15_gram647_run24_eq)))

private def box17503_15_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram647_run24 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram647_left : Option (Grid 11) := box17503_15_gram647_leftRows.map Grid.ofRows
private theorem box17503_15_gram647_left_eq : splitChild? row17503Orientation.signs box17503_15_gram647_run24 0 0 1 8 (189161105121101) false = box17503_15_gram647_left := by decide +kernel

private def box17503_15_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram647_run24 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram647_right : Option (Grid 11) := box17503_15_gram647_rightRows.map Grid.ofRows
private theorem box17503_15_gram647_right_eq : splitChild? row17503Orientation.signs box17503_15_gram647_run24 0 0 1 8 (189161105121101) true = box17503_15_gram647_right := by decide +kernel

private def box17503_15_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram647_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2859384918487a184a1a98197814381a0818031))).map Grid.toRows)
private def box17503_15_gram648_run0 : Option (Grid 11) := box17503_15_gram648_run0Rows.map Grid.ofRows
private theorem box17503_15_gram648_run0_eq : (box17503_15_gram647_left.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2859384918487a184a1a98197814381a0818031)) = box17503_15_gram648_run0 := by decide +kernel

private def box17503_15_gram648_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram648_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2859384))).map Grid.toRows)
private def box17503_15_gram648_run8 : Option (Grid 11) := box17503_15_gram648_run8Rows.map Grid.ofRows
private theorem box17503_15_gram648_run8_eq : (box17503_15_gram648_run0.bind (run row17503Orientation.signs 8 0x932121a0321021a9a0879276a2859384)) = box17503_15_gram648_run8 := by decide +kernel

private theorem box17503_15_gram648_run : box17503_15_gram647_left.bind (run row17503Orientation.signs 16 0x932121a0321021a9a0879276a2859384918487a184a1a98197814381a0818031) = box17503_15_gram648_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x932121a0321021a9a0879276a2859384918487a184a1a98197814381a0818031 box17503_15_gram648_run0_eq (box17503_15_gram648_run8_eq)

def box17503_15_gram648 : Tree 11 := .close 16 0x932121a0321021a9a0879276a2859384918487a184a1a98197814381a0818031
private theorem box17503_15_gram648_checked : box17503_15_gram648.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram647_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram648_run (by decide +kernel)

private def box17503_15_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram647_right.bind (run row17503Orientation.signs 8 0x9276728597a4976274a192a1a981a251a92182a021a09276a2859184918384a19781a0818031))).map Grid.toRows)
private def box17503_15_gram649_run0 : Option (Grid 11) := box17503_15_gram649_run0Rows.map Grid.ofRows
private theorem box17503_15_gram649_run0_eq : (box17503_15_gram647_right.bind (run row17503Orientation.signs 8 0x9276728597a4976274a192a1a981a251a92182a021a09276a2859184918384a19781a0818031)) = box17503_15_gram649_run0 := by decide +kernel

private def box17503_15_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram649_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976274a192a1a981a251a92182a021a0))).map Grid.toRows)
private def box17503_15_gram649_run8 : Option (Grid 11) := box17503_15_gram649_run8Rows.map Grid.ofRows
private theorem box17503_15_gram649_run8_eq : (box17503_15_gram649_run0.bind (run row17503Orientation.signs 8 0x9276728597a4976274a192a1a981a251a92182a021a0)) = box17503_15_gram649_run8 := by decide +kernel

private def box17503_15_gram649_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram649_run8.bind (run row17503Orientation.signs 3 0x9276728597a4))).map Grid.toRows)
private def box17503_15_gram649_run16 : Option (Grid 11) := box17503_15_gram649_run16Rows.map Grid.ofRows
private theorem box17503_15_gram649_run16_eq : (box17503_15_gram649_run8.bind (run row17503Orientation.signs 3 0x9276728597a4)) = box17503_15_gram649_run16 := by decide +kernel

private theorem box17503_15_gram649_run : box17503_15_gram647_right.bind (run row17503Orientation.signs 19 0x9276728597a4976274a192a1a981a251a92182a021a09276a2859184918384a19781a0818031) = box17503_15_gram649_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x9276728597a4976274a192a1a981a251a92182a021a09276a2859184918384a19781a0818031 box17503_15_gram649_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x9276728597a4976274a192a1a981a251a92182a021a0 box17503_15_gram649_run8_eq (box17503_15_gram649_run16_eq))

def box17503_15_gram649 : Tree 11 := .close 19 0x9276728597a4976274a192a1a981a251a92182a021a09276a2859184918384a19781a0818031
private theorem box17503_15_gram649_checked : box17503_15_gram649.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram647_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram649_run (by decide +kernel)

def box17503_15_gram647 : Tree 11 := .split 30 0x728582a0a28582a0a25121a0a25121a0a25121a091837451a25121a075a871a8a0879384708387a175a14381a25154a851a8918487a384a1a381a081 1 8 (189161105121101) box17503_15_gram648 box17503_15_gram649
private theorem box17503_15_gram647_checked : box17503_15_gram647.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram646_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram647_run box17503_15_gram647_left_eq box17503_15_gram647_right_eq box17503_15_gram648_checked box17503_15_gram649_checked

private def box17503_15_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram646_right.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081))).map Grid.toRows)
private def box17503_15_gram650_run0 : Option (Grid 11) := box17503_15_gram650_run0Rows.map Grid.ofRows
private theorem box17503_15_gram650_run0_eq : (box17503_15_gram646_right.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081)) = box17503_15_gram650_run0 := by decide +kernel

private def box17503_15_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run0.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8))).map Grid.toRows)
private def box17503_15_gram650_run8 : Option (Grid 11) := box17503_15_gram650_run8Rows.map Grid.ofRows
private theorem box17503_15_gram650_run8_eq : (box17503_15_gram650_run0.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8)) = box17503_15_gram650_run8 := by decide +kernel

private def box17503_15_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run8.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183))).map Grid.toRows)
private def box17503_15_gram650_run16 : Option (Grid 11) := box17503_15_gram650_run16Rows.map Grid.ofRows
private theorem box17503_15_gram650_run16_eq : (box17503_15_gram650_run8.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183)) = box17503_15_gram650_run16 := by decide +kernel

private def box17503_15_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run16.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a2517031))).map Grid.toRows)
private def box17503_15_gram650_run24 : Option (Grid 11) := box17503_15_gram650_run24Rows.map Grid.ofRows
private theorem box17503_15_gram650_run24_eq : (box17503_15_gram650_run16.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a2517031)) = box17503_15_gram650_run24 := by decide +kernel

private def box17503_15_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run24.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184))).map Grid.toRows)
private def box17503_15_gram650_run32 : Option (Grid 11) := box17503_15_gram650_run32Rows.map Grid.ofRows
private theorem box17503_15_gram650_run32_eq : (box17503_15_gram650_run24.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184)) = box17503_15_gram650_run32 := by decide +kernel

private def box17503_15_gram650_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run32.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a0))).map Grid.toRows)
private def box17503_15_gram650_run40 : Option (Grid 11) := box17503_15_gram650_run40Rows.map Grid.ofRows
private theorem box17503_15_gram650_run40_eq : (box17503_15_gram650_run32.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a0)) = box17503_15_gram650_run40 := by decide +kernel

private def box17503_15_gram650_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run40.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a9749762))).map Grid.toRows)
private def box17503_15_gram650_run48 : Option (Grid 11) := box17503_15_gram650_run48Rows.map Grid.ofRows
private theorem box17503_15_gram650_run48_eq : (box17503_15_gram650_run40.bind (run row17503Orientation.signs 8 0x752121a071205120721021a950a8927672859184a9749762)) = box17503_15_gram650_run48 := by decide +kernel

private def box17503_15_gram650_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram650_run48.bind (run row17503Orientation.signs 4 0x752121a071205120))).map Grid.toRows)
private def box17503_15_gram650_run56 : Option (Grid 11) := box17503_15_gram650_run56Rows.map Grid.ofRows
private theorem box17503_15_gram650_run56_eq : (box17503_15_gram650_run48.bind (run row17503Orientation.signs 4 0x752121a071205120)) = box17503_15_gram650_run56 := by decide +kernel

private theorem box17503_15_gram650_run : box17503_15_gram646_right.bind (run row17503Orientation.signs 60 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081) = box17503_15_gram650_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081 box17503_15_gram650_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a8 box17503_15_gram650_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183 box17503_15_gram650_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a2517031 box17503_15_gram650_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184 box17503_15_gram650_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a0 box17503_15_gram650_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x752121a071205120721021a950a8927672859184a9749762 box17503_15_gram650_run48_eq (box17503_15_gram650_run56_eq)))))))

def box17503_15_gram650 : Tree 11 := .close 60 0x752121a071205120721021a950a8927672859184a974976297a175a184a192a1a251725182a021a084a781a75187a0879276728591a49184a974a08375a174a19781a371a251703182a021a075a871a884a75187a0879183708387a175a174a17451a25175a854a871a851a89384918487a384a1a381a081
private theorem box17503_15_gram650_checked : box17503_15_gram650.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram646_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram650_run (by decide +kernel)

def box17503_15_gram646 : Tree 11 := .split 10 0x75a15183438175a853a851a887a384a1a381a371 8 10 (-66030530111298) box17503_15_gram647 box17503_15_gram650
private theorem box17503_15_gram646_checked : box17503_15_gram646.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram645_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram646_run box17503_15_gram646_left_eq box17503_15_gram646_right_eq box17503_15_gram647_checked box17503_15_gram650_checked

private theorem box17503_15_gram651_run : box17503_15_gram645_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram645_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram645_right

private def box17503_15_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram645_right 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram651_left : Option (Grid 11) := box17503_15_gram651_leftRows.map Grid.ofRows
private theorem box17503_15_gram651_left_eq : splitChild? row17503Orientation.signs box17503_15_gram645_right 0 0 8 10 (-66030530111298) false = box17503_15_gram651_left := by decide +kernel

private def box17503_15_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram645_right 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram651_right : Option (Grid 11) := box17503_15_gram651_rightRows.map Grid.ofRows
private theorem box17503_15_gram651_right_eq : splitChild? row17503Orientation.signs box17503_15_gram645_right 0 0 8 10 (-66030530111298) true = box17503_15_gram651_right := by decide +kernel

private def box17503_15_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram651_left.bind (run row17503Orientation.signs 8 0x75a887a187a575a151a893845183438153a884a1a381))).map Grid.toRows)
private def box17503_15_gram652_run0 : Option (Grid 11) := box17503_15_gram652_run0Rows.map Grid.ofRows
private theorem box17503_15_gram652_run0_eq : (box17503_15_gram651_left.bind (run row17503Orientation.signs 8 0x75a887a187a575a151a893845183438153a884a1a381)) = box17503_15_gram652_run0 := by decide +kernel

private def box17503_15_gram652_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram652_run0.bind (run row17503Orientation.signs 3 0x75a887a187a5))).map Grid.toRows)
private def box17503_15_gram652_run8 : Option (Grid 11) := box17503_15_gram652_run8Rows.map Grid.ofRows
private theorem box17503_15_gram652_run8_eq : (box17503_15_gram652_run0.bind (run row17503Orientation.signs 3 0x75a887a187a5)) = box17503_15_gram652_run8 := by decide +kernel

private theorem box17503_15_gram652_run : box17503_15_gram651_left.bind (run row17503Orientation.signs 11 0x75a887a187a575a151a893845183438153a884a1a381) = box17503_15_gram652_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x75a887a187a575a151a893845183438153a884a1a381 box17503_15_gram652_run0_eq (box17503_15_gram652_run8_eq)

private def box17503_15_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram652_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram652_left : Option (Grid 11) := box17503_15_gram652_leftRows.map Grid.ofRows
private theorem box17503_15_gram652_left_eq : splitChild? row17503Orientation.signs box17503_15_gram652_run8 0 0 1 8 (189161105121101) false = box17503_15_gram652_left := by decide +kernel

private def box17503_15_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram652_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram652_right : Option (Grid 11) := box17503_15_gram652_rightRows.map Grid.ofRows
private theorem box17503_15_gram652_right_eq : splitChild? row17503Orientation.signs box17503_15_gram652_run8 0 0 1 8 (189161105121101) true = box17503_15_gram652_right := by decide +kernel

private def box17503_15_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram652_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a087938491849183708387a184a1a3814381a0818031))).map Grid.toRows)
private def box17503_15_gram653_run0 : Option (Grid 11) := box17503_15_gram653_run0Rows.map Grid.ofRows
private theorem box17503_15_gram653_run0_eq : (box17503_15_gram652_left.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a087938491849183708387a184a1a3814381a0818031)) = box17503_15_gram653_run0 := by decide +kernel

private def box17503_15_gram653_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram653_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a08793849184))).map Grid.toRows)
private def box17503_15_gram653_run8 : Option (Grid 11) := box17503_15_gram653_run8Rows.map Grid.ofRows
private theorem box17503_15_gram653_run8_eq : (box17503_15_gram653_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a08793849184)) = box17503_15_gram653_run8 := by decide +kernel

private def box17503_15_gram653_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram653_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a8))).map Grid.toRows)
private def box17503_15_gram653_run16 : Option (Grid 11) := box17503_15_gram653_run16Rows.map Grid.ofRows
private theorem box17503_15_gram653_run16_eq : (box17503_15_gram653_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a8)) = box17503_15_gram653_run16 := by decide +kernel

private def box17503_15_gram653_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram653_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981))).map Grid.toRows)
private def box17503_15_gram653_run24 : Option (Grid 11) := box17503_15_gram653_run24Rows.map Grid.ofRows
private theorem box17503_15_gram653_run24_eq : (box17503_15_gram653_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981)) = box17503_15_gram653_run24 := by decide +kernel

private def box17503_15_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram653_run24.bind (run row17503Orientation.signs 7 0x905295a192a1a251a92121a021a9))).map Grid.toRows)
private def box17503_15_gram653_run32 : Option (Grid 11) := box17503_15_gram653_run32Rows.map Grid.ofRows
private theorem box17503_15_gram653_run32_eq : (box17503_15_gram653_run24.bind (run row17503Orientation.signs 7 0x905295a192a1a251a92121a021a9)) = box17503_15_gram653_run32 := by decide +kernel

private theorem box17503_15_gram653_run : box17503_15_gram652_left.bind (run row17503Orientation.signs 39 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a087938491849183708387a184a1a3814381a0818031) = box17503_15_gram653_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a087938491849183708387a184a1a3814381a0818031 box17503_15_gram653_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a08793849184 box17503_15_gram653_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a8 box17503_15_gram653_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981 box17503_15_gram653_run24_eq (box17503_15_gram653_run32_eq))))

def box17503_15_gram653 : Tree 11 := .close 39 0x905295a192a1a251a92121a021a9a087927690849183954397a154a1a981978143814081a25172519031215075a853a871a851a870a850a8a087938491849183708387a184a1a3814381a0818031
private theorem box17503_15_gram653_checked : box17503_15_gram653.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram652_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram653_run (by decide +kernel)

private def box17503_15_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram652_right.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381a251215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_15_gram654_run0 : Option (Grid 11) := box17503_15_gram654_run0Rows.map Grid.ofRows
private theorem box17503_15_gram654_run0_eq : (box17503_15_gram652_right.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381a251215051a850a8918484a1a0818031)) = box17503_15_gram654_run0 := by decide +kernel

private def box17503_15_gram654_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_run0.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381))).map Grid.toRows)
private def box17503_15_gram654_run8 : Option (Grid 11) := box17503_15_gram654_run8Rows.map Grid.ofRows
private theorem box17503_15_gram654_run8_eq : (box17503_15_gram654_run0.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381)) = box17503_15_gram654_run8 := by decide +kernel

private def box17503_15_gram654_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_run8.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781))).map Grid.toRows)
private def box17503_15_gram654_run16 : Option (Grid 11) := box17503_15_gram654_run16Rows.map Grid.ofRows
private theorem box17503_15_gram654_run16_eq : (box17503_15_gram654_run8.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781)) = box17503_15_gram654_run16 := by decide +kernel

private def box17503_15_gram654_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_run16.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a2854251))).map Grid.toRows)
private def box17503_15_gram654_run24 : Option (Grid 11) := box17503_15_gram654_run24Rows.map Grid.ofRows
private theorem box17503_15_gram654_run24_eq : (box17503_15_gram654_run16.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a2854251)) = box17503_15_gram654_run24 := by decide +kernel

private def box17503_15_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_run24.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0))).map Grid.toRows)
private def box17503_15_gram654_run32 : Option (Grid 11) := box17503_15_gram654_run32Rows.map Grid.ofRows
private theorem box17503_15_gram654_run32_eq : (box17503_15_gram654_run24.bind (run row17503Orientation.signs 8 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0)) = box17503_15_gram654_run32 := by decide +kernel

private def box17503_15_gram654_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_run32.bind (run row17503Orientation.signs 7 0x53a87296a285924342a1a32182a0))).map Grid.toRows)
private def box17503_15_gram654_run40 : Option (Grid 11) := box17503_15_gram654_run40Rows.map Grid.ofRows
private theorem box17503_15_gram654_run40_eq : (box17503_15_gram654_run32.bind (run row17503Orientation.signs 7 0x53a87296a285924342a1a32182a0)) = box17503_15_gram654_run40 := by decide +kernel

private theorem box17503_15_gram654_run : box17503_15_gram652_right.bind (run row17503Orientation.signs 47 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381a251215051a850a8918484a1a0818031) = box17503_15_gram654_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381a251215051a850a8918484a1a0818031 box17503_15_gram654_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381 box17503_15_gram654_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781 box17503_15_gram654_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a2854251 box17503_15_gram654_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0 box17503_15_gram654_run32_eq (box17503_15_gram654_run40_eq)))))

private def box17503_15_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram654_run40 0 0 1 10 (72169850332888) false).map Grid.toRows)
private def box17503_15_gram654_left : Option (Grid 11) := box17503_15_gram654_leftRows.map Grid.ofRows
private theorem box17503_15_gram654_left_eq : splitChild? row17503Orientation.signs box17503_15_gram654_run40 0 0 1 10 (72169850332888) false = box17503_15_gram654_left := by decide +kernel

private def box17503_15_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram654_run40 0 0 1 10 (72169850332888) true).map Grid.toRows)
private def box17503_15_gram654_right : Option (Grid 11) := box17503_15_gram654_rightRows.map Grid.ofRows
private theorem box17503_15_gram654_right_eq : splitChild? row17503Orientation.signs box17503_15_gram654_run40 0 0 1 10 (72169850332888) true = box17503_15_gram654_right := by decide +kernel

private def box17503_15_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_left.bind (run row17503Orientation.signs 8 0xa971a921972121a021a972969276978591849543976287a175a184a154a192a172a1a081a94121a0))).map Grid.toRows)
private def box17503_15_gram655_run0 : Option (Grid 11) := box17503_15_gram655_run0Rows.map Grid.ofRows
private theorem box17503_15_gram655_run0_eq : (box17503_15_gram654_left.bind (run row17503Orientation.signs 8 0xa971a921972121a021a972969276978591849543976287a175a184a154a192a172a1a081a94121a0)) = box17503_15_gram655_run0 := by decide +kernel

private def box17503_15_gram655_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram655_run0.bind (run row17503Orientation.signs 8 0xa971a921972121a021a972969276978591849543976287a1))).map Grid.toRows)
private def box17503_15_gram655_run8 : Option (Grid 11) := box17503_15_gram655_run8Rows.map Grid.ofRows
private theorem box17503_15_gram655_run8_eq : (box17503_15_gram655_run0.bind (run row17503Orientation.signs 8 0xa971a921972121a021a972969276978591849543976287a1)) = box17503_15_gram655_run8 := by decide +kernel

private def box17503_15_gram655_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram655_run8.bind (run row17503Orientation.signs 4 0xa971a921972121a0))).map Grid.toRows)
private def box17503_15_gram655_run16 : Option (Grid 11) := box17503_15_gram655_run16Rows.map Grid.ofRows
private theorem box17503_15_gram655_run16_eq : (box17503_15_gram655_run8.bind (run row17503Orientation.signs 4 0xa971a921972121a0)) = box17503_15_gram655_run16 := by decide +kernel

private theorem box17503_15_gram655_run : box17503_15_gram654_left.bind (run row17503Orientation.signs 20 0xa971a921972121a021a972969276978591849543976287a175a184a154a192a172a1a081a94121a0) = box17503_15_gram655_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa971a921972121a021a972969276978591849543976287a175a184a154a192a172a1a081a94121a0 box17503_15_gram655_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa971a921972121a021a972969276978591849543976287a1 box17503_15_gram655_run8_eq (box17503_15_gram655_run16_eq))

def box17503_15_gram655 : Tree 11 := .close 20 0xa971a921972121a021a972969276978591849543976287a175a184a154a192a172a1a081a94121a0
private theorem box17503_15_gram655_checked : box17503_15_gram655.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram654_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram655_run (by decide +kernel)

private def box17503_15_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram654_right.bind (run row17503Orientation.signs 6 0x927697a192a1a981918484a1))).map Grid.toRows)
private def box17503_15_gram656_run0 : Option (Grid 11) := box17503_15_gram656_run0Rows.map Grid.ofRows
private theorem box17503_15_gram656_run0_eq : (box17503_15_gram654_right.bind (run row17503Orientation.signs 6 0x927697a192a1a981918484a1)) = box17503_15_gram656_run0 := by decide +kernel

private theorem box17503_15_gram656_run : box17503_15_gram654_right.bind (run row17503Orientation.signs 6 0x927697a192a1a981918484a1) = box17503_15_gram656_run0 :=
  box17503_15_gram656_run0_eq

def box17503_15_gram656 : Tree 11 := .close 6 0x927697a192a1a981918484a1
private theorem box17503_15_gram656_checked : box17503_15_gram656.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram654_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram656_run (by decide +kernel)

def box17503_15_gram654 : Tree 11 := .split 47 0x53a87296a285924342a1a32182a021a0321042989276a285725182a021a0a28582a0a28592a182a021a0a285425182a0a28582a021a0a28582a0a2859781a94182a0a285918382a0938454a14381a251215051a850a8918484a1a0818031 1 10 (72169850332888) box17503_15_gram655 box17503_15_gram656
private theorem box17503_15_gram654_checked : box17503_15_gram654.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram652_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram654_run box17503_15_gram654_left_eq box17503_15_gram654_right_eq box17503_15_gram655_checked box17503_15_gram656_checked

def box17503_15_gram652 : Tree 11 := .split 11 0x75a887a187a575a151a893845183438153a884a1a381 1 8 (189161105121101) box17503_15_gram653 box17503_15_gram654
private theorem box17503_15_gram652_checked : box17503_15_gram652.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram651_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram652_run box17503_15_gram652_left_eq box17503_15_gram652_right_eq box17503_15_gram653_checked box17503_15_gram654_checked

private def box17503_15_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram651_right.bind (run row17503Orientation.signs 8 0x7481a0875183708387a153a887a384a1a381))).map Grid.toRows)
private def box17503_15_gram657_run0 : Option (Grid 11) := box17503_15_gram657_run0Rows.map Grid.ofRows
private theorem box17503_15_gram657_run0_eq : (box17503_15_gram651_right.bind (run row17503Orientation.signs 8 0x7481a0875183708387a153a887a384a1a381)) = box17503_15_gram657_run0 := by decide +kernel

private def box17503_15_gram657_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram657_run0.bind (run row17503Orientation.signs 1 0x7481))).map Grid.toRows)
private def box17503_15_gram657_run8 : Option (Grid 11) := box17503_15_gram657_run8Rows.map Grid.ofRows
private theorem box17503_15_gram657_run8_eq : (box17503_15_gram657_run0.bind (run row17503Orientation.signs 1 0x7481)) = box17503_15_gram657_run8 := by decide +kernel

private theorem box17503_15_gram657_run : box17503_15_gram651_right.bind (run row17503Orientation.signs 9 0x7481a0875183708387a153a887a384a1a381) = box17503_15_gram657_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x7481a0875183708387a153a887a384a1a381 box17503_15_gram657_run0_eq (box17503_15_gram657_run8_eq)

private def box17503_15_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram657_run8 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram657_left : Option (Grid 11) := box17503_15_gram657_leftRows.map Grid.ofRows
private theorem box17503_15_gram657_left_eq : splitChild? row17503Orientation.signs box17503_15_gram657_run8 0 0 1 8 (189161105121101) false = box17503_15_gram657_left := by decide +kernel

private def box17503_15_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram657_run8 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram657_right : Option (Grid 11) := box17503_15_gram657_rightRows.map Grid.ofRows
private theorem box17503_15_gram657_right_eq : splitChild? row17503Orientation.signs box17503_15_gram657_run8 0 0 1 8 (189161105121101) true = box17503_15_gram657_right := by decide +kernel

private def box17503_15_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram657_left.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031))).map Grid.toRows)
private def box17503_15_gram658_run0 : Option (Grid 11) := box17503_15_gram658_run0Rows.map Grid.ofRows
private theorem box17503_15_gram658_run0_eq : (box17503_15_gram657_left.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031)) = box17503_15_gram658_run0 := by decide +kernel

private def box17503_15_gram658_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram658_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8))).map Grid.toRows)
private def box17503_15_gram658_run8 : Option (Grid 11) := box17503_15_gram658_run8Rows.map Grid.ofRows
private theorem box17503_15_gram658_run8_eq : (box17503_15_gram658_run0.bind (run row17503Orientation.signs 8 0x512021a99276a97474a19781a2517251215075a871a851a850a8)) = box17503_15_gram658_run8 := by decide +kernel

private def box17503_15_gram658_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram658_run8.bind (run row17503Orientation.signs 5 0x512021a99276a97474a1))).map Grid.toRows)
private def box17503_15_gram658_run16 : Option (Grid 11) := box17503_15_gram658_run16Rows.map Grid.ofRows
private theorem box17503_15_gram658_run16_eq : (box17503_15_gram658_run8.bind (run row17503Orientation.signs 5 0x512021a99276a97474a1)) = box17503_15_gram658_run16 := by decide +kernel

private theorem box17503_15_gram658_run : box17503_15_gram657_left.bind (run row17503Orientation.signs 21 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031) = box17503_15_gram658_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031 box17503_15_gram658_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a99276a97474a19781a2517251215075a871a851a850a8 box17503_15_gram658_run8_eq (box17503_15_gram658_run16_eq))

def box17503_15_gram658 : Tree 11 := .close 21 0x512021a99276a97474a19781a2517251215075a871a851a850a8a0879184918387a184a19381a0818031
private theorem box17503_15_gram658_checked : box17503_15_gram658.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram657_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram658_run (by decide +kernel)

private def box17503_15_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram657_right.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a251215051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_15_gram659_run0 : Option (Grid 11) := box17503_15_gram659_run0Rows.map Grid.ofRows
private theorem box17503_15_gram659_run0_eq : (box17503_15_gram657_right.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a251215051a850a89384918484a14381a0818031)) = box17503_15_gram659_run0 := by decide +kernel

private def box17503_15_gram659_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram659_run0.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a2512150))).map Grid.toRows)
private def box17503_15_gram659_run8 : Option (Grid 11) := box17503_15_gram659_run8Rows.map Grid.ofRows
private theorem box17503_15_gram659_run8_eq : (box17503_15_gram659_run0.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a2512150)) = box17503_15_gram659_run8 := by decide +kernel

private def box17503_15_gram659_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram659_run8.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a19781))).map Grid.toRows)
private def box17503_15_gram659_run16 : Option (Grid 11) := box17503_15_gram659_run16Rows.map Grid.ofRows
private theorem box17503_15_gram659_run16_eq : (box17503_15_gram659_run8.bind (run row17503Orientation.signs 8 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a19781)) = box17503_15_gram659_run16 := by decide +kernel

private def box17503_15_gram659_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram659_run16.bind (run row17503Orientation.signs 7 0x7296728597a492a1a251a941a921))).map Grid.toRows)
private def box17503_15_gram659_run24 : Option (Grid 11) := box17503_15_gram659_run24Rows.map Grid.ofRows
private theorem box17503_15_gram659_run24_eq : (box17503_15_gram659_run16.bind (run row17503Orientation.signs 7 0x7296728597a492a1a251a941a921)) = box17503_15_gram659_run24 := by decide +kernel

private theorem box17503_15_gram659_run : box17503_15_gram657_right.bind (run row17503Orientation.signs 31 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a251215051a850a89384918484a14381a0818031) = box17503_15_gram659_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a251215051a850a89384918484a14381a0818031 box17503_15_gram659_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a2512150 box17503_15_gram659_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a19781 box17503_15_gram659_run16_eq (box17503_15_gram659_run24_eq)))

def box17503_15_gram659 : Tree 11 := .close 31 0x7296728597a492a1a251a941a92182a021a09276a2857285918397a197819381a94182a0918375a174a1a251215051a850a89384918484a14381a0818031
private theorem box17503_15_gram659_checked : box17503_15_gram659.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram657_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram659_run (by decide +kernel)

def box17503_15_gram657 : Tree 11 := .split 9 0x7481a0875183708387a153a887a384a1a381 1 8 (189161105121101) box17503_15_gram658 box17503_15_gram659
private theorem box17503_15_gram657_checked : box17503_15_gram657.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram651_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram657_run box17503_15_gram657_left_eq box17503_15_gram657_right_eq box17503_15_gram658_checked box17503_15_gram659_checked

def box17503_15_gram651 : Tree 11 := .split 0 0x0 8 10 (-66030530111298) box17503_15_gram652 box17503_15_gram657
private theorem box17503_15_gram651_checked : box17503_15_gram651.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram645_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram651_run box17503_15_gram651_left_eq box17503_15_gram651_right_eq box17503_15_gram652_checked box17503_15_gram657_checked

def box17503_15_gram645 : Tree 11 := .split 4 0xa083a38184318031 1 10 (66030530111298) box17503_15_gram646 box17503_15_gram651
private theorem box17503_15_gram645_checked : box17503_15_gram645.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram643_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram645_run box17503_15_gram645_left_eq box17503_15_gram645_right_eq box17503_15_gram646_checked box17503_15_gram651_checked

def box17503_15_gram643 : Tree 11 := .split 0 0x0 1 8 (177226635255925) box17503_15_gram644 box17503_15_gram645
theorem box17503_15_gram643_checked : box17503_15_gram643.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram617_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram643_run box17503_15_gram643_left_eq box17503_15_gram643_right_eq box17503_15_gram644_checked box17503_15_gram645_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
