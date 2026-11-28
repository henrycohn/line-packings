module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram71_run : box17503_7_gram31_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram31_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram31_right

private def box17503_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram31_right 0 0 1 8 (148537777264360) false).map Grid.toRows)
private def box17503_7_gram71_left : Option (Grid 11) := box17503_7_gram71_leftRows.map Grid.ofRows
private theorem box17503_7_gram71_left_eq : splitChild? row17503Orientation.signs box17503_7_gram31_right 0 0 1 8 (148537777264360) false = box17503_7_gram71_left := by decide +kernel

private def box17503_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram31_right 0 0 1 8 (148537777264360) true).map Grid.toRows)
private def box17503_7_gram71_right : Option (Grid 11) := box17503_7_gram71_rightRows.map Grid.ofRows
private theorem box17503_7_gram71_right_eq : splitChild? row17503Orientation.signs box17503_7_gram31_right 0 0 1 8 (148537777264360) true = box17503_7_gram71_right := by decide +kernel

private theorem box17503_7_gram72_run : box17503_7_gram71_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram71_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram71_left

private def box17503_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram71_left 0 0 1 10 (20257553397646) false).map Grid.toRows)
private def box17503_7_gram72_left : Option (Grid 11) := box17503_7_gram72_leftRows.map Grid.ofRows
private theorem box17503_7_gram72_left_eq : splitChild? row17503Orientation.signs box17503_7_gram71_left 0 0 1 10 (20257553397646) false = box17503_7_gram72_left := by decide +kernel

private def box17503_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram71_left 0 0 1 10 (20257553397646) true).map Grid.toRows)
private def box17503_7_gram72_right : Option (Grid 11) := box17503_7_gram72_rightRows.map Grid.ofRows
private theorem box17503_7_gram72_right_eq : splitChild? row17503Orientation.signs box17503_7_gram71_left 0 0 1 10 (20257553397646) true = box17503_7_gram72_right := by decide +kernel

private def box17503_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram72_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371))).map Grid.toRows)
private def box17503_7_gram73_run0 : Option (Grid 11) := box17503_7_gram73_run0Rows.map Grid.ofRows
private theorem box17503_7_gram73_run0_eq : (box17503_7_gram72_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371)) = box17503_7_gram73_run0 := by decide +kernel

private theorem box17503_7_gram73_run : box17503_7_gram72_left.bind (run row17503Orientation.signs 5 0x817387a187a3a381a371) = box17503_7_gram73_run0 :=
  box17503_7_gram73_run0_eq

def box17503_7_gram73 : Tree 11 := .close 5 0x817387a187a3a381a371
private theorem box17503_7_gram73_checked : box17503_7_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram73_run (by decide +kernel)

private theorem box17503_7_gram74_run : box17503_7_gram72_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram72_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram72_right

private def box17503_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram72_right 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram74_left : Option (Grid 11) := box17503_7_gram74_leftRows.map Grid.ofRows
private theorem box17503_7_gram74_left_eq : splitChild? row17503Orientation.signs box17503_7_gram72_right 0 0 8 10 (-121628468289458) false = box17503_7_gram74_left := by decide +kernel

private def box17503_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram72_right 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram74_right : Option (Grid 11) := box17503_7_gram74_rightRows.map Grid.ofRows
private theorem box17503_7_gram74_right_eq : splitChild? row17503Orientation.signs box17503_7_gram72_right 0 0 8 10 (-121628468289458) true = box17503_7_gram74_right := by decide +kernel

private def box17503_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram74_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041a32121a8a28582a1408182a5a28584a1))).map Grid.toRows)
private def box17503_7_gram75_run0 : Option (Grid 11) := box17503_7_gram75_run0Rows.map Grid.ofRows
private theorem box17503_7_gram75_run0_eq : (box17503_7_gram74_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041a32121a8a28582a1408182a5a28584a1)) = box17503_7_gram75_run0 := by decide +kernel

private def box17503_7_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram75_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041))).map Grid.toRows)
private def box17503_7_gram75_run8 : Option (Grid 11) := box17503_7_gram75_run8Rows.map Grid.ofRows
private theorem box17503_7_gram75_run8_eq : (box17503_7_gram75_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041)) = box17503_7_gram75_run8 := by decide +kernel

private def box17503_7_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram75_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a1))).map Grid.toRows)
private def box17503_7_gram75_run16 : Option (Grid 11) := box17503_7_gram75_run16Rows.map Grid.ofRows
private theorem box17503_7_gram75_run16_eq : (box17503_7_gram75_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a1)) = box17503_7_gram75_run16 := by decide +kernel

private def box17503_7_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram75_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276))).map Grid.toRows)
private def box17503_7_gram75_run24 : Option (Grid 11) := box17503_7_gram75_run24Rows.map Grid.ofRows
private theorem box17503_7_gram75_run24_eq : (box17503_7_gram75_run16.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a980a0879276)) = box17503_7_gram75_run24 := by decide +kernel

private def box17503_7_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram75_run24.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_7_gram75_run32 : Option (Grid 11) := box17503_7_gram75_run32Rows.map Grid.ofRows
private theorem box17503_7_gram75_run32_eq : (box17503_7_gram75_run24.bind (run row17503Orientation.signs 1 0x9276)) = box17503_7_gram75_run32 := by decide +kernel

private theorem box17503_7_gram75_run : box17503_7_gram74_left.bind (run row17503Orientation.signs 33 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041a32121a8a28582a1408182a5a28584a1) = box17503_7_gram75_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041a32121a8a28582a1408182a5a28584a1 box17503_7_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041 box17503_7_gram75_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a1 box17503_7_gram75_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a1978121a0a980a0879276 box17503_7_gram75_run24_eq (box17503_7_gram75_run32_eq))))

def box17503_7_gram75 : Tree 11 := .close 33 0x9276976292a172a1978121a0a980a0879276a285918470838173a073703287a182a172a121303210a28587a382a1a3819041a32121a8a28582a1408182a5a28584a1
private theorem box17503_7_gram75_checked : box17503_7_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram75_run (by decide +kernel)

private def box17503_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram74_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381))).map Grid.toRows)
private def box17503_7_gram76_run0 : Option (Grid 11) := box17503_7_gram76_run0Rows.map Grid.ofRows
private theorem box17503_7_gram76_run0_eq : (box17503_7_gram74_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381)) = box17503_7_gram76_run0 := by decide +kernel

private theorem box17503_7_gram76_run : box17503_7_gram74_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381) = box17503_7_gram76_run0 :=
  box17503_7_gram76_run0_eq

def box17503_7_gram76 : Tree 11 := .close 6 0xa871873171a881a787a3a381
private theorem box17503_7_gram76_checked : box17503_7_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram76_run (by decide +kernel)

def box17503_7_gram74 : Tree 11 := .split 0 0x0 8 10 (-121628468289458) box17503_7_gram75 box17503_7_gram76
private theorem box17503_7_gram74_checked : box17503_7_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram74_run box17503_7_gram74_left_eq box17503_7_gram74_right_eq box17503_7_gram75_checked box17503_7_gram76_checked

def box17503_7_gram72 : Tree 11 := .split 0 0x0 1 10 (20257553397646) box17503_7_gram73 box17503_7_gram74
private theorem box17503_7_gram72_checked : box17503_7_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram71_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram72_run box17503_7_gram72_left_eq box17503_7_gram72_right_eq box17503_7_gram73_checked box17503_7_gram74_checked

private def box17503_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram71_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_7_gram77_run0 : Option (Grid 11) := box17503_7_gram77_run0Rows.map Grid.ofRows
private theorem box17503_7_gram77_run0_eq : (box17503_7_gram71_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_7_gram77_run0 := by decide +kernel

private theorem box17503_7_gram77_run : box17503_7_gram71_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_7_gram77_run0 :=
  box17503_7_gram77_run0_eq

private def box17503_7_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram77_run0 0 0 1 10 (20257553397646) false).map Grid.toRows)
private def box17503_7_gram77_left : Option (Grid 11) := box17503_7_gram77_leftRows.map Grid.ofRows
private theorem box17503_7_gram77_left_eq : splitChild? row17503Orientation.signs box17503_7_gram77_run0 0 0 1 10 (20257553397646) false = box17503_7_gram77_left := by decide +kernel

private def box17503_7_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram77_run0 0 0 1 10 (20257553397646) true).map Grid.toRows)
private def box17503_7_gram77_right : Option (Grid 11) := box17503_7_gram77_rightRows.map Grid.ofRows
private theorem box17503_7_gram77_right_eq : splitChild? row17503Orientation.signs box17503_7_gram77_run0 0 0 1 10 (20257553397646) true = box17503_7_gram77_right := by decide +kernel

private theorem box17503_7_gram78_run : box17503_7_gram77_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram77_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram77_left

private def box17503_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram77_left 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram78_left : Option (Grid 11) := box17503_7_gram78_leftRows.map Grid.ofRows
private theorem box17503_7_gram78_left_eq : splitChild? row17503Orientation.signs box17503_7_gram77_left 0 0 8 10 (-121628468289458) false = box17503_7_gram78_left := by decide +kernel

private def box17503_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram77_left 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram78_right : Option (Grid 11) := box17503_7_gram78_rightRows.map Grid.ofRows
private theorem box17503_7_gram78_right_eq : splitChild? row17503Orientation.signs box17503_7_gram77_left 0 0 8 10 (-121628468289458) true = box17503_7_gram78_right := by decide +kernel

private def box17503_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram78_left.bind (run row17503Orientation.signs 5 0xa0414031438153a884a1))).map Grid.toRows)
private def box17503_7_gram79_run0 : Option (Grid 11) := box17503_7_gram79_run0Rows.map Grid.ofRows
private theorem box17503_7_gram79_run0_eq : (box17503_7_gram78_left.bind (run row17503Orientation.signs 5 0xa0414031438153a884a1)) = box17503_7_gram79_run0 := by decide +kernel

private theorem box17503_7_gram79_run : box17503_7_gram78_left.bind (run row17503Orientation.signs 5 0xa0414031438153a884a1) = box17503_7_gram79_run0 :=
  box17503_7_gram79_run0_eq

private def box17503_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram79_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram79_left : Option (Grid 11) := box17503_7_gram79_leftRows.map Grid.ofRows
private theorem box17503_7_gram79_left_eq : splitChild? row17503Orientation.signs box17503_7_gram79_run0 0 0 1 8 (173097215861337) false = box17503_7_gram79_left := by decide +kernel

private def box17503_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram79_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram79_right : Option (Grid 11) := box17503_7_gram79_rightRows.map Grid.ofRows
private theorem box17503_7_gram79_right_eq : splitChild? row17503Orientation.signs box17503_7_gram79_run0 0 0 1 8 (173097215861337) true = box17503_7_gram79_right := by decide +kernel

private def box17503_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram79_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8a285918487a35183a3819381a0818031))).map Grid.toRows)
private def box17503_7_gram80_run0 : Option (Grid 11) := box17503_7_gram80_run0Rows.map Grid.ofRows
private theorem box17503_7_gram80_run0_eq : (box17503_7_gram79_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8a285918487a35183a3819381a0818031)) = box17503_7_gram80_run0 := by decide +kernel

private def box17503_7_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram80_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8))).map Grid.toRows)
private def box17503_7_gram80_run8 : Option (Grid 11) := box17503_7_gram80_run8Rows.map Grid.ofRows
private theorem box17503_7_gram80_run8_eq : (box17503_7_gram80_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8)) = box17503_7_gram80_run8 := by decide +kernel

private def box17503_7_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram80_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087))).map Grid.toRows)
private def box17503_7_gram80_run16 : Option (Grid 11) := box17503_7_gram80_run16Rows.map Grid.ofRows
private theorem box17503_7_gram80_run16_eq : (box17503_7_gram80_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a087)) = box17503_7_gram80_run16 := by decide +kernel

private def box17503_7_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram80_run16.bind (run row17503Orientation.signs 2 0x92769762))).map Grid.toRows)
private def box17503_7_gram80_run24 : Option (Grid 11) := box17503_7_gram80_run24Rows.map Grid.ofRows
private theorem box17503_7_gram80_run24_eq : (box17503_7_gram80_run16.bind (run row17503Orientation.signs 2 0x92769762)) = box17503_7_gram80_run24 := by decide +kernel

private theorem box17503_7_gram80_run : box17503_7_gram79_left.bind (run row17503Orientation.signs 26 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8a285918487a35183a3819381a0818031) = box17503_7_gram80_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8a285918487a35183a3819381a0818031 box17503_7_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8 box17503_7_gram80_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9276976292a172a19781a25121a0a9805187a087 box17503_7_gram80_run16_eq (box17503_7_gram80_run24_eq)))

def box17503_7_gram80 : Tree 11 := .close 26 0x9276976292a172a19781a25121a0a9805187a087a28571839083708387a175a182a151a8a285918487a35183a3819381a0818031
private theorem box17503_7_gram80_checked : box17503_7_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram80_run (by decide +kernel)

private def box17503_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram79_right.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984918487a384a1a3814381a08184318031))).map Grid.toRows)
private def box17503_7_gram81_run0 : Option (Grid 11) := box17503_7_gram81_run0Rows.map Grid.ofRows
private theorem box17503_7_gram81_run0_eq : (box17503_7_gram79_right.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984918487a384a1a3814381a08184318031)) = box17503_7_gram81_run0 := by decide +kernel

private def box17503_7_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram81_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984))).map Grid.toRows)
private def box17503_7_gram81_run8 : Option (Grid 11) := box17503_7_gram81_run8Rows.map Grid.ofRows
private theorem box17503_7_gram81_run8_eq : (box17503_7_gram81_run0.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984)) = box17503_7_gram81_run8 := by decide +kernel

private def box17503_7_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram81_run8.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187))).map Grid.toRows)
private def box17503_7_gram81_run16 : Option (Grid 11) := box17503_7_gram81_run16Rows.map Grid.ofRows
private theorem box17503_7_gram81_run16_eq : (box17503_7_gram81_run8.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187)) = box17503_7_gram81_run16 := by decide +kernel

private def box17503_7_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram81_run16.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a1))).map Grid.toRows)
private def box17503_7_gram81_run24 : Option (Grid 11) := box17503_7_gram81_run24Rows.map Grid.ofRows
private theorem box17503_7_gram81_run24_eq : (box17503_7_gram81_run16.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a1)) = box17503_7_gram81_run24 := by decide +kernel

private def box17503_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram81_run24.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a1))).map Grid.toRows)
private def box17503_7_gram81_run32 : Option (Grid 11) := box17503_7_gram81_run32Rows.map Grid.ofRows
private theorem box17503_7_gram81_run32_eq : (box17503_7_gram81_run24.bind (run row17503Orientation.signs 8 0x512021a951875087927650a2976275a1)) = box17503_7_gram81_run32 := by decide +kernel

private theorem box17503_7_gram81_run : box17503_7_gram79_right.bind (run row17503Orientation.signs 40 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984918487a384a1a3814381a08184318031) = box17503_7_gram81_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984918487a384a1a3814381a08184318031 box17503_7_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984 box17503_7_gram81_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187 box17503_7_gram81_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a1 box17503_7_gram81_run24_eq (box17503_7_gram81_run32_eq))))

def box17503_7_gram81 : Tree 11 := .close 40 0x512021a951875087927650a2976275a192a172a1a25121a051879276a07397a175a172a19781a251a041403151a85187708387a175a1512075a850a85187a984918487a384a1a3814381a08184318031
private theorem box17503_7_gram81_checked : box17503_7_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram81_run (by decide +kernel)

def box17503_7_gram79 : Tree 11 := .split 5 0xa0414031438153a884a1 1 8 (173097215861337) box17503_7_gram80 box17503_7_gram81
private theorem box17503_7_gram79_checked : box17503_7_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram79_run box17503_7_gram79_left_eq box17503_7_gram79_right_eq box17503_7_gram80_checked box17503_7_gram81_checked

private def box17503_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram78_right.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a08791847583708387a184a18431803153a881a787a3a381))).map Grid.toRows)
private def box17503_7_gram82_run0 : Option (Grid 11) := box17503_7_gram82_run0Rows.map Grid.ofRows
private theorem box17503_7_gram82_run0_eq : (box17503_7_gram78_right.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a08791847583708387a184a18431803153a881a787a3a381)) = box17503_7_gram82_run0 := by decide +kernel

private def box17503_7_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram82_run0.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a087918475837083))).map Grid.toRows)
private def box17503_7_gram82_run8 : Option (Grid 11) := box17503_7_gram82_run8Rows.map Grid.ofRows
private theorem box17503_7_gram82_run8_eq : (box17503_7_gram82_run0.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a087918475837083)) = box17503_7_gram82_run8 := by decide +kernel

private def box17503_7_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram82_run8.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a8))).map Grid.toRows)
private def box17503_7_gram82_run16 : Option (Grid 11) := box17503_7_gram82_run16Rows.map Grid.ofRows
private theorem box17503_7_gram82_run16_eq : (box17503_7_gram82_run8.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a8)) = box17503_7_gram82_run16 := by decide +kernel

private def box17503_7_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram82_run16.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a1))).map Grid.toRows)
private def box17503_7_gram82_run24 : Option (Grid 11) := box17503_7_gram82_run24Rows.map Grid.ofRows
private theorem box17503_7_gram82_run24_eq : (box17503_7_gram82_run16.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a1)) = box17503_7_gram82_run24 := by decide +kernel

private def box17503_7_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram82_run24.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0))).map Grid.toRows)
private def box17503_7_gram82_run32 : Option (Grid 11) := box17503_7_gram82_run32Rows.map Grid.ofRows
private theorem box17503_7_gram82_run32_eq : (box17503_7_gram82_run24.bind (run row17503Orientation.signs 8 0x809490729762905292a172a1a25190418431403121a0)) = box17503_7_gram82_run32 := by decide +kernel

private def box17503_7_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram82_run32.bind (run row17503Orientation.signs 3 0x809490729762))).map Grid.toRows)
private def box17503_7_gram82_run40 : Option (Grid 11) := box17503_7_gram82_run40Rows.map Grid.ofRows
private theorem box17503_7_gram82_run40_eq : (box17503_7_gram82_run32.bind (run row17503Orientation.signs 3 0x809490729762)) = box17503_7_gram82_run40 := by decide +kernel

private theorem box17503_7_gram82_run : box17503_7_gram78_right.bind (run row17503Orientation.signs 43 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a08791847583708387a184a18431803153a881a787a3a381) = box17503_7_gram82_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a08791847583708387a184a18431803153a881a787a3a381 box17503_7_gram82_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a087918475837083 box17503_7_gram82_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a8 box17503_7_gram82_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a1 box17503_7_gram82_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x809490729762905292a172a1a25190418431403121a0 box17503_7_gram82_run32_eq (box17503_7_gram82_run40_eq)))))

def box17503_7_gram82 : Tree 11 := .close 43 0x809490729762905292a172a1a25190418431403121a0a98081a7518750879276a073904375a172a140a197814381a871a371a25171a851a881a7a3875187a08791847583708387a184a18431803153a881a787a3a381
private theorem box17503_7_gram82_checked : box17503_7_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram82_run (by decide +kernel)

def box17503_7_gram78 : Tree 11 := .split 0 0x0 8 10 (-121628468289458) box17503_7_gram79 box17503_7_gram82
private theorem box17503_7_gram78_checked : box17503_7_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram77_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram78_run box17503_7_gram78_left_eq box17503_7_gram78_right_eq box17503_7_gram79_checked box17503_7_gram82_checked

private def box17503_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram77_right.bind (run row17503Orientation.signs 1 0x84a1))).map Grid.toRows)
private def box17503_7_gram83_run0 : Option (Grid 11) := box17503_7_gram83_run0Rows.map Grid.ofRows
private theorem box17503_7_gram83_run0_eq : (box17503_7_gram77_right.bind (run row17503Orientation.signs 1 0x84a1)) = box17503_7_gram83_run0 := by decide +kernel

private theorem box17503_7_gram83_run : box17503_7_gram77_right.bind (run row17503Orientation.signs 1 0x84a1) = box17503_7_gram83_run0 :=
  box17503_7_gram83_run0_eq

private def box17503_7_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram83_run0 0 0 8 10 (-121628468289458) false).map Grid.toRows)
private def box17503_7_gram83_left : Option (Grid 11) := box17503_7_gram83_leftRows.map Grid.ofRows
private theorem box17503_7_gram83_left_eq : splitChild? row17503Orientation.signs box17503_7_gram83_run0 0 0 8 10 (-121628468289458) false = box17503_7_gram83_left := by decide +kernel

private def box17503_7_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram83_run0 0 0 8 10 (-121628468289458) true).map Grid.toRows)
private def box17503_7_gram83_right : Option (Grid 11) := box17503_7_gram83_rightRows.map Grid.ofRows
private theorem box17503_7_gram83_right_eq : splitChild? row17503Orientation.signs box17503_7_gram83_run0 0 0 8 10 (-121628468289458) true = box17503_7_gram83_right := by decide +kernel

private def box17503_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram83_left.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_7_gram84_run0 : Option (Grid 11) := box17503_7_gram84_run0Rows.map Grid.ofRows
private theorem box17503_7_gram84_run0_eq : (box17503_7_gram83_left.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_7_gram84_run0 := by decide +kernel

private theorem box17503_7_gram84_run : box17503_7_gram83_left.bind (run row17503Orientation.signs 1 0x53a8) = box17503_7_gram84_run0 :=
  box17503_7_gram84_run0_eq

private def box17503_7_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram84_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram84_left : Option (Grid 11) := box17503_7_gram84_leftRows.map Grid.ofRows
private theorem box17503_7_gram84_left_eq : splitChild? row17503Orientation.signs box17503_7_gram84_run0 0 0 1 8 (173097215861337) false = box17503_7_gram84_left := by decide +kernel

private def box17503_7_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram84_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram84_right : Option (Grid 11) := box17503_7_gram84_rightRows.map Grid.ofRows
private theorem box17503_7_gram84_right_eq : splitChild? row17503Orientation.signs box17503_7_gram84_run0 0 0 1 8 (173097215861337) true = box17503_7_gram84_right := by decide +kernel

private def box17503_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram84_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031))).map Grid.toRows)
private def box17503_7_gram85_run0 : Option (Grid 11) := box17503_7_gram85_run0Rows.map Grid.ofRows
private theorem box17503_7_gram85_run0_eq : (box17503_7_gram84_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031)) = box17503_7_gram85_run0 := by decide +kernel

private def box17503_7_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram85_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a04190414031))).map Grid.toRows)
private def box17503_7_gram85_run8 : Option (Grid 11) := box17503_7_gram85_run8Rows.map Grid.ofRows
private theorem box17503_7_gram85_run8_eq : (box17503_7_gram85_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a04190414031)) = box17503_7_gram85_run8 := by decide +kernel

private def box17503_7_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram85_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187))).map Grid.toRows)
private def box17503_7_gram85_run16 : Option (Grid 11) := box17503_7_gram85_run16Rows.map Grid.ofRows
private theorem box17503_7_gram85_run16_eq : (box17503_7_gram85_run8.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187)) = box17503_7_gram85_run16 := by decide +kernel

private def box17503_7_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram85_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a980))).map Grid.toRows)
private def box17503_7_gram85_run24 : Option (Grid 11) := box17503_7_gram85_run24Rows.map Grid.ofRows
private theorem box17503_7_gram85_run24_eq : (box17503_7_gram85_run16.bind (run row17503Orientation.signs 8 0xa291a251a94121a09276a28591a272a1a25182a021a0a980)) = box17503_7_gram85_run24 := by decide +kernel

private def box17503_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram85_run24.bind (run row17503Orientation.signs 4 0xa291a251a94121a0))).map Grid.toRows)
private def box17503_7_gram85_run32 : Option (Grid 11) := box17503_7_gram85_run32Rows.map Grid.ofRows
private theorem box17503_7_gram85_run32_eq : (box17503_7_gram85_run24.bind (run row17503Orientation.signs 4 0xa291a251a94121a0)) = box17503_7_gram85_run32 := by decide +kernel

private theorem box17503_7_gram85_run : box17503_7_gram84_left.bind (run row17503Orientation.signs 36 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031) = box17503_7_gram85_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031 box17503_7_gram85_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a04190414031 box17503_7_gram85_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187 box17503_7_gram85_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a251a94121a09276a28591a272a1a25182a021a0a980 box17503_7_gram85_run24_eq (box17503_7_gram85_run32_eq))))

def box17503_7_gram85 : Tree 11 := .close 36 0xa291a251a94121a09276a28591a272a1a25182a021a0a9805187927675a172a19781a25151a85187a087708387a175a1a081a0419041403175a8918487a3518384a1a38143818031
private theorem box17503_7_gram85_checked : box17503_7_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram84_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram85_run (by decide +kernel)

private def box17503_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram84_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_7_gram86_run0 : Option (Grid 11) := box17503_7_gram86_run0Rows.map Grid.ofRows
private theorem box17503_7_gram86_run0_eq : (box17503_7_gram84_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_7_gram86_run0 := by decide +kernel

private theorem box17503_7_gram86_run : box17503_7_gram84_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_7_gram86_run0 :=
  box17503_7_gram86_run0_eq

private def box17503_7_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram86_run0 0 0 1 10 (32928917759122) false).map Grid.toRows)
private def box17503_7_gram86_left : Option (Grid 11) := box17503_7_gram86_leftRows.map Grid.ofRows
private theorem box17503_7_gram86_left_eq : splitChild? row17503Orientation.signs box17503_7_gram86_run0 0 0 1 10 (32928917759122) false = box17503_7_gram86_left := by decide +kernel

private def box17503_7_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram86_run0 0 0 1 10 (32928917759122) true).map Grid.toRows)
private def box17503_7_gram86_right : Option (Grid 11) := box17503_7_gram86_rightRows.map Grid.ofRows
private theorem box17503_7_gram86_right_eq : splitChild? row17503Orientation.signs box17503_7_gram86_run0 0 0 1 10 (32928917759122) true = box17503_7_gram86_right := by decide +kernel

private def box17503_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram86_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a887a3a381))).map Grid.toRows)
private def box17503_7_gram87_run0 : Option (Grid 11) := box17503_7_gram87_run0Rows.map Grid.ofRows
private theorem box17503_7_gram87_run0_eq : (box17503_7_gram86_left.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a887a3a381)) = box17503_7_gram87_run0 := by decide +kernel

private def box17503_7_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram87_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_7_gram87_run8 : Option (Grid 11) := box17503_7_gram87_run8Rows.map Grid.ofRows
private theorem box17503_7_gram87_run8_eq : (box17503_7_gram87_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_7_gram87_run8 := by decide +kernel

private theorem box17503_7_gram87_run : box17503_7_gram86_left.bind (run row17503Orientation.signs 9 0x75a1512050a8a0414031438151a887a3a381) = box17503_7_gram87_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1512050a8a0414031438151a887a3a381 box17503_7_gram87_run0_eq (box17503_7_gram87_run8_eq)

private def box17503_7_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram87_run8 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram87_left : Option (Grid 11) := box17503_7_gram87_leftRows.map Grid.ofRows
private theorem box17503_7_gram87_left_eq : splitChild? row17503Orientation.signs box17503_7_gram87_run8 0 0 8 10 (-134299832650934) false = box17503_7_gram87_left := by decide +kernel

private def box17503_7_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram87_run8 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram87_right : Option (Grid 11) := box17503_7_gram87_rightRows.map Grid.ofRows
private theorem box17503_7_gram87_right_eq : splitChild? row17503Orientation.signs box17503_7_gram87_run8 0 0 8 10 (-134299832650934) true = box17503_7_gram87_right := by decide +kernel

private def box17503_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram87_left.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a193814381512050a882a5a984918484a1))).map Grid.toRows)
private def box17503_7_gram88_run0 : Option (Grid 11) := box17503_7_gram88_run0Rows.map Grid.ofRows
private theorem box17503_7_gram88_run0_eq : (box17503_7_gram87_left.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a193814381512050a882a5a984918484a1)) = box17503_7_gram88_run0 := by decide +kernel

private def box17503_7_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram88_run0.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a1))).map Grid.toRows)
private def box17503_7_gram88_run8 : Option (Grid 11) := box17503_7_gram88_run8Rows.map Grid.ofRows
private theorem box17503_7_gram88_run8_eq : (box17503_7_gram88_run0.bind (run row17503Orientation.signs 8 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a1)) = box17503_7_gram88_run8 := by decide +kernel

private def box17503_7_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram88_run8.bind (run row17503Orientation.signs 7 0x943242a1a2514251213051203210))).map Grid.toRows)
private def box17503_7_gram88_run16 : Option (Grid 11) := box17503_7_gram88_run16Rows.map Grid.ofRows
private theorem box17503_7_gram88_run16_eq : (box17503_7_gram88_run8.bind (run row17503Orientation.signs 7 0x943242a1a2514251213051203210)) = box17503_7_gram88_run16 := by decide +kernel

private theorem box17503_7_gram88_run : box17503_7_gram87_left.bind (run row17503Orientation.signs 23 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a193814381512050a882a5a984918484a1) = box17503_7_gram88_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a193814381512050a882a5a984918484a1 box17503_7_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a1 box17503_7_gram88_run8_eq (box17503_7_gram88_run16_eq))

def box17503_7_gram88 : Tree 11 := .close 23 0x943242a1a251425121305120321021a94298927654a172a1a25151a897a193814381512050a882a5a984918484a1
private theorem box17503_7_gram88_checked : box17503_7_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram87_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram88_run (by decide +kernel)

private def box17503_7_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram87_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0927697a172a19781a25151a85187a087a9849184708387a184a1))).map Grid.toRows)
private def box17503_7_gram89_run0 : Option (Grid 11) := box17503_7_gram89_run0Rows.map Grid.ofRows
private theorem box17503_7_gram89_run0_eq : (box17503_7_gram87_right.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0927697a172a19781a25151a85187a087a9849184708387a184a1)) = box17503_7_gram89_run0 := by decide +kernel

private def box17503_7_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram89_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0927697a172a19781a251))).map Grid.toRows)
private def box17503_7_gram89_run8 : Option (Grid 11) := box17503_7_gram89_run8Rows.map Grid.ofRows
private theorem box17503_7_gram89_run8_eq : (box17503_7_gram89_run0.bind (run row17503Orientation.signs 8 0x976297a192a172a1a251a92121a0927697a172a19781a251)) = box17503_7_gram89_run8 := by decide +kernel

private def box17503_7_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram89_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1))).map Grid.toRows)
private def box17503_7_gram89_run16 : Option (Grid 11) := box17503_7_gram89_run16Rows.map Grid.ofRows
private theorem box17503_7_gram89_run16_eq : (box17503_7_gram89_run8.bind (run row17503Orientation.signs 4 0x976297a192a172a1)) = box17503_7_gram89_run16 := by decide +kernel

private theorem box17503_7_gram89_run : box17503_7_gram87_right.bind (run row17503Orientation.signs 20 0x976297a192a172a1a251a92121a0927697a172a19781a25151a85187a087a9849184708387a184a1) = box17503_7_gram89_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x976297a192a172a1a251a92121a0927697a172a19781a25151a85187a087a9849184708387a184a1 box17503_7_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x976297a192a172a1a251a92121a0927697a172a19781a251 box17503_7_gram89_run8_eq (box17503_7_gram89_run16_eq))

def box17503_7_gram89 : Tree 11 := .close 20 0x976297a192a172a1a251a92121a0927697a172a19781a25151a85187a087a9849184708387a184a1
private theorem box17503_7_gram89_checked : box17503_7_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram87_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram89_run (by decide +kernel)

def box17503_7_gram87 : Tree 11 := .split 9 0x75a1512050a8a0414031438151a887a3a381 8 10 (-134299832650934) box17503_7_gram88 box17503_7_gram89
private theorem box17503_7_gram87_checked : box17503_7_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram86_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram87_run box17503_7_gram87_left_eq box17503_7_gram87_right_eq box17503_7_gram88_checked box17503_7_gram89_checked

private def box17503_7_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram86_right.bind (run row17503Orientation.signs 4 0xa04140314381a081))).map Grid.toRows)
private def box17503_7_gram90_run0 : Option (Grid 11) := box17503_7_gram90_run0Rows.map Grid.ofRows
private theorem box17503_7_gram90_run0_eq : (box17503_7_gram86_right.bind (run row17503Orientation.signs 4 0xa04140314381a081)) = box17503_7_gram90_run0 := by decide +kernel

private theorem box17503_7_gram90_run : box17503_7_gram86_right.bind (run row17503Orientation.signs 4 0xa04140314381a081) = box17503_7_gram90_run0 :=
  box17503_7_gram90_run0_eq

private def box17503_7_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram90_run0 0 0 8 10 (-134299832650934) false).map Grid.toRows)
private def box17503_7_gram90_left : Option (Grid 11) := box17503_7_gram90_leftRows.map Grid.ofRows
private theorem box17503_7_gram90_left_eq : splitChild? row17503Orientation.signs box17503_7_gram90_run0 0 0 8 10 (-134299832650934) false = box17503_7_gram90_left := by decide +kernel

private def box17503_7_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram90_run0 0 0 8 10 (-134299832650934) true).map Grid.toRows)
private def box17503_7_gram90_right : Option (Grid 11) := box17503_7_gram90_rightRows.map Grid.ofRows
private theorem box17503_7_gram90_right_eq : splitChild? row17503Orientation.signs box17503_7_gram90_run0 0 0 8 10 (-134299832650934) true = box17503_7_gram90_right := by decide +kernel

private def box17503_7_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram90_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a843819041512050a8918484a140a1a081))).map Grid.toRows)
private def box17503_7_gram91_run0 : Option (Grid 11) := box17503_7_gram91_run0Rows.map Grid.ofRows
private theorem box17503_7_gram91_run0_eq : (box17503_7_gram90_left.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a843819041512050a8918484a140a1a081)) = box17503_7_gram91_run0 := by decide +kernel

private def box17503_7_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram91_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a8))).map Grid.toRows)
private def box17503_7_gram91_run8 : Option (Grid 11) := box17503_7_gram91_run8Rows.map Grid.ofRows
private theorem box17503_7_gram91_run8_eq : (box17503_7_gram91_run0.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a8)) = box17503_7_gram91_run8 := by decide +kernel

private def box17503_7_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram91_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980))).map Grid.toRows)
private def box17503_7_gram91_run16 : Option (Grid 11) := box17503_7_gram91_run16Rows.map Grid.ofRows
private theorem box17503_7_gram91_run16_eq : (box17503_7_gram91_run8.bind (run row17503Orientation.signs 8 0x512021a9927697a1a251725121a0a980)) = box17503_7_gram91_run16 := by decide +kernel

private theorem box17503_7_gram91_run : box17503_7_gram90_left.bind (run row17503Orientation.signs 24 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a843819041512050a8918484a140a1a081) = box17503_7_gram91_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a843819041512050a8918484a140a1a081 box17503_7_gram91_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a8 box17503_7_gram91_run8_eq (box17503_7_gram91_run16_eq))

def box17503_7_gram91 : Tree 11 := .close 24 0x512021a9927697a1a251725121a0a98050a875a190a1a251a0414031a98051a843819041512050a8918484a140a1a081
private theorem box17503_7_gram91_checked : box17503_7_gram91.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram90_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram91_run (by decide +kernel)

private def box17503_7_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram90_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041403151a85183438153a8a98484a1a381))).map Grid.toRows)
private def box17503_7_gram92_run0 : Option (Grid 11) := box17503_7_gram92_run0Rows.map Grid.ofRows
private theorem box17503_7_gram92_run0_eq : (box17503_7_gram90_right.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041403151a85183438153a8a98484a1a381)) = box17503_7_gram92_run0 := by decide +kernel

private def box17503_7_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram92_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041))).map Grid.toRows)
private def box17503_7_gram92_run8 : Option (Grid 11) := box17503_7_gram92_run8Rows.map Grid.ofRows
private theorem box17503_7_gram92_run8_eq : (box17503_7_gram92_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041)) = box17503_7_gram92_run8 := by decide +kernel

private def box17503_7_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram92_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451))).map Grid.toRows)
private def box17503_7_gram92_run16 : Option (Grid 11) := box17503_7_gram92_run16Rows.map Grid.ofRows
private theorem box17503_7_gram92_run16_eq : (box17503_7_gram92_run8.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451)) = box17503_7_gram92_run16 := by decide +kernel

private def box17503_7_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram92_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a2517251))).map Grid.toRows)
private def box17503_7_gram92_run24 : Option (Grid 11) := box17503_7_gram92_run24Rows.map Grid.ofRows
private theorem box17503_7_gram92_run24_eq : (box17503_7_gram92_run16.bind (run row17503Orientation.signs 8 0x976297a192a1a2517251a941a92121a09276a28591a2a2517251)) = box17503_7_gram92_run24 := by decide +kernel

private def box17503_7_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram92_run24.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251))).map Grid.toRows)
private def box17503_7_gram92_run32 : Option (Grid 11) := box17503_7_gram92_run32Rows.map Grid.ofRows
private theorem box17503_7_gram92_run32_eq : (box17503_7_gram92_run24.bind (run row17503Orientation.signs 5 0x976297a192a1a2517251)) = box17503_7_gram92_run32 := by decide +kernel

private theorem box17503_7_gram92_run : box17503_7_gram90_right.bind (run row17503Orientation.signs 37 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041403151a85183438153a8a98484a1a381) = box17503_7_gram92_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041403151a85183438153a8a98484a1a381 box17503_7_gram92_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041 box17503_7_gram92_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451 box17503_7_gram92_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x976297a192a1a2517251a941a92121a09276a28591a2a2517251 box17503_7_gram92_run24_eq (box17503_7_gram92_run32_eq))))

def box17503_7_gram92 : Tree 11 := .close 37 0x976297a192a1a2517251a941a92121a09276a28591a2a251725182a021a05187927697a487a174a17451a251725121a0875375a154a1a251a041403151a85183438153a8a98484a1a381
private theorem box17503_7_gram92_checked : box17503_7_gram92.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram90_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram92_run (by decide +kernel)

def box17503_7_gram90 : Tree 11 := .split 4 0xa04140314381a081 8 10 (-134299832650934) box17503_7_gram91 box17503_7_gram92
private theorem box17503_7_gram90_checked : box17503_7_gram90.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram86_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram90_run box17503_7_gram90_left_eq box17503_7_gram90_right_eq box17503_7_gram91_checked box17503_7_gram92_checked

def box17503_7_gram86 : Tree 11 := .split 3 0xa08184318031 1 10 (32928917759122) box17503_7_gram87 box17503_7_gram90
private theorem box17503_7_gram86_checked : box17503_7_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram84_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram86_run box17503_7_gram86_left_eq box17503_7_gram86_right_eq box17503_7_gram87_checked box17503_7_gram90_checked

def box17503_7_gram84 : Tree 11 := .split 1 0x53a8 1 8 (173097215861337) box17503_7_gram85 box17503_7_gram86
private theorem box17503_7_gram84_checked : box17503_7_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram83_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram84_run box17503_7_gram84_left_eq box17503_7_gram84_right_eq box17503_7_gram85_checked box17503_7_gram86_checked

private def box17503_7_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram83_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_7_gram93_run0 : Option (Grid 11) := box17503_7_gram93_run0Rows.map Grid.ofRows
private theorem box17503_7_gram93_run0_eq : (box17503_7_gram83_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_7_gram93_run0 := by decide +kernel

private theorem box17503_7_gram93_run : box17503_7_gram83_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_7_gram93_run0 :=
  box17503_7_gram93_run0_eq

private def box17503_7_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram93_run0 0 0 1 8 (173097215861337) false).map Grid.toRows)
private def box17503_7_gram93_left : Option (Grid 11) := box17503_7_gram93_leftRows.map Grid.ofRows
private theorem box17503_7_gram93_left_eq : splitChild? row17503Orientation.signs box17503_7_gram93_run0 0 0 1 8 (173097215861337) false = box17503_7_gram93_left := by decide +kernel

private def box17503_7_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram93_run0 0 0 1 8 (173097215861337) true).map Grid.toRows)
private def box17503_7_gram93_right : Option (Grid 11) := box17503_7_gram93_rightRows.map Grid.ofRows
private theorem box17503_7_gram93_right_eq : splitChild? row17503Orientation.signs box17503_7_gram93_run0 0 0 1 8 (173097215861337) true = box17503_7_gram93_right := by decide +kernel

private def box17503_7_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram93_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081a25171a851a887a35183a083a3818031))).map Grid.toRows)
private def box17503_7_gram94_run0 : Option (Grid 11) := box17503_7_gram94_run0Rows.map Grid.ofRows
private theorem box17503_7_gram94_run0_eq : (box17503_7_gram93_left.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081a25171a851a887a35183a083a3818031)) = box17503_7_gram94_run0 := by decide +kernel

private def box17503_7_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram94_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081))).map Grid.toRows)
private def box17503_7_gram94_run8 : Option (Grid 11) := box17503_7_gram94_run8Rows.map Grid.ofRows
private theorem box17503_7_gram94_run8_eq : (box17503_7_gram94_run0.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081)) = box17503_7_gram94_run8 := by decide +kernel

private def box17503_7_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram94_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187))).map Grid.toRows)
private def box17503_7_gram94_run16 : Option (Grid 11) := box17503_7_gram94_run16Rows.map Grid.ofRows
private theorem box17503_7_gram94_run16_eq : (box17503_7_gram94_run8.bind (run row17503Orientation.signs 8 0x729692a172a19781a25121a0a9805187)) = box17503_7_gram94_run16 := by decide +kernel

private theorem box17503_7_gram94_run : box17503_7_gram93_left.bind (run row17503Orientation.signs 24 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081a25171a851a887a35183a083a3818031) = box17503_7_gram94_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081a25171a851a887a35183a083a3818031 box17503_7_gram94_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081 box17503_7_gram94_run8_eq (box17503_7_gram94_run16_eq))

def box17503_7_gram94 : Tree 11 := .close 24 0x729692a172a19781a25121a0a9805187a087a285a07387a175a182a1a0817081a25171a851a887a35183a083a3818031
private theorem box17503_7_gram94_checked : box17503_7_gram94.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram93_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram94_run (by decide +kernel)

private def box17503_7_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram93_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081a041403175a887a3a381438184318031))).map Grid.toRows)
private def box17503_7_gram95_run0 : Option (Grid 11) := box17503_7_gram95_run0Rows.map Grid.ofRows
private theorem box17503_7_gram95_run0_eq : (box17503_7_gram93_right.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081a041403175a887a3a381438184318031)) = box17503_7_gram95_run0 := by decide +kernel

private def box17503_7_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram95_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081))).map Grid.toRows)
private def box17503_7_gram95_run8 : Option (Grid 11) := box17503_7_gram95_run8Rows.map Grid.ofRows
private theorem box17503_7_gram95_run8_eq : (box17503_7_gram95_run0.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081)) = box17503_7_gram95_run8 := by decide +kernel

private def box17503_7_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram95_run8.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1))).map Grid.toRows)
private def box17503_7_gram95_run16 : Option (Grid 11) := box17503_7_gram95_run16Rows.map Grid.ofRows
private theorem box17503_7_gram95_run16_eq : (box17503_7_gram95_run8.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1)) = box17503_7_gram95_run16 := by decide +kernel

private def box17503_7_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram95_run16.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a25172519041))).map Grid.toRows)
private def box17503_7_gram95_run24 : Option (Grid 11) := box17503_7_gram95_run24Rows.map Grid.ofRows
private theorem box17503_7_gram95_run24_eq : (box17503_7_gram95_run16.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a25172519041)) = box17503_7_gram95_run24 := by decide +kernel

private def box17503_7_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram95_run24.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a980))).map Grid.toRows)
private def box17503_7_gram95_run32 : Option (Grid 11) := box17503_7_gram95_run32Rows.map Grid.ofRows
private theorem box17503_7_gram95_run32_eq : (box17503_7_gram95_run24.bind (run row17503Orientation.signs 8 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a980)) = box17503_7_gram95_run32 := by decide +kernel

private def box17503_7_gram95_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram95_run32.bind (run row17503Orientation.signs 6 0x97a4976292a1a941a92121a0))).map Grid.toRows)
private def box17503_7_gram95_run40 : Option (Grid 11) := box17503_7_gram95_run40Rows.map Grid.ofRows
private theorem box17503_7_gram95_run40_eq : (box17503_7_gram95_run32.bind (run row17503Orientation.signs 6 0x97a4976292a1a941a92121a0)) = box17503_7_gram95_run40 := by decide +kernel

private theorem box17503_7_gram95_run : box17503_7_gram93_right.bind (run row17503Orientation.signs 46 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081a041403175a887a3a381438184318031) = box17503_7_gram95_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081a041403175a887a3a381438184318031 box17503_7_gram95_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081 box17503_7_gram95_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1 box17503_7_gram95_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a25172519041 box17503_7_gram95_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a980 box17503_7_gram95_run32_eq (box17503_7_gram95_run40_eq)))))

def box17503_7_gram95 : Tree 11 := .close 46 0x97a4976292a1a941a92121a0927691a2976292a1a251725121a0a9805187927675a174a17451a2517251904121a054a1a25121a05187918375a140a1a25151a85187a0875183708387a1a081a041403175a887a3a381438184318031
private theorem box17503_7_gram95_checked : box17503_7_gram95.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram93_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram95_run (by decide +kernel)

def box17503_7_gram93 : Tree 11 := .split 2 0x53a8a381 1 8 (173097215861337) box17503_7_gram94 box17503_7_gram95
private theorem box17503_7_gram93_checked : box17503_7_gram93.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram83_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram93_run box17503_7_gram93_left_eq box17503_7_gram93_right_eq box17503_7_gram94_checked box17503_7_gram95_checked

def box17503_7_gram83 : Tree 11 := .split 1 0x84a1 8 10 (-121628468289458) box17503_7_gram84 box17503_7_gram93
private theorem box17503_7_gram83_checked : box17503_7_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram77_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram83_run box17503_7_gram83_left_eq box17503_7_gram83_right_eq box17503_7_gram84_checked box17503_7_gram93_checked

def box17503_7_gram77 : Tree 11 := .split 1 0x8431 1 10 (20257553397646) box17503_7_gram78 box17503_7_gram83
private theorem box17503_7_gram77_checked : box17503_7_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram71_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram77_run box17503_7_gram77_left_eq box17503_7_gram77_right_eq box17503_7_gram78_checked box17503_7_gram83_checked

def box17503_7_gram71 : Tree 11 := .split 0 0x0 1 8 (148537777264360) box17503_7_gram72 box17503_7_gram77
theorem box17503_7_gram71_checked : box17503_7_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram71_run box17503_7_gram71_left_eq box17503_7_gram71_right_eq box17503_7_gram72_checked box17503_7_gram77_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
