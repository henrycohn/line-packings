module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram67_run : box17503_6_gram29_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram29_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram29_right

private def box17503_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram29_right 0 0 1 8 (147939440568982) false).map Grid.toRows)
private def box17503_6_gram67_left : Option (Grid 11) := box17503_6_gram67_leftRows.map Grid.ofRows
private theorem box17503_6_gram67_left_eq : splitChild? row17503Orientation.signs box17503_6_gram29_right 0 0 1 8 (147939440568982) false = box17503_6_gram67_left := by decide +kernel

private def box17503_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram29_right 0 0 1 8 (147939440568982) true).map Grid.toRows)
private def box17503_6_gram67_right : Option (Grid 11) := box17503_6_gram67_rightRows.map Grid.ofRows
private theorem box17503_6_gram67_right_eq : splitChild? row17503Orientation.signs box17503_6_gram29_right 0 0 1 8 (147939440568982) true = box17503_6_gram67_right := by decide +kernel

private theorem box17503_6_gram68_run : box17503_6_gram67_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram67_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram67_left

private def box17503_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram67_left 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram68_left : Option (Grid 11) := box17503_6_gram68_leftRows.map Grid.ofRows
private theorem box17503_6_gram68_left_eq : splitChild? row17503Orientation.signs box17503_6_gram67_left 0 0 8 10 (-120908491555489) false = box17503_6_gram68_left := by decide +kernel

private def box17503_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram67_left 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram68_right : Option (Grid 11) := box17503_6_gram68_rightRows.map Grid.ofRows
private theorem box17503_6_gram68_right_eq : splitChild? row17503Orientation.signs box17503_6_gram67_left 0 0 8 10 (-120908491555489) true = box17503_6_gram68_right := by decide +kernel

private def box17503_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram68_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130321021a8a28582a182a5a985a28584a1))).map Grid.toRows)
private def box17503_6_gram69_run0 : Option (Grid 11) := box17503_6_gram69_run0Rows.map Grid.ofRows
private theorem box17503_6_gram69_run0_eq : (box17503_6_gram68_left.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130321021a8a28582a182a5a985a28584a1)) = box17503_6_gram69_run0 := by decide +kernel

private def box17503_6_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram69_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130))).map Grid.toRows)
private def box17503_6_gram69_run8 : Option (Grid 11) := box17503_6_gram69_run8Rows.map Grid.ofRows
private theorem box17503_6_gram69_run8_eq : (box17503_6_gram69_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130)) = box17503_6_gram69_run8 := by decide +kernel

private def box17503_6_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram69_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173))).map Grid.toRows)
private def box17503_6_gram69_run16 : Option (Grid 11) := box17503_6_gram69_run16Rows.map Grid.ofRows
private theorem box17503_6_gram69_run16_eq : (box17503_6_gram69_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a1978121a0a187a0879276a2859184718370838173)) = box17503_6_gram69_run16 := by decide +kernel

private def box17503_6_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram69_run16.bind (run row17503Orientation.signs 6 0x9276976292a172a1978121a0))).map Grid.toRows)
private def box17503_6_gram69_run24 : Option (Grid 11) := box17503_6_gram69_run24Rows.map Grid.ofRows
private theorem box17503_6_gram69_run24_eq : (box17503_6_gram69_run16.bind (run row17503Orientation.signs 6 0x9276976292a172a1978121a0)) = box17503_6_gram69_run24 := by decide +kernel

private theorem box17503_6_gram69_run : box17503_6_gram68_left.bind (run row17503Orientation.signs 30 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130321021a8a28582a182a5a985a28584a1) = box17503_6_gram69_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130321021a8a28582a182a5a985a28584a1 box17503_6_gram69_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130 box17503_6_gram69_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9276976292a172a1978121a0a187a0879276a2859184718370838173 box17503_6_gram69_run16_eq (box17503_6_gram69_run24_eq)))

def box17503_6_gram69 : Tree 11 := .close 30 0x9276976292a172a1978121a0a187a0879276a2859184718370838173a07387a187a382a172a1a381a3212130321021a8a28582a182a5a985a28584a1
private theorem box17503_6_gram69_checked : box17503_6_gram69.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram69_run (by decide +kernel)

private def box17503_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram68_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381))).map Grid.toRows)
private def box17503_6_gram70_run0 : Option (Grid 11) := box17503_6_gram70_run0Rows.map Grid.ofRows
private theorem box17503_6_gram70_run0_eq : (box17503_6_gram68_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381)) = box17503_6_gram70_run0 := by decide +kernel

private theorem box17503_6_gram70_run : box17503_6_gram68_right.bind (run row17503Orientation.signs 6 0xa871873171a881a787a3a381) = box17503_6_gram70_run0 :=
  box17503_6_gram70_run0_eq

def box17503_6_gram70 : Tree 11 := .close 6 0xa871873171a881a787a3a381
private theorem box17503_6_gram70_checked : box17503_6_gram70.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram68_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram70_run (by decide +kernel)

def box17503_6_gram68 : Tree 11 := .split 0 0x0 8 10 (-120908491555489) box17503_6_gram69 box17503_6_gram70
private theorem box17503_6_gram68_checked : box17503_6_gram68.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram67_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram68_run box17503_6_gram68_left_eq box17503_6_gram68_right_eq box17503_6_gram69_checked box17503_6_gram70_checked

private def box17503_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram67_right.bind (run row17503Orientation.signs 1 0x8431))).map Grid.toRows)
private def box17503_6_gram71_run0 : Option (Grid 11) := box17503_6_gram71_run0Rows.map Grid.ofRows
private theorem box17503_6_gram71_run0_eq : (box17503_6_gram67_right.bind (run row17503Orientation.signs 1 0x8431)) = box17503_6_gram71_run0 := by decide +kernel

private theorem box17503_6_gram71_run : box17503_6_gram67_right.bind (run row17503Orientation.signs 1 0x8431) = box17503_6_gram71_run0 :=
  box17503_6_gram71_run0_eq

private def box17503_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram71_run0 0 0 8 10 (-120908491555489) false).map Grid.toRows)
private def box17503_6_gram71_left : Option (Grid 11) := box17503_6_gram71_leftRows.map Grid.ofRows
private theorem box17503_6_gram71_left_eq : splitChild? row17503Orientation.signs box17503_6_gram71_run0 0 0 8 10 (-120908491555489) false = box17503_6_gram71_left := by decide +kernel

private def box17503_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram71_run0 0 0 8 10 (-120908491555489) true).map Grid.toRows)
private def box17503_6_gram71_right : Option (Grid 11) := box17503_6_gram71_rightRows.map Grid.ofRows
private theorem box17503_6_gram71_right_eq : splitChild? row17503Orientation.signs box17503_6_gram71_run0 0 0 8 10 (-120908491555489) true = box17503_6_gram71_right := by decide +kernel

private def box17503_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram71_left.bind (run row17503Orientation.signs 3 0x53a882a5a285))).map Grid.toRows)
private def box17503_6_gram72_run0 : Option (Grid 11) := box17503_6_gram72_run0Rows.map Grid.ofRows
private theorem box17503_6_gram72_run0_eq : (box17503_6_gram71_left.bind (run row17503Orientation.signs 3 0x53a882a5a285)) = box17503_6_gram72_run0 := by decide +kernel

private theorem box17503_6_gram72_run : box17503_6_gram71_left.bind (run row17503Orientation.signs 3 0x53a882a5a285) = box17503_6_gram72_run0 :=
  box17503_6_gram72_run0_eq

private def box17503_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_run0 0 0 1 10 (19150761106380) false).map Grid.toRows)
private def box17503_6_gram72_left : Option (Grid 11) := box17503_6_gram72_leftRows.map Grid.ofRows
private theorem box17503_6_gram72_left_eq : splitChild? row17503Orientation.signs box17503_6_gram72_run0 0 0 1 10 (19150761106380) false = box17503_6_gram72_left := by decide +kernel

private def box17503_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_run0 0 0 1 10 (19150761106380) true).map Grid.toRows)
private def box17503_6_gram72_right : Option (Grid 11) := box17503_6_gram72_rightRows.map Grid.ofRows
private theorem box17503_6_gram72_right_eq : splitChild? row17503Orientation.signs box17503_6_gram72_run0 0 0 1 10 (19150761106380) true = box17503_6_gram72_right := by decide +kernel

private theorem box17503_6_gram73_run : box17503_6_gram72_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram72_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram72_left

private def box17503_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_left 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram73_left : Option (Grid 11) := box17503_6_gram73_leftRows.map Grid.ofRows
private theorem box17503_6_gram73_left_eq : splitChild? row17503Orientation.signs box17503_6_gram72_left 0 0 1 8 (172583114980650) false = box17503_6_gram73_left := by decide +kernel

private def box17503_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_left 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram73_right : Option (Grid 11) := box17503_6_gram73_rightRows.map Grid.ofRows
private theorem box17503_6_gram73_right_eq : splitChild? row17503Orientation.signs box17503_6_gram72_left 0 0 1 8 (172583114980650) true = box17503_6_gram73_right := by decide +kernel

private def box17503_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram73_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8a285918487a3518384a182a1a3818031))).map Grid.toRows)
private def box17503_6_gram74_run0 : Option (Grid 11) := box17503_6_gram74_run0Rows.map Grid.ofRows
private theorem box17503_6_gram74_run0_eq : (box17503_6_gram73_left.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8a285918487a3518384a182a1a3818031)) = box17503_6_gram74_run0 := by decide +kernel

private def box17503_6_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram74_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8))).map Grid.toRows)
private def box17503_6_gram74_run8 : Option (Grid 11) := box17503_6_gram74_run8Rows.map Grid.ofRows
private theorem box17503_6_gram74_run8_eq : (box17503_6_gram74_run0.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8)) = box17503_6_gram74_run8 := by decide +kernel

private def box17503_6_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram74_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083))).map Grid.toRows)
private def box17503_6_gram74_run16 : Option (Grid 11) := box17503_6_gram74_run16Rows.map Grid.ofRows
private theorem box17503_6_gram74_run16_eq : (box17503_6_gram74_run8.bind (run row17503Orientation.signs 8 0x976292a172a19781a25121a0a9805187a0879276a285728590837083)) = box17503_6_gram74_run16 := by decide +kernel

private def box17503_6_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram74_run16.bind (run row17503Orientation.signs 6 0x976292a172a19781a25121a0))).map Grid.toRows)
private def box17503_6_gram74_run24 : Option (Grid 11) := box17503_6_gram74_run24Rows.map Grid.ofRows
private theorem box17503_6_gram74_run24_eq : (box17503_6_gram74_run16.bind (run row17503Orientation.signs 6 0x976292a172a19781a25121a0)) = box17503_6_gram74_run24 := by decide +kernel

private theorem box17503_6_gram74_run : box17503_6_gram73_left.bind (run row17503Orientation.signs 30 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8a285918487a3518384a182a1a3818031) = box17503_6_gram74_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8a285918487a3518384a182a1a3818031 box17503_6_gram74_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8 box17503_6_gram74_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x976292a172a19781a25121a0a9805187a0879276a285728590837083 box17503_6_gram74_run16_eq (box17503_6_gram74_run24_eq)))

def box17503_6_gram74 : Tree 11 := .close 30 0x976292a172a19781a25121a0a9805187a0879276a285728590837083a07387a175a182a19781938171a851a8a285918487a3518384a182a1a3818031
private theorem box17503_6_gram74_checked : box17503_6_gram74.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram73_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram74_run (by decide +kernel)

private def box17503_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram73_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a1438175a8a984918487a384a1a381a0818431))).map Grid.toRows)
private def box17503_6_gram75_run0 : Option (Grid 11) := box17503_6_gram75_run0Rows.map Grid.ofRows
private theorem box17503_6_gram75_run0_eq : (box17503_6_gram73_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a1438175a8a984918487a384a1a381a0818431)) = box17503_6_gram75_run0 := by decide +kernel

private def box17503_6_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram75_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a14381))).map Grid.toRows)
private def box17503_6_gram75_run8 : Option (Grid 11) := box17503_6_gram75_run8Rows.map Grid.ofRows
private theorem box17503_6_gram75_run8_eq : (box17503_6_gram75_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a14381)) = box17503_6_gram75_run8 := by decide +kernel

private def box17503_6_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram75_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251))).map Grid.toRows)
private def box17503_6_gram75_run16 : Option (Grid 11) := box17503_6_gram75_run16Rows.map Grid.ofRows
private theorem box17503_6_gram75_run16_eq : (box17503_6_gram75_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251)) = box17503_6_gram75_run16 := by decide +kernel

private def box17503_6_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram75_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a051875087))).map Grid.toRows)
private def box17503_6_gram75_run24 : Option (Grid 11) := box17503_6_gram75_run24Rows.map Grid.ofRows
private theorem box17503_6_gram75_run24_eq : (box17503_6_gram75_run16.bind (run row17503Orientation.signs 8 0x809490a2905292a1a251904121a051875087)) = box17503_6_gram75_run24 := by decide +kernel

private def box17503_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram75_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_6_gram75_run32 : Option (Grid 11) := box17503_6_gram75_run32Rows.map Grid.ofRows
private theorem box17503_6_gram75_run32_eq : (box17503_6_gram75_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_6_gram75_run32 := by decide +kernel

private theorem box17503_6_gram75_run : box17503_6_gram73_right.bind (run row17503Orientation.signs 33 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a1438175a8a984918487a384a1a381a0818431) = box17503_6_gram75_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a1438175a8a984918487a384a1a381a0818431 box17503_6_gram75_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a14381 box17503_6_gram75_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251 box17503_6_gram75_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a2905292a1a251904121a051875087 box17503_6_gram75_run24_eq (box17503_6_gram75_run32_eq))))

def box17503_6_gram75 : Tree 11 := .close 33 0x809490a2905292a1a251904121a0518750879276a07397a175a172a140a19781a251a041403151a85187a087708387a1438175a8a984918487a384a1a381a0818431
private theorem box17503_6_gram75_checked : box17503_6_gram75.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram73_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram75_run (by decide +kernel)

def box17503_6_gram73 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram74 box17503_6_gram75
private theorem box17503_6_gram73_checked : box17503_6_gram73.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram73_run box17503_6_gram73_left_eq box17503_6_gram73_right_eq box17503_6_gram74_checked box17503_6_gram75_checked

private theorem box17503_6_gram76_run : box17503_6_gram72_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram72_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram72_right

private def box17503_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_right 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram76_left : Option (Grid 11) := box17503_6_gram76_leftRows.map Grid.ofRows
private theorem box17503_6_gram76_left_eq : splitChild? row17503Orientation.signs box17503_6_gram72_right 0 0 1 8 (172583114980650) false = box17503_6_gram76_left := by decide +kernel

private def box17503_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram72_right 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram76_right : Option (Grid 11) := box17503_6_gram76_rightRows.map Grid.ofRows
private theorem box17503_6_gram76_right_eq : splitChild? row17503Orientation.signs box17503_6_gram72_right 0 0 1 8 (172583114980650) true = box17503_6_gram76_right := by decide +kernel

private def box17503_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram76_left.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a08175a8918487a35183a08384a1a3818031))).map Grid.toRows)
private def box17503_6_gram77_run0 : Option (Grid 11) := box17503_6_gram77_run0Rows.map Grid.ofRows
private theorem box17503_6_gram77_run0_eq : (box17503_6_gram76_left.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a08175a8918487a35183a08384a1a3818031)) = box17503_6_gram77_run0 := by decide +kernel

private def box17503_6_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram77_run0.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a081))).map Grid.toRows)
private def box17503_6_gram77_run8 : Option (Grid 11) := box17503_6_gram77_run8Rows.map Grid.ofRows
private theorem box17503_6_gram77_run8_eq : (box17503_6_gram77_run0.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a081)) = box17503_6_gram77_run8 := by decide +kernel

private def box17503_6_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram77_run8.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a25190414031))).map Grid.toRows)
private def box17503_6_gram77_run16 : Option (Grid 11) := box17503_6_gram77_run16Rows.map Grid.ofRows
private theorem box17503_6_gram77_run16_eq : (box17503_6_gram77_run8.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a25190414031)) = box17503_6_gram77_run16 := by decide +kernel

private def box17503_6_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram77_run16.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a980))).map Grid.toRows)
private def box17503_6_gram77_run24 : Option (Grid 11) := box17503_6_gram77_run24Rows.map Grid.ofRows
private theorem box17503_6_gram77_run24_eq : (box17503_6_gram77_run16.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a980)) = box17503_6_gram77_run24 := by decide +kernel

private def box17503_6_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram77_run24.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a29762))).map Grid.toRows)
private def box17503_6_gram77_run32 : Option (Grid 11) := box17503_6_gram77_run32Rows.map Grid.ofRows
private theorem box17503_6_gram77_run32_eq : (box17503_6_gram77_run24.bind (run row17503Orientation.signs 8 0x542142a021a0512021a9429850879276a28550a29762)) = box17503_6_gram77_run32 := by decide +kernel

private def box17503_6_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram77_run32.bind (run row17503Orientation.signs 3 0x542142a021a0))).map Grid.toRows)
private def box17503_6_gram77_run40 : Option (Grid 11) := box17503_6_gram77_run40Rows.map Grid.ofRows
private theorem box17503_6_gram77_run40_eq : (box17503_6_gram77_run32.bind (run row17503Orientation.signs 3 0x542142a021a0)) = box17503_6_gram77_run40 := by decide +kernel

private theorem box17503_6_gram77_run : box17503_6_gram76_left.bind (run row17503Orientation.signs 43 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a08175a8918487a35183a08384a1a3818031) = box17503_6_gram77_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a08175a8918487a35183a08384a1a3818031 box17503_6_gram77_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a081 box17503_6_gram77_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a25190414031 box17503_6_gram77_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a980 box17503_6_gram77_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x542142a021a0512021a9429850879276a28550a29762 box17503_6_gram77_run32_eq (box17503_6_gram77_run40_eq)))))

def box17503_6_gram77 : Tree 11 := .close 43 0x542142a021a0512021a9429850879276a28550a2976275a154a192a172a1a25182a021a0a9805187927675a172a19781a2519041403151a85187a087708387a175a14381a08175a8918487a35183a08384a1a3818031
private theorem box17503_6_gram77_checked : box17503_6_gram77.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram76_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram77_run (by decide +kernel)

private def box17503_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram76_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_6_gram78_run0 : Option (Grid 11) := box17503_6_gram78_run0Rows.map Grid.ofRows
private theorem box17503_6_gram78_run0_eq : (box17503_6_gram76_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_6_gram78_run0 := by decide +kernel

private theorem box17503_6_gram78_run : box17503_6_gram76_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_6_gram78_run0 :=
  box17503_6_gram78_run0_eq

private def box17503_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram78_run0 0 0 1 10 (31870477412518) false).map Grid.toRows)
private def box17503_6_gram78_left : Option (Grid 11) := box17503_6_gram78_leftRows.map Grid.ofRows
private theorem box17503_6_gram78_left_eq : splitChild? row17503Orientation.signs box17503_6_gram78_run0 0 0 1 10 (31870477412518) false = box17503_6_gram78_left := by decide +kernel

private def box17503_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram78_run0 0 0 1 10 (31870477412518) true).map Grid.toRows)
private def box17503_6_gram78_right : Option (Grid 11) := box17503_6_gram78_rightRows.map Grid.ofRows
private theorem box17503_6_gram78_right_eq : splitChild? row17503Orientation.signs box17503_6_gram78_run0 0 0 1 10 (31870477412518) true = box17503_6_gram78_right := by decide +kernel

private def box17503_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram78_left.bind (run row17503Orientation.signs 8 0x50a8a0414031438151a887a384a1a381))).map Grid.toRows)
private def box17503_6_gram79_run0 : Option (Grid 11) := box17503_6_gram79_run0Rows.map Grid.ofRows
private theorem box17503_6_gram79_run0_eq : (box17503_6_gram78_left.bind (run row17503Orientation.signs 8 0x50a8a0414031438151a887a384a1a381)) = box17503_6_gram79_run0 := by decide +kernel

private theorem box17503_6_gram79_run : box17503_6_gram78_left.bind (run row17503Orientation.signs 8 0x50a8a0414031438151a887a384a1a381) = box17503_6_gram79_run0 :=
  box17503_6_gram79_run0_eq

private def box17503_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram79_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram79_left : Option (Grid 11) := box17503_6_gram79_leftRows.map Grid.ofRows
private theorem box17503_6_gram79_left_eq : splitChild? row17503Orientation.signs box17503_6_gram79_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram79_left := by decide +kernel

private def box17503_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram79_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram79_right : Option (Grid 11) := box17503_6_gram79_rightRows.map Grid.ofRows
private theorem box17503_6_gram79_right_eq : splitChild? row17503Orientation.signs box17503_6_gram79_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram79_right := by decide +kernel

private def box17503_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram79_left.bind (run row17503Orientation.signs 8 0x8051512021a95087927697a175a172a1a25151a85187a984918487a175a184a15120))).map Grid.toRows)
private def box17503_6_gram80_run0 : Option (Grid 11) := box17503_6_gram80_run0Rows.map Grid.ofRows
private theorem box17503_6_gram80_run0_eq : (box17503_6_gram79_left.bind (run row17503Orientation.signs 8 0x8051512021a95087927697a175a172a1a25151a85187a984918487a175a184a15120)) = box17503_6_gram80_run0 := by decide +kernel

private def box17503_6_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram80_run0.bind (run row17503Orientation.signs 8 0x8051512021a95087927697a175a172a1a251))).map Grid.toRows)
private def box17503_6_gram80_run8 : Option (Grid 11) := box17503_6_gram80_run8Rows.map Grid.ofRows
private theorem box17503_6_gram80_run8_eq : (box17503_6_gram80_run0.bind (run row17503Orientation.signs 8 0x8051512021a95087927697a175a172a1a251)) = box17503_6_gram80_run8 := by decide +kernel

private def box17503_6_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram80_run8.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_6_gram80_run16 : Option (Grid 11) := box17503_6_gram80_run16Rows.map Grid.ofRows
private theorem box17503_6_gram80_run16_eq : (box17503_6_gram80_run8.bind (run row17503Orientation.signs 1 0x8051)) = box17503_6_gram80_run16 := by decide +kernel

private theorem box17503_6_gram80_run : box17503_6_gram79_left.bind (run row17503Orientation.signs 17 0x8051512021a95087927697a175a172a1a25151a85187a984918487a175a184a15120) = box17503_6_gram80_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8051512021a95087927697a175a172a1a25151a85187a984918487a175a184a15120 box17503_6_gram80_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8051512021a95087927697a175a172a1a251 box17503_6_gram80_run8_eq (box17503_6_gram80_run16_eq))

def box17503_6_gram80 : Tree 11 := .close 17 0x8051512021a95087927697a175a172a1a25151a85187a984918487a175a184a15120
private theorem box17503_6_gram80_checked : box17503_6_gram80.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram80_run (by decide +kernel)

private def box17503_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram79_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187a087a984918487a175a184a170a15120))).map Grid.toRows)
private def box17503_6_gram81_run0 : Option (Grid 11) := box17503_6_gram81_run0Rows.map Grid.ofRows
private theorem box17503_6_gram81_run0_eq : (box17503_6_gram79_right.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187a087a984918487a175a184a170a15120)) = box17503_6_gram81_run0 := by decide +kernel

private def box17503_6_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram81_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187))).map Grid.toRows)
private def box17503_6_gram81_run8 : Option (Grid 11) := box17503_6_gram81_run8Rows.map Grid.ofRows
private theorem box17503_6_gram81_run8_eq : (box17503_6_gram81_run0.bind (run row17503Orientation.signs 8 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187)) = box17503_6_gram81_run8 := by decide +kernel

private def box17503_6_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram81_run8.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087))).map Grid.toRows)
private def box17503_6_gram81_run16 : Option (Grid 11) := box17503_6_gram81_run16Rows.map Grid.ofRows
private theorem box17503_6_gram81_run16_eq : (box17503_6_gram81_run8.bind (run row17503Orientation.signs 7 0x92a1a251a92121a0512021a95087)) = box17503_6_gram81_run16 := by decide +kernel

private theorem box17503_6_gram81_run : box17503_6_gram79_right.bind (run row17503Orientation.signs 23 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187a087a984918487a175a184a170a15120) = box17503_6_gram81_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187a087a984918487a175a184a170a15120 box17503_6_gram81_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187 box17503_6_gram81_run8_eq (box17503_6_gram81_run16_eq))

def box17503_6_gram81 : Tree 11 := .close 23 0x92a1a251a92121a0512021a95087927697a175a172a19781a25151a85187a087a984918487a175a184a170a15120
private theorem box17503_6_gram81_checked : box17503_6_gram81.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram79_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram81_run (by decide +kernel)

def box17503_6_gram79 : Tree 11 := .split 8 0x50a8a0414031438151a887a384a1a381 8 10 (-133628207861628) box17503_6_gram80 box17503_6_gram81
private theorem box17503_6_gram79_checked : box17503_6_gram79.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram79_run box17503_6_gram79_left_eq box17503_6_gram79_right_eq box17503_6_gram80_checked box17503_6_gram81_checked

private def box17503_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram78_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081))).map Grid.toRows)
private def box17503_6_gram82_run0 : Option (Grid 11) := box17503_6_gram82_run0Rows.map Grid.ofRows
private theorem box17503_6_gram82_run0_eq : (box17503_6_gram78_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081)) = box17503_6_gram82_run0 := by decide +kernel

private theorem box17503_6_gram82_run : box17503_6_gram78_right.bind (run row17503Orientation.signs 5 0xa0414031438184a1a081) = box17503_6_gram82_run0 :=
  box17503_6_gram82_run0_eq

private def box17503_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram82_run0 0 0 8 10 (-133628207861628) false).map Grid.toRows)
private def box17503_6_gram82_left : Option (Grid 11) := box17503_6_gram82_leftRows.map Grid.ofRows
private theorem box17503_6_gram82_left_eq : splitChild? row17503Orientation.signs box17503_6_gram82_run0 0 0 8 10 (-133628207861628) false = box17503_6_gram82_left := by decide +kernel

private def box17503_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram82_run0 0 0 8 10 (-133628207861628) true).map Grid.toRows)
private def box17503_6_gram82_right : Option (Grid 11) := box17503_6_gram82_rightRows.map Grid.ofRows
private theorem box17503_6_gram82_right_eq : splitChild? row17503Orientation.signs box17503_6_gram82_run0 0 0 8 10 (-133628207861628) true = box17503_6_gram82_right := by decide +kernel

private def box17503_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram82_left.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041512053a850a882a5918484a140a1a081))).map Grid.toRows)
private def box17503_6_gram83_run0 : Option (Grid 11) := box17503_6_gram83_run0Rows.map Grid.ofRows
private theorem box17503_6_gram83_run0_eq : (box17503_6_gram82_left.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041512053a850a882a5918484a140a1a081)) = box17503_6_gram83_run0 := by decide +kernel

private def box17503_6_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram83_run0.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041))).map Grid.toRows)
private def box17503_6_gram83_run8 : Option (Grid 11) := box17503_6_gram83_run8Rows.map Grid.ofRows
private theorem box17503_6_gram83_run8_eq : (box17503_6_gram83_run0.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041)) = box17503_6_gram83_run8 := by decide +kernel

private def box17503_6_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram83_run8.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a1))).map Grid.toRows)
private def box17503_6_gram83_run16 : Option (Grid 11) := box17503_6_gram83_run16Rows.map Grid.ofRows
private theorem box17503_6_gram83_run16_eq : (box17503_6_gram83_run8.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a1)) = box17503_6_gram83_run16 := by decide +kernel

private def box17503_6_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram83_run16.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a25172514251))).map Grid.toRows)
private def box17503_6_gram83_run24 : Option (Grid 11) := box17503_6_gram83_run24Rows.map Grid.ofRows
private theorem box17503_6_gram83_run24_eq : (box17503_6_gram83_run16.bind (run row17503Orientation.signs 8 0x321021a99276a97432544293976274a192a17451a25172514251)) = box17503_6_gram83_run24 := by decide +kernel

private def box17503_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram83_run24.bind (run row17503Orientation.signs 5 0x321021a99276a9743254))).map Grid.toRows)
private def box17503_6_gram83_run32 : Option (Grid 11) := box17503_6_gram83_run32Rows.map Grid.ofRows
private theorem box17503_6_gram83_run32_eq : (box17503_6_gram83_run24.bind (run row17503Orientation.signs 5 0x321021a99276a9743254)) = box17503_6_gram83_run32 := by decide +kernel

private theorem box17503_6_gram83_run : box17503_6_gram82_left.bind (run row17503Orientation.signs 37 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041512053a850a882a5918484a140a1a081) = box17503_6_gram83_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041512053a850a882a5918484a140a1a081 box17503_6_gram83_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041 box17503_6_gram83_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a1 box17503_6_gram83_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321021a99276a97432544293976274a192a17451a25172514251 box17503_6_gram83_run24_eq (box17503_6_gram83_run32_eq))))

def box17503_6_gram83 : Tree 11 := .close 37 0x321021a99276a97432544293976274a192a17451a2517251425121a0321021a94298927697a175a154a172a1a251a98051a89043938143819041512053a850a882a5918484a140a1a081
private theorem box17503_6_gram83_checked : box17503_6_gram83.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram82_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram83_run (by decide +kernel)

private def box17503_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram82_right.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381512051a850a8a984918487a384a1a381))).map Grid.toRows)
private def box17503_6_gram84_run0 : Option (Grid 11) := box17503_6_gram84_run0Rows.map Grid.ofRows
private theorem box17503_6_gram84_run0_eq : (box17503_6_gram82_right.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381512051a850a8a984918487a384a1a381)) = box17503_6_gram84_run0 := by decide +kernel

private def box17503_6_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram84_run0.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381))).map Grid.toRows)
private def box17503_6_gram84_run8 : Option (Grid 11) := box17503_6_gram84_run8Rows.map Grid.ofRows
private theorem box17503_6_gram84_run8_eq : (box17503_6_gram84_run0.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381)) = box17503_6_gram84_run8 := by decide +kernel

private def box17503_6_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram84_run8.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a0414031))).map Grid.toRows)
private def box17503_6_gram84_run16 : Option (Grid 11) := box17503_6_gram84_run16Rows.map Grid.ofRows
private theorem box17503_6_gram84_run16_eq : (box17503_6_gram84_run8.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a0414031)) = box17503_6_gram84_run16 := by decide +kernel

private def box17503_6_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram84_run16.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0))).map Grid.toRows)
private def box17503_6_gram84_run24 : Option (Grid 11) := box17503_6_gram84_run24Rows.map Grid.ofRows
private theorem box17503_6_gram84_run24_eq : (box17503_6_gram84_run16.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0)) = box17503_6_gram84_run24 := by decide +kernel

private def box17503_6_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram84_run24.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298))).map Grid.toRows)
private def box17503_6_gram84_run32 : Option (Grid 11) := box17503_6_gram84_run32Rows.map Grid.ofRows
private theorem box17503_6_gram84_run32_eq : (box17503_6_gram84_run24.bind (run row17503Orientation.signs 8 0x829492848493429392434392934242a1a251425182a021a032404298)) = box17503_6_gram84_run32 := by decide +kernel

private def box17503_6_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram84_run32.bind (run row17503Orientation.signs 6 0x829492848493429392434392))).map Grid.toRows)
private def box17503_6_gram84_run40 : Option (Grid 11) := box17503_6_gram84_run40Rows.map Grid.ofRows
private theorem box17503_6_gram84_run40_eq : (box17503_6_gram84_run32.bind (run row17503Orientation.signs 6 0x829492848493429392434392)) = box17503_6_gram84_run40 := by decide +kernel

private theorem box17503_6_gram84_run : box17503_6_gram82_right.bind (run row17503Orientation.signs 46 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381512051a850a8a984918487a384a1a381) = box17503_6_gram84_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381512051a850a8a984918487a384a1a381 box17503_6_gram84_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381 box17503_6_gram84_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a0414031 box17503_6_gram84_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0 box17503_6_gram84_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x829492848493429392434392934242a1a251425182a021a032404298 box17503_6_gram84_run32_eq (box17503_6_gram84_run40_eq)))))

def box17503_6_gram84 : Tree 11 := .close 46 0x829492848493429392434392934242a1a251425182a021a032404298927654a192a1a2517251425182a021a0518797a475a174a17481a251a041403151a85187a087938487a175a154a14381512051a850a8a984918487a384a1a381
private theorem box17503_6_gram84_checked : box17503_6_gram84.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram82_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram84_run (by decide +kernel)

def box17503_6_gram82 : Tree 11 := .split 5 0xa0414031438184a1a081 8 10 (-133628207861628) box17503_6_gram83 box17503_6_gram84
private theorem box17503_6_gram82_checked : box17503_6_gram82.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram78_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram82_run box17503_6_gram82_left_eq box17503_6_gram82_right_eq box17503_6_gram83_checked box17503_6_gram84_checked

def box17503_6_gram78 : Tree 11 := .split 3 0xa08184318031 1 10 (31870477412518) box17503_6_gram79 box17503_6_gram82
private theorem box17503_6_gram78_checked : box17503_6_gram78.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram76_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram78_run box17503_6_gram78_left_eq box17503_6_gram78_right_eq box17503_6_gram79_checked box17503_6_gram82_checked

def box17503_6_gram76 : Tree 11 := .split 0 0x0 1 8 (172583114980650) box17503_6_gram77 box17503_6_gram78
private theorem box17503_6_gram76_checked : box17503_6_gram76.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram72_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram76_run box17503_6_gram76_left_eq box17503_6_gram76_right_eq box17503_6_gram77_checked box17503_6_gram78_checked

def box17503_6_gram72 : Tree 11 := .split 3 0x53a882a5a285 1 10 (19150761106380) box17503_6_gram73 box17503_6_gram76
private theorem box17503_6_gram72_checked : box17503_6_gram72.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram72_run box17503_6_gram72_left_eq box17503_6_gram72_right_eq box17503_6_gram73_checked box17503_6_gram76_checked

private theorem box17503_6_gram85_run : box17503_6_gram71_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram71_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram71_right

private def box17503_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram71_right 0 0 1 10 (19150761106380) false).map Grid.toRows)
private def box17503_6_gram85_left : Option (Grid 11) := box17503_6_gram85_leftRows.map Grid.ofRows
private theorem box17503_6_gram85_left_eq : splitChild? row17503Orientation.signs box17503_6_gram71_right 0 0 1 10 (19150761106380) false = box17503_6_gram85_left := by decide +kernel

private def box17503_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram71_right 0 0 1 10 (19150761106380) true).map Grid.toRows)
private def box17503_6_gram85_right : Option (Grid 11) := box17503_6_gram85_rightRows.map Grid.ofRows
private theorem box17503_6_gram85_right_eq : splitChild? row17503Orientation.signs box17503_6_gram71_right 0 0 1 10 (19150761106380) true = box17503_6_gram85_right := by decide +kernel

private def box17503_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram85_left.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a38190418431803153a871a881a787a3a381))).map Grid.toRows)
private def box17503_6_gram86_run0 : Option (Grid 11) := box17503_6_gram86_run0Rows.map Grid.ofRows
private theorem box17503_6_gram86_run0_eq : (box17503_6_gram85_left.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a38190418431803153a871a881a787a3a381)) = box17503_6_gram86_run0 := by decide +kernel

private def box17503_6_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram86_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a381))).map Grid.toRows)
private def box17503_6_gram86_run8 : Option (Grid 11) := box17503_6_gram86_run8Rows.map Grid.ofRows
private theorem box17503_6_gram86_run8_eq : (box17503_6_gram86_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a381)) = box17503_6_gram86_run8 := by decide +kernel

private def box17503_6_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram86_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a251))).map Grid.toRows)
private def box17503_6_gram86_run16 : Option (Grid 11) := box17503_6_gram86_run16Rows.map Grid.ofRows
private theorem box17503_6_gram86_run16_eq : (box17503_6_gram86_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a251)) = box17503_6_gram86_run16 := by decide +kernel

private def box17503_6_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram86_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a1))).map Grid.toRows)
private def box17503_6_gram86_run24 : Option (Grid 11) := box17503_6_gram86_run24Rows.map Grid.ofRows
private theorem box17503_6_gram86_run24_eq : (box17503_6_gram86_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a1)) = box17503_6_gram86_run24 := by decide +kernel

private def box17503_6_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram86_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980))).map Grid.toRows)
private def box17503_6_gram86_run32 : Option (Grid 11) := box17503_6_gram86_run32Rows.map Grid.ofRows
private theorem box17503_6_gram86_run32_eq : (box17503_6_gram86_run24.bind (run row17503Orientation.signs 8 0x905295a192a1a25190414031a921952121a0a980)) = box17503_6_gram86_run32 := by decide +kernel

private def box17503_6_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram86_run32.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_6_gram86_run40 : Option (Grid 11) := box17503_6_gram86_run40Rows.map Grid.ofRows
private theorem box17503_6_gram86_run40_eq : (box17503_6_gram86_run32.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_6_gram86_run40 := by decide +kernel

private theorem box17503_6_gram86_run : box17503_6_gram85_left.bind (run row17503Orientation.signs 42 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a38190418431803153a871a881a787a3a381) = box17503_6_gram86_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a38190418431803153a871a881a787a3a381 box17503_6_gram86_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a381 box17503_6_gram86_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a251 box17503_6_gram86_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a1 box17503_6_gram86_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a192a1a25190414031a921952121a0a980 box17503_6_gram86_run32_eq (box17503_6_gram86_run40_eq)))))

def box17503_6_gram86 : Tree 11 := .close 42 0x905295a192a1a25190414031a921952121a0a980a1875187508792769184a073904375a184a172a140a197814381a871a371a2515187a08791847583708387a184a1a38190418431803153a871a881a787a3a381
private theorem box17503_6_gram86_checked : box17503_6_gram86.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram85_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram86_run (by decide +kernel)

private def box17503_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram85_right.bind (run row17503Orientation.signs 3 0x53a884a1a381))).map Grid.toRows)
private def box17503_6_gram87_run0 : Option (Grid 11) := box17503_6_gram87_run0Rows.map Grid.ofRows
private theorem box17503_6_gram87_run0_eq : (box17503_6_gram85_right.bind (run row17503Orientation.signs 3 0x53a884a1a381)) = box17503_6_gram87_run0 := by decide +kernel

private theorem box17503_6_gram87_run : box17503_6_gram85_right.bind (run row17503Orientation.signs 3 0x53a884a1a381) = box17503_6_gram87_run0 :=
  box17503_6_gram87_run0_eq

private def box17503_6_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram87_run0 0 0 1 8 (172583114980650) false).map Grid.toRows)
private def box17503_6_gram87_left : Option (Grid 11) := box17503_6_gram87_leftRows.map Grid.ofRows
private theorem box17503_6_gram87_left_eq : splitChild? row17503Orientation.signs box17503_6_gram87_run0 0 0 1 8 (172583114980650) false = box17503_6_gram87_left := by decide +kernel

private def box17503_6_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram87_run0 0 0 1 8 (172583114980650) true).map Grid.toRows)
private def box17503_6_gram87_right : Option (Grid 11) := box17503_6_gram87_rightRows.map Grid.ofRows
private theorem box17503_6_gram87_right_eq : splitChild? row17503Orientation.signs box17503_6_gram87_run0 0 0 1 8 (172583114980650) true = box17503_6_gram87_right := by decide +kernel

private def box17503_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram87_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a887a391835183a083a3819381a0818031))).map Grid.toRows)
private def box17503_6_gram88_run0 : Option (Grid 11) := box17503_6_gram88_run0Rows.map Grid.ofRows
private theorem box17503_6_gram88_run0_eq : (box17503_6_gram87_left.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a887a391835183a083a3819381a0818031)) = box17503_6_gram88_run0 := by decide +kernel

private def box17503_6_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram88_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a8))).map Grid.toRows)
private def box17503_6_gram88_run8 : Option (Grid 11) := box17503_6_gram88_run8Rows.map Grid.ofRows
private theorem box17503_6_gram88_run8_eq : (box17503_6_gram88_run0.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a8)) = box17503_6_gram88_run8 := by decide +kernel

private def box17503_6_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram88_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187))).map Grid.toRows)
private def box17503_6_gram88_run16 : Option (Grid 11) := box17503_6_gram88_run16Rows.map Grid.ofRows
private theorem box17503_6_gram88_run16_eq : (box17503_6_gram88_run8.bind (run row17503Orientation.signs 8 0x9276976292a172a19781a25121a0a9805187)) = box17503_6_gram88_run16 := by decide +kernel

private def box17503_6_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram88_run16.bind (run row17503Orientation.signs 1 0x9276))).map Grid.toRows)
private def box17503_6_gram88_run24 : Option (Grid 11) := box17503_6_gram88_run24Rows.map Grid.ofRows
private theorem box17503_6_gram88_run24_eq : (box17503_6_gram88_run16.bind (run row17503Orientation.signs 1 0x9276)) = box17503_6_gram88_run24 := by decide +kernel

private theorem box17503_6_gram88_run : box17503_6_gram87_left.bind (run row17503Orientation.signs 25 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a887a391835183a083a3819381a0818031) = box17503_6_gram88_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a887a391835183a083a3819381a0818031 box17503_6_gram88_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a8 box17503_6_gram88_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9276976292a172a19781a25121a0a9805187 box17503_6_gram88_run16_eq (box17503_6_gram88_run24_eq)))

def box17503_6_gram88 : Tree 11 := .close 25 0x9276976292a172a19781a25121a0a9805187a08787a175a1a081a25171a851a870a887a391835183a083a3819381a0818031
private theorem box17503_6_gram88_checked : box17503_6_gram88.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram87_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram88_run (by decide +kernel)

private def box17503_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram87_right.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031))).map Grid.toRows)
private def box17503_6_gram89_run0 : Option (Grid 11) := box17503_6_gram89_run0Rows.map Grid.ofRows
private theorem box17503_6_gram89_run0_eq : (box17503_6_gram87_right.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031)) = box17503_6_gram89_run0 := by decide +kernel

private def box17503_6_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram89_run0.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081))).map Grid.toRows)
private def box17503_6_gram89_run8 : Option (Grid 11) := box17503_6_gram89_run8Rows.map Grid.ofRows
private theorem box17503_6_gram89_run8_eq : (box17503_6_gram89_run0.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081)) = box17503_6_gram89_run8 := by decide +kernel

private def box17503_6_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram89_run8.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a1))).map Grid.toRows)
private def box17503_6_gram89_run16 : Option (Grid 11) := box17503_6_gram89_run16Rows.map Grid.ofRows
private theorem box17503_6_gram89_run16_eq : (box17503_6_gram89_run8.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a1)) = box17503_6_gram89_run16 := by decide +kernel

private def box17503_6_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram89_run16.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a980))).map Grid.toRows)
private def box17503_6_gram89_run24 : Option (Grid 11) := box17503_6_gram89_run24Rows.map Grid.ofRows
private theorem box17503_6_gram89_run24_eq : (box17503_6_gram89_run16.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a980)) = box17503_6_gram89_run24 := by decide +kernel

private def box17503_6_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram89_run24.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0))).map Grid.toRows)
private def box17503_6_gram89_run32 : Option (Grid 11) := box17503_6_gram89_run32Rows.map Grid.ofRows
private theorem box17503_6_gram89_run32_eq : (box17503_6_gram89_run24.bind (run row17503Orientation.signs 8 0x976297a192a19781a251a941a92121a0)) = box17503_6_gram89_run32 := by decide +kernel

private theorem box17503_6_gram89_run : box17503_6_gram87_right.bind (run row17503Orientation.signs 40 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031) = box17503_6_gram89_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031 box17503_6_gram89_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081 box17503_6_gram89_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a1 box17503_6_gram89_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a980 box17503_6_gram89_run24_eq (box17503_6_gram89_run32_eq))))

def box17503_6_gram89 : Tree 11 := .close 40 0x976297a192a19781a251a941a92121a0927691a2976292a1a251725121a0a9809276a2517251904121a05187918375a140a1a25151a85187a087708387a1a081a041403175a887a3a381438184318031
private theorem box17503_6_gram89_checked : box17503_6_gram89.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram87_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram89_run (by decide +kernel)

def box17503_6_gram87 : Tree 11 := .split 3 0x53a884a1a381 1 8 (172583114980650) box17503_6_gram88 box17503_6_gram89
private theorem box17503_6_gram87_checked : box17503_6_gram87.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram85_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram87_run box17503_6_gram87_left_eq box17503_6_gram87_right_eq box17503_6_gram88_checked box17503_6_gram89_checked

def box17503_6_gram85 : Tree 11 := .split 0 0x0 1 10 (19150761106380) box17503_6_gram86 box17503_6_gram87
private theorem box17503_6_gram85_checked : box17503_6_gram85.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram85_run box17503_6_gram85_left_eq box17503_6_gram85_right_eq box17503_6_gram86_checked box17503_6_gram87_checked

def box17503_6_gram71 : Tree 11 := .split 1 0x8431 8 10 (-120908491555489) box17503_6_gram72 box17503_6_gram85
private theorem box17503_6_gram71_checked : box17503_6_gram71.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram71_run box17503_6_gram71_left_eq box17503_6_gram71_right_eq box17503_6_gram72_checked box17503_6_gram85_checked

def box17503_6_gram67 : Tree 11 := .split 0 0x0 1 8 (147939440568982) box17503_6_gram68 box17503_6_gram71
theorem box17503_6_gram67_checked : box17503_6_gram67.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram67_run box17503_6_gram67_left_eq box17503_6_gram67_right_eq box17503_6_gram68_checked box17503_6_gram71_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
