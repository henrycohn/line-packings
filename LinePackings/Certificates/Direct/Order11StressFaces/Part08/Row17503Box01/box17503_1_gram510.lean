module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram464_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_1_gram510_run0 : Option (Grid 11) := box17503_1_gram510_run0Rows.map Grid.ofRows
private theorem box17503_1_gram510_run0_eq : (box17503_1_gram464_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_1_gram510_run0 := by decide +kernel

private theorem box17503_1_gram510_run : box17503_1_gram464_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_1_gram510_run0 :=
  box17503_1_gram510_run0_eq

private def box17503_1_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram510_run0 0 0 8 10 (-117323378788146) false).map Grid.toRows)
private def box17503_1_gram510_left : Option (Grid 11) := box17503_1_gram510_leftRows.map Grid.ofRows
private theorem box17503_1_gram510_left_eq : splitChild? row17503Orientation.signs box17503_1_gram510_run0 0 0 8 10 (-117323378788146) false = box17503_1_gram510_left := by decide +kernel

private def box17503_1_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram510_run0 0 0 8 10 (-117323378788146) true).map Grid.toRows)
private def box17503_1_gram510_right : Option (Grid 11) := box17503_1_gram510_rightRows.map Grid.ofRows
private theorem box17503_1_gram510_right_eq : splitChild? row17503Orientation.signs box17503_1_gram510_run0 0 0 8 10 (-117323378788146) true = box17503_1_gram510_right := by decide +kernel

private def box17503_1_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram510_left.bind (run row17503Orientation.signs 2 0x91a8a285))).map Grid.toRows)
private def box17503_1_gram511_run0 : Option (Grid 11) := box17503_1_gram511_run0Rows.map Grid.ofRows
private theorem box17503_1_gram511_run0_eq : (box17503_1_gram510_left.bind (run row17503Orientation.signs 2 0x91a8a285)) = box17503_1_gram511_run0 := by decide +kernel

private theorem box17503_1_gram511_run : box17503_1_gram510_left.bind (run row17503Orientation.signs 2 0x91a8a285) = box17503_1_gram511_run0 :=
  box17503_1_gram511_run0_eq

private def box17503_1_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram511_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram511_left : Option (Grid 11) := box17503_1_gram511_leftRows.map Grid.ofRows
private theorem box17503_1_gram511_left_eq : splitChild? row17503Orientation.signs box17503_1_gram511_run0 0 0 1 8 (170019590148610) false = box17503_1_gram511_left := by decide +kernel

private def box17503_1_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram511_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram511_right : Option (Grid 11) := box17503_1_gram511_rightRows.map Grid.ofRows
private theorem box17503_1_gram511_right_eq : splitChild? row17503Orientation.signs box17503_1_gram511_run0 0 0 1 8 (170019590148610) true = box17503_1_gram511_right := by decide +kernel

private def box17503_1_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram511_left.bind (run row17503Orientation.signs 3 0x519875a89381))).map Grid.toRows)
private def box17503_1_gram512_run0 : Option (Grid 11) := box17503_1_gram512_run0Rows.map Grid.ofRows
private theorem box17503_1_gram512_run0_eq : (box17503_1_gram511_left.bind (run row17503Orientation.signs 3 0x519875a89381)) = box17503_1_gram512_run0 := by decide +kernel

private theorem box17503_1_gram512_run : box17503_1_gram511_left.bind (run row17503Orientation.signs 3 0x519875a89381) = box17503_1_gram512_run0 :=
  box17503_1_gram512_run0_eq

private def box17503_1_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram512_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram512_left : Option (Grid 11) := box17503_1_gram512_leftRows.map Grid.ofRows
private theorem box17503_1_gram512_left_eq : splitChild? row17503Orientation.signs box17503_1_gram512_run0 0 0 1 10 (130282393000512) false = box17503_1_gram512_left := by decide +kernel

private def box17503_1_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram512_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram512_right : Option (Grid 11) := box17503_1_gram512_rightRows.map Grid.ofRows
private theorem box17503_1_gram512_right_eq : splitChild? row17503Orientation.signs box17503_1_gram512_run0 0 0 1 10 (130282393000512) true = box17503_1_gram512_right := by decide +kernel

private def box17503_1_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram512_left.bind (run row17503Orientation.signs 7 0x5198954375a1438153a884a154a1))).map Grid.toRows)
private def box17503_1_gram513_run0 : Option (Grid 11) := box17503_1_gram513_run0Rows.map Grid.ofRows
private theorem box17503_1_gram513_run0_eq : (box17503_1_gram512_left.bind (run row17503Orientation.signs 7 0x5198954375a1438153a884a154a1)) = box17503_1_gram513_run0 := by decide +kernel

private theorem box17503_1_gram513_run : box17503_1_gram512_left.bind (run row17503Orientation.signs 7 0x5198954375a1438153a884a154a1) = box17503_1_gram513_run0 :=
  box17503_1_gram513_run0_eq

private def box17503_1_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram513_run0 0 0 8 10 (-130282393000512) false).map Grid.toRows)
private def box17503_1_gram513_left : Option (Grid 11) := box17503_1_gram513_leftRows.map Grid.ofRows
private theorem box17503_1_gram513_left_eq : splitChild? row17503Orientation.signs box17503_1_gram513_run0 0 0 8 10 (-130282393000512) false = box17503_1_gram513_left := by decide +kernel

private def box17503_1_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram513_run0 0 0 8 10 (-130282393000512) true).map Grid.toRows)
private def box17503_1_gram513_right : Option (Grid 11) := box17503_1_gram513_rightRows.map Grid.ofRows
private theorem box17503_1_gram513_right_eq : splitChild? row17503Orientation.signs box17503_1_gram513_run0 0 0 8 10 (-130282393000512) true = box17503_1_gram513_right := by decide +kernel

private def box17503_1_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram513_left.bind (run row17503Orientation.signs 8 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a94153a891a851a8a2857483718387a1a381))).map Grid.toRows)
private def box17503_1_gram514_run0 : Option (Grid 11) := box17503_1_gram514_run0Rows.map Grid.ofRows
private theorem box17503_1_gram514_run0_eq : (box17503_1_gram513_left.bind (run row17503Orientation.signs 8 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a94153a891a851a8a2857483718387a1a381)) = box17503_1_gram514_run0 := by decide +kernel

private def box17503_1_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram514_run0.bind (run row17503Orientation.signs 8 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a941))).map Grid.toRows)
private def box17503_1_gram514_run8 : Option (Grid 11) := box17503_1_gram514_run8Rows.map Grid.ofRows
private theorem box17503_1_gram514_run8_eq : (box17503_1_gram514_run0.bind (run row17503Orientation.signs 8 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a941)) = box17503_1_gram514_run8 := by decide +kernel

private def box17503_1_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram514_run8.bind (run row17503Orientation.signs 7 0x312032a921a992769381a3717251))).map Grid.toRows)
private def box17503_1_gram514_run16 : Option (Grid 11) := box17503_1_gram514_run16Rows.map Grid.ofRows
private theorem box17503_1_gram514_run16_eq : (box17503_1_gram514_run8.bind (run row17503Orientation.signs 7 0x312032a921a992769381a3717251)) = box17503_1_gram514_run16 := by decide +kernel

private theorem box17503_1_gram514_run : box17503_1_gram513_left.bind (run row17503Orientation.signs 23 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a94153a891a851a8a2857483718387a1a381) = box17503_1_gram514_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a94153a891a851a8a2857483718387a1a381 box17503_1_gram514_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a941 box17503_1_gram514_run8_eq (box17503_1_gram514_run16_eq))

def box17503_1_gram514 : Tree 11 := .close 23 0x312032a921a992769381a3717251519871a4954397a175a174a154a1a94153a891a851a8a2857483718387a1a381
private theorem box17503_1_gram514_checked : box17503_1_gram514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram513_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram514_run (by decide +kernel)

private def box17503_1_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram513_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a193817451a94153a891a851a854a1a381))).map Grid.toRows)
private def box17503_1_gram515_run0 : Option (Grid 11) := box17503_1_gram515_run0Rows.map Grid.ofRows
private theorem box17503_1_gram515_run0_eq : (box17503_1_gram513_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a193817451a94153a891a851a854a1a381)) = box17503_1_gram515_run0 := by decide +kernel

private def box17503_1_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram515_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a1))).map Grid.toRows)
private def box17503_1_gram515_run8 : Option (Grid 11) := box17503_1_gram515_run8Rows.map Grid.ofRows
private theorem box17503_1_gram515_run8_eq : (box17503_1_gram515_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a1)) = box17503_1_gram515_run8 := by decide +kernel

private def box17503_1_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram515_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a47183))).map Grid.toRows)
private def box17503_1_gram515_run16 : Option (Grid 11) := box17503_1_gram515_run16Rows.map Grid.ofRows
private theorem box17503_1_gram515_run16_eq : (box17503_1_gram515_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a47183)) = box17503_1_gram515_run16 := by decide +kernel

private def box17503_1_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram515_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371))).map Grid.toRows)
private def box17503_1_gram515_run24 : Option (Grid 11) := box17503_1_gram515_run24Rows.map Grid.ofRows
private theorem box17503_1_gram515_run24_eq : (box17503_1_gram515_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a19381a371)) = box17503_1_gram515_run24 := by decide +kernel

private def box17503_1_gram515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram515_run24.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_1_gram515_run32 : Option (Grid 11) := box17503_1_gram515_run32Rows.map Grid.ofRows
private theorem box17503_1_gram515_run32_eq : (box17503_1_gram515_run24.bind (run row17503Orientation.signs 1 0x3210)) = box17503_1_gram515_run32 := by decide +kernel

private theorem box17503_1_gram515_run : box17503_1_gram513_right.bind (run row17503Orientation.signs 33 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a193817451a94153a891a851a854a1a381) = box17503_1_gram515_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a193817451a94153a891a851a854a1a381 box17503_1_gram515_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a1 box17503_1_gram515_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a47183 box17503_1_gram515_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a9927697a491a474a19381a371 box17503_1_gram515_run24_eq (box17503_1_gram515_run32_eq))))

def box17503_1_gram515 : Tree 11 := .close 33 0x321032a921a9927697a491a474a19381a371a2517251a94191a85198a98591a4718387a195a891a8a98571a4954374a154a193817451a94153a891a851a854a1a381
private theorem box17503_1_gram515_checked : box17503_1_gram515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram513_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram515_run (by decide +kernel)

def box17503_1_gram513 : Tree 11 := .split 7 0x5198954375a1438153a884a154a1 8 10 (-130282393000512) box17503_1_gram514 box17503_1_gram515
private theorem box17503_1_gram513_checked : box17503_1_gram513.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram512_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram513_run box17503_1_gram513_left_eq box17503_1_gram513_right_eq box17503_1_gram514_checked box17503_1_gram515_checked

private def box17503_1_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram512_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a891a8519891a451a4718387a154a1a381))).map Grid.toRows)
private def box17503_1_gram516_run0 : Option (Grid 11) := box17503_1_gram516_run0Rows.map Grid.ofRows
private theorem box17503_1_gram516_run0_eq : (box17503_1_gram512_right.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a891a8519891a451a4718387a154a1a381)) = box17503_1_gram516_run0 := by decide +kernel

private def box17503_1_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram516_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a8))).map Grid.toRows)
private def box17503_1_gram516_run8 : Option (Grid 11) := box17503_1_gram516_run8Rows.map Grid.ofRows
private theorem box17503_1_gram516_run8_eq : (box17503_1_gram516_run0.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a8)) = box17503_1_gram516_run8 := by decide +kernel

private def box17503_1_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram516_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198))).map Grid.toRows)
private def box17503_1_gram516_run16 : Option (Grid 11) := box17503_1_gram516_run16Rows.map Grid.ofRows
private theorem box17503_1_gram516_run16_eq : (box17503_1_gram516_run8.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198)) = box17503_1_gram516_run16 := by decide +kernel

private def box17503_1_gram516_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram516_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251))).map Grid.toRows)
private def box17503_1_gram516_run24 : Option (Grid 11) := box17503_1_gram516_run24Rows.map Grid.ofRows
private theorem box17503_1_gram516_run24_eq : (box17503_1_gram516_run16.bind (run row17503Orientation.signs 8 0x321032a921a9927697a491a474a1a371a2517251)) = box17503_1_gram516_run24 := by decide +kernel

private def box17503_1_gram516_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram516_run24.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_1_gram516_run32 : Option (Grid 11) := box17503_1_gram516_run32Rows.map Grid.ofRows
private theorem box17503_1_gram516_run32_eq : (box17503_1_gram516_run24.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_1_gram516_run32 := by decide +kernel

private theorem box17503_1_gram516_run : box17503_1_gram512_right.bind (run row17503Orientation.signs 34 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a891a8519891a451a4718387a154a1a381) = box17503_1_gram516_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a891a8519891a451a4718387a154a1a381 box17503_1_gram516_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a8 box17503_1_gram516_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198 box17503_1_gram516_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a9927697a491a474a1a371a2517251 box17503_1_gram516_run24_eq (box17503_1_gram516_run32_eq))))

def box17503_1_gram516 : Tree 11 := .close 34 0x321032a921a9927697a491a474a1a371a2517251a941a98571a475a174a195a891a85198a98595a39381a3717451a94175a853a891a8519891a451a4718387a154a1a381
private theorem box17503_1_gram516_checked : box17503_1_gram516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram512_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram516_run (by decide +kernel)

def box17503_1_gram512 : Tree 11 := .split 3 0x519875a89381 1 10 (130282393000512) box17503_1_gram513 box17503_1_gram516
private theorem box17503_1_gram512_checked : box17503_1_gram512.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram511_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram512_run box17503_1_gram512_left_eq box17503_1_gram512_right_eq box17503_1_gram513_checked box17503_1_gram516_checked

private def box17503_1_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram511_right.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a975a853a891a887a1a981a3819381a081))).map Grid.toRows)
private def box17503_1_gram517_run0 : Option (Grid 11) := box17503_1_gram517_run0Rows.map Grid.ofRows
private theorem box17503_1_gram517_run0_eq : (box17503_1_gram511_right.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a975a853a891a887a1a981a3819381a081)) = box17503_1_gram517_run0 := by decide +kernel

private def box17503_1_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram517_run0.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a9))).map Grid.toRows)
private def box17503_1_gram517_run8 : Option (Grid 11) := box17503_1_gram517_run8Rows.map Grid.ofRows
private theorem box17503_1_gram517_run8_eq : (box17503_1_gram517_run0.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a9)) = box17503_1_gram517_run8 := by decide +kernel

private def box17503_1_gram517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram517_run8.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8))).map Grid.toRows)
private def box17503_1_gram517_run16 : Option (Grid 11) := box17503_1_gram517_run16Rows.map Grid.ofRows
private theorem box17503_1_gram517_run16_eq : (box17503_1_gram517_run8.bind (run row17503Orientation.signs 8 0x321021766194615265717251213064a961a932a8)) = box17503_1_gram517_run16 := by decide +kernel

private def box17503_1_gram517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram517_run16.bind (run row17503Orientation.signs 2 0x32102176))).map Grid.toRows)
private def box17503_1_gram517_run24 : Option (Grid 11) := box17503_1_gram517_run24Rows.map Grid.ofRows
private theorem box17503_1_gram517_run24_eq : (box17503_1_gram517_run16.bind (run row17503Orientation.signs 2 0x32102176)) = box17503_1_gram517_run24 := by decide +kernel

private theorem box17503_1_gram517_run : box17503_1_gram511_right.bind (run row17503Orientation.signs 26 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a975a853a891a887a1a981a3819381a081) = box17503_1_gram517_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a975a853a891a887a1a981a3819381a081 box17503_1_gram517_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a9 box17503_1_gram517_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321021766194615265717251213064a961a932a8 box17503_1_gram517_run16_eq (box17503_1_gram517_run24_eq)))

def box17503_1_gram517 : Tree 11 := .close 26 0x321021766194615265717251213064a961a932a8519882a5619495a3a941a310a21064a975a853a891a887a1a981a3819381a081
private theorem box17503_1_gram517_checked : box17503_1_gram517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram511_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram517_run (by decide +kernel)

def box17503_1_gram511 : Tree 11 := .split 2 0x91a8a285 1 8 (170019590148610) box17503_1_gram512 box17503_1_gram517
private theorem box17503_1_gram511_checked : box17503_1_gram511.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram510_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram511_run box17503_1_gram511_left_eq box17503_1_gram511_right_eq box17503_1_gram512_checked box17503_1_gram517_checked

private def box17503_1_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram510_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_1_gram518_run0 : Option (Grid 11) := box17503_1_gram518_run0Rows.map Grid.ofRows
private theorem box17503_1_gram518_run0_eq : (box17503_1_gram510_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_1_gram518_run0 := by decide +kernel

private theorem box17503_1_gram518_run : box17503_1_gram510_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_1_gram518_run0 :=
  box17503_1_gram518_run0_eq

private def box17503_1_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram518_run0 0 0 1 8 (170019590148610) false).map Grid.toRows)
private def box17503_1_gram518_left : Option (Grid 11) := box17503_1_gram518_leftRows.map Grid.ofRows
private theorem box17503_1_gram518_left_eq : splitChild? row17503Orientation.signs box17503_1_gram518_run0 0 0 1 8 (170019590148610) false = box17503_1_gram518_left := by decide +kernel

private def box17503_1_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram518_run0 0 0 1 8 (170019590148610) true).map Grid.toRows)
private def box17503_1_gram518_right : Option (Grid 11) := box17503_1_gram518_rightRows.map Grid.ofRows
private theorem box17503_1_gram518_right_eq : splitChild? row17503Orientation.signs box17503_1_gram518_run0 0 0 1 8 (170019590148610) true = box17503_1_gram518_right := by decide +kernel

private def box17503_1_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram518_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_1_gram519_run0 : Option (Grid 11) := box17503_1_gram519_run0Rows.map Grid.ofRows
private theorem box17503_1_gram519_run0_eq : (box17503_1_gram518_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_1_gram519_run0 := by decide +kernel

private theorem box17503_1_gram519_run : box17503_1_gram518_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_1_gram519_run0 :=
  box17503_1_gram519_run0_eq

private def box17503_1_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram519_run0 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram519_left : Option (Grid 11) := box17503_1_gram519_leftRows.map Grid.ofRows
private theorem box17503_1_gram519_left_eq : splitChild? row17503Orientation.signs box17503_1_gram519_run0 0 0 1 10 (130282393000512) false = box17503_1_gram519_left := by decide +kernel

private def box17503_1_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram519_run0 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram519_right : Option (Grid 11) := box17503_1_gram519_rightRows.map Grid.ofRows
private theorem box17503_1_gram519_right_eq : splitChild? row17503Orientation.signs box17503_1_gram519_run0 0 0 1 10 (130282393000512) true = box17503_1_gram519_right := by decide +kernel

private def box17503_1_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram519_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_1_gram520_run0 : Option (Grid 11) := box17503_1_gram520_run0Rows.map Grid.ofRows
private theorem box17503_1_gram520_run0_eq : (box17503_1_gram519_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_1_gram520_run0 := by decide +kernel

private theorem box17503_1_gram520_run : box17503_1_gram519_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_1_gram520_run0 :=
  box17503_1_gram520_run0_eq

private def box17503_1_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram520_run0 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram520_left : Option (Grid 11) := box17503_1_gram520_leftRows.map Grid.ofRows
private theorem box17503_1_gram520_left_eq : splitChild? row17503Orientation.signs box17503_1_gram520_run0 0 0 8 10 (-104364364575780) false = box17503_1_gram520_left := by decide +kernel

private def box17503_1_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram520_run0 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram520_right : Option (Grid 11) := box17503_1_gram520_rightRows.map Grid.ofRows
private theorem box17503_1_gram520_right_eq : splitChild? row17503Orientation.signs box17503_1_gram520_run0 0 0 8 10 (-104364364575780) true = box17503_1_gram520_right := by decide +kernel

private def box17503_1_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram520_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1))).map Grid.toRows)
private def box17503_1_gram521_run0 : Option (Grid 11) := box17503_1_gram521_run0Rows.map Grid.ofRows
private theorem box17503_1_gram521_run0_eq : (box17503_1_gram520_left.bind (run row17503Orientation.signs 8 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1)) = box17503_1_gram521_run0 := by decide +kernel

private def box17503_1_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram521_run0.bind (run row17503Orientation.signs 6 0x53a8a37171a474a1745175a1))).map Grid.toRows)
private def box17503_1_gram521_run8 : Option (Grid 11) := box17503_1_gram521_run8Rows.map Grid.ofRows
private theorem box17503_1_gram521_run8_eq : (box17503_1_gram521_run0.bind (run row17503Orientation.signs 6 0x53a8a37171a474a1745175a1)) = box17503_1_gram521_run8 := by decide +kernel

private theorem box17503_1_gram521_run : box17503_1_gram520_left.bind (run row17503Orientation.signs 14 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1) = box17503_1_gram521_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1 box17503_1_gram521_run0_eq (box17503_1_gram521_run8_eq)

private def box17503_1_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram521_run8 0 0 1 8 (157490653191744) false).map Grid.toRows)
private def box17503_1_gram521_left : Option (Grid 11) := box17503_1_gram521_leftRows.map Grid.ofRows
private theorem box17503_1_gram521_left_eq : splitChild? row17503Orientation.signs box17503_1_gram521_run8 0 0 1 8 (157490653191744) false = box17503_1_gram521_left := by decide +kernel

private def box17503_1_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram521_run8 0 0 1 8 (157490653191744) true).map Grid.toRows)
private def box17503_1_gram521_right : Option (Grid 11) := box17503_1_gram521_rightRows.map Grid.ofRows
private theorem box17503_1_gram521_right_eq : splitChild? row17503Orientation.signs box17503_1_gram521_run8 0 0 1 8 (157490653191744) true = box17503_1_gram521_right := by decide +kernel

private def box17503_1_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram521_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a98587a3954387a1a38193814381a0818031))).map Grid.toRows)
private def box17503_1_gram522_run0 : Option (Grid 11) := box17503_1_gram522_run0Rows.map Grid.ofRows
private theorem box17503_1_gram522_run0_eq : (box17503_1_gram521_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a98587a3954387a1a38193814381a0818031)) = box17503_1_gram522_run0 := by decide +kernel

private def box17503_1_gram522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram522_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a985))).map Grid.toRows)
private def box17503_1_gram522_run8 : Option (Grid 11) := box17503_1_gram522_run8Rows.map Grid.ofRows
private theorem box17503_1_gram522_run8_eq : (box17503_1_gram522_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a985)) = box17503_1_gram522_run8 := by decide +kernel

private def box17503_1_gram522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram522_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a941))).map Grid.toRows)
private def box17503_1_gram522_run16 : Option (Grid 11) := box17503_1_gram522_run16Rows.map Grid.ofRows
private theorem box17503_1_gram522_run16_eq : (box17503_1_gram522_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28597a491a4718387a192a1a2517251a941)) = box17503_1_gram522_run16 := by decide +kernel

private def box17503_1_gram522_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram522_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285))).map Grid.toRows)
private def box17503_1_gram522_run24 : Option (Grid 11) := box17503_1_gram522_run24Rows.map Grid.ofRows
private theorem box17503_1_gram522_run24_eq : (box17503_1_gram522_run16.bind (run row17503Orientation.signs 5 0x21a7219772969276a285)) = box17503_1_gram522_run24 := by decide +kernel

private theorem box17503_1_gram522_run : box17503_1_gram521_left.bind (run row17503Orientation.signs 29 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a98587a3954387a1a38193814381a0818031) = box17503_1_gram522_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a98587a3954387a1a38193814381a0818031 box17503_1_gram522_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a985 box17503_1_gram522_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x21a7219772969276a28597a491a4718387a192a1a2517251a941 box17503_1_gram522_run16_eq (box17503_1_gram522_run24_eq)))

def box17503_1_gram522 : Tree 11 := .close 29 0x21a7219772969276a28597a491a4718387a192a1a2517251a94182a0a250215075a891a851a850a8a98587a3954387a1a38193814381a0818031
private theorem box17503_1_gram522_checked : box17503_1_gram522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram521_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram522_run (by decide +kernel)

private def box17503_1_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram521_right.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183954387a184a193814381a08184318031))).map Grid.toRows)
private def box17503_1_gram523_run0 : Option (Grid 11) := box17503_1_gram523_run0Rows.map Grid.ofRows
private theorem box17503_1_gram523_run0_eq : (box17503_1_gram521_right.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183954387a184a193814381a08184318031)) = box17503_1_gram523_run0 := by decide +kernel

private def box17503_1_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram523_run0.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183))).map Grid.toRows)
private def box17503_1_gram523_run8 : Option (Grid 11) := box17503_1_gram523_run8Rows.map Grid.ofRows
private theorem box17503_1_gram523_run8_eq : (box17503_1_gram523_run0.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183)) = box17503_1_gram523_run8 := by decide +kernel

private def box17503_1_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram523_run8.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a1))).map Grid.toRows)
private def box17503_1_gram523_run16 : Option (Grid 11) := box17503_1_gram523_run16Rows.map Grid.ofRows
private theorem box17503_1_gram523_run16_eq : (box17503_1_gram523_run8.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a1)) = box17503_1_gram523_run16 := by decide +kernel

private def box17503_1_gram523_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram523_run16.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a985))).map Grid.toRows)
private def box17503_1_gram523_run24 : Option (Grid 11) := box17503_1_gram523_run24Rows.map Grid.ofRows
private theorem box17503_1_gram523_run24_eq : (box17503_1_gram523_run16.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a985)) = box17503_1_gram523_run24 := by decide +kernel

private def box17503_1_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram523_run24.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a251))).map Grid.toRows)
private def box17503_1_gram523_run32 : Option (Grid 11) := box17503_1_gram523_run32Rows.map Grid.ofRows
private theorem box17503_1_gram523_run32_eq : (box17503_1_gram523_run24.bind (run row17503Orientation.signs 8 0x907670939762905297a192a193819081a271a251)) = box17503_1_gram523_run32 := by decide +kernel

private def box17503_1_gram523_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram523_run32.bind (run row17503Orientation.signs 2 0x90767093))).map Grid.toRows)
private def box17503_1_gram523_run40 : Option (Grid 11) := box17503_1_gram523_run40Rows.map Grid.ofRows
private theorem box17503_1_gram523_run40_eq : (box17503_1_gram523_run32.bind (run row17503Orientation.signs 2 0x90767093)) = box17503_1_gram523_run40 := by decide +kernel

private theorem box17503_1_gram523_run : box17503_1_gram521_right.bind (run row17503Orientation.signs 42 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183954387a184a193814381a08184318031) = box17503_1_gram523_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183954387a184a193814381a08184318031 box17503_1_gram523_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183 box17503_1_gram523_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a1 box17503_1_gram523_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a985 box17503_1_gram523_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x907670939762905297a192a193819081a271a251 box17503_1_gram523_run32_eq (box17503_1_gram523_run40_eq)))))

def box17503_1_gram523 : Tree 11 := .close 42 0x907670939762905297a192a193819081a271a2517251a9419031215091a851987296a98597a491a49543605275a174a154a192a193814381a94191a851a850a8a9857183954387a184a193814381a08184318031
private theorem box17503_1_gram523_checked : box17503_1_gram523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram521_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram523_run (by decide +kernel)

def box17503_1_gram521 : Tree 11 := .split 14 0x53a8a37171a474a1745175a154a1503175a853a891a851a8a28584a1 1 8 (157490653191744) box17503_1_gram522 box17503_1_gram523
private theorem box17503_1_gram521_checked : box17503_1_gram521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram520_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram521_run box17503_1_gram521_left_eq box17503_1_gram521_right_eq box17503_1_gram522_checked box17503_1_gram523_checked

private def box17503_1_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram520_right.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a1938143814081a25175a853a891a851a884a1))).map Grid.toRows)
private def box17503_1_gram524_run0 : Option (Grid 11) := box17503_1_gram524_run0Rows.map Grid.ofRows
private theorem box17503_1_gram524_run0_eq : (box17503_1_gram520_right.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a1938143814081a25175a853a891a851a884a1)) = box17503_1_gram524_run0 := by decide +kernel

private def box17503_1_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram524_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a19381))).map Grid.toRows)
private def box17503_1_gram524_run8 : Option (Grid 11) := box17503_1_gram524_run8Rows.map Grid.ofRows
private theorem box17503_1_gram524_run8_eq : (box17503_1_gram524_run0.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a19381)) = box17503_1_gram524_run8 := by decide +kernel

private def box17503_1_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram524_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251))).map Grid.toRows)
private def box17503_1_gram524_run16 : Option (Grid 11) := box17503_1_gram524_run16Rows.map Grid.ofRows
private theorem box17503_1_gram524_run16_eq : (box17503_1_gram524_run8.bind (run row17503Orientation.signs 8 0x905292a1a291a9819081903191a8927697a491a474a17251)) = box17503_1_gram524_run16 := by decide +kernel

private def box17503_1_gram524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram524_run16.bind (run row17503Orientation.signs 4 0x905292a1a291a981))).map Grid.toRows)
private def box17503_1_gram524_run24 : Option (Grid 11) := box17503_1_gram524_run24Rows.map Grid.ofRows
private theorem box17503_1_gram524_run24_eq : (box17503_1_gram524_run16.bind (run row17503Orientation.signs 4 0x905292a1a291a981)) = box17503_1_gram524_run24 := by decide +kernel

private theorem box17503_1_gram524_run : box17503_1_gram520_right.bind (run row17503Orientation.signs 28 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a1938143814081a25175a853a891a851a884a1) = box17503_1_gram524_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a1938143814081a25175a853a891a851a884a1 box17503_1_gram524_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a19381 box17503_1_gram524_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x905292a1a291a9819081903191a8927697a491a474a17251 box17503_1_gram524_run16_eq (box17503_1_gram524_run24_eq)))

def box17503_1_gram524 : Tree 11 := .close 28 0x905292a1a291a9819081903191a8927697a491a474a17251a98571a474539543504375a154a1938143814081a25175a853a891a851a884a1
private theorem box17503_1_gram524_checked : box17503_1_gram524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram520_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram524_run (by decide +kernel)

def box17503_1_gram520 : Tree 11 := .split 1 0xa371 8 10 (-104364364575780) box17503_1_gram521 box17503_1_gram524
private theorem box17503_1_gram520_checked : box17503_1_gram520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram519_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram520_run box17503_1_gram520_left_eq box17503_1_gram520_right_eq box17503_1_gram521_checked box17503_1_gram524_checked

private def box17503_1_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram519_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a081a371))).map Grid.toRows)
private def box17503_1_gram525_run0 : Option (Grid 11) := box17503_1_gram525_run0Rows.map Grid.ofRows
private theorem box17503_1_gram525_run0_eq : (box17503_1_gram519_right.bind (run row17503Orientation.signs 8 0x504354a1438153a851a891a451a484a140a1a081a371)) = box17503_1_gram525_run0 := by decide +kernel

private def box17503_1_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram525_run0.bind (run row17503Orientation.signs 3 0x504354a14381))).map Grid.toRows)
private def box17503_1_gram525_run8 : Option (Grid 11) := box17503_1_gram525_run8Rows.map Grid.ofRows
private theorem box17503_1_gram525_run8_eq : (box17503_1_gram525_run0.bind (run row17503Orientation.signs 3 0x504354a14381)) = box17503_1_gram525_run8 := by decide +kernel

private theorem box17503_1_gram525_run : box17503_1_gram519_right.bind (run row17503Orientation.signs 11 0x504354a1438153a851a891a451a484a140a1a081a371) = box17503_1_gram525_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x504354a1438153a851a891a451a484a140a1a081a371 box17503_1_gram525_run0_eq (box17503_1_gram525_run8_eq)

private def box17503_1_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram525_run8 0 0 8 10 (-104364364575780) false).map Grid.toRows)
private def box17503_1_gram525_left : Option (Grid 11) := box17503_1_gram525_leftRows.map Grid.ofRows
private theorem box17503_1_gram525_left_eq : splitChild? row17503Orientation.signs box17503_1_gram525_run8 0 0 8 10 (-104364364575780) false = box17503_1_gram525_left := by decide +kernel

private def box17503_1_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram525_run8 0 0 8 10 (-104364364575780) true).map Grid.toRows)
private def box17503_1_gram525_right : Option (Grid 11) := box17503_1_gram525_rightRows.map Grid.ofRows
private theorem box17503_1_gram525_right_eq : splitChild? row17503Orientation.signs box17503_1_gram525_run8 0 0 8 10 (-104364364575780) true = box17503_1_gram525_right := by decide +kernel

private def box17503_1_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram525_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a193814381a94153a891a851a850a884a1))).map Grid.toRows)
private def box17503_1_gram526_run0 : Option (Grid 11) := box17503_1_gram526_run0Rows.map Grid.ofRows
private theorem box17503_1_gram526_run0_eq : (box17503_1_gram525_left.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a193814381a94153a891a851a850a884a1)) = box17503_1_gram526_run0 := by decide +kernel

private def box17503_1_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram526_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a1))).map Grid.toRows)
private def box17503_1_gram526_run8 : Option (Grid 11) := box17503_1_gram526_run8Rows.map Grid.ofRows
private theorem box17503_1_gram526_run8_eq : (box17503_1_gram526_run0.bind (run row17503Orientation.signs 8 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a1)) = box17503_1_gram526_run8 := by decide +kernel

private def box17503_1_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram526_run8.bind (run row17503Orientation.signs 6 0x905292a1a251903195a85198))).map Grid.toRows)
private def box17503_1_gram526_run16 : Option (Grid 11) := box17503_1_gram526_run16Rows.map Grid.ofRows
private theorem box17503_1_gram526_run16_eq : (box17503_1_gram526_run8.bind (run row17503Orientation.signs 6 0x905292a1a251903195a85198)) = box17503_1_gram526_run16 := by decide +kernel

private theorem box17503_1_gram526_run : box17503_1_gram525_left.bind (run row17503Orientation.signs 22 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a193814381a94153a891a851a850a884a1) = box17503_1_gram526_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a193814381a94153a891a851a850a884a1 box17503_1_gram526_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a1 box17503_1_gram526_run8_eq (box17503_1_gram526_run16_eq))

def box17503_1_gram526 : Tree 11 := .close 22 0x905292a1a251903195a8519891a49381a94195a891a8a985954354a193814381a94153a891a851a850a884a1
private theorem box17503_1_gram526_checked : box17503_1_gram526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram525_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram526_run (by decide +kernel)

private def box17503_1_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram525_right.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8a985954354a1938153a891a851a850a8))).map Grid.toRows)
private def box17503_1_gram527_run0 : Option (Grid 11) := box17503_1_gram527_run0Rows.map Grid.ofRows
private theorem box17503_1_gram527_run0_eq : (box17503_1_gram525_right.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8a985954354a1938153a891a851a850a8)) = box17503_1_gram527_run0 := by decide +kernel

private def box17503_1_gram527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram527_run0.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8))).map Grid.toRows)
private def box17503_1_gram527_run8 : Option (Grid 11) := box17503_1_gram527_run8Rows.map Grid.ofRows
private theorem box17503_1_gram527_run8_eq : (box17503_1_gram527_run0.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8)) = box17503_1_gram527_run8 := by decide +kernel

private def box17503_1_gram527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram527_run8.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a49543))).map Grid.toRows)
private def box17503_1_gram527_run16 : Option (Grid 11) := box17503_1_gram527_run16Rows.map Grid.ofRows
private theorem box17503_1_gram527_run16_eq : (box17503_1_gram527_run8.bind (run row17503Orientation.signs 8 0x809190319180931091a4905292a19381a941903195a891a8a98591a49543)) = box17503_1_gram527_run16 := by decide +kernel

private def box17503_1_gram527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram527_run16.bind (run row17503Orientation.signs 7 0x809190319180931091a4905292a1))).map Grid.toRows)
private def box17503_1_gram527_run24 : Option (Grid 11) := box17503_1_gram527_run24Rows.map Grid.ofRows
private theorem box17503_1_gram527_run24_eq : (box17503_1_gram527_run16.bind (run row17503Orientation.signs 7 0x809190319180931091a4905292a1)) = box17503_1_gram527_run24 := by decide +kernel

private theorem box17503_1_gram527_run : box17503_1_gram525_right.bind (run row17503Orientation.signs 31 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8a985954354a1938153a891a851a850a8) = box17503_1_gram527_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8a985954354a1938153a891a851a850a8 box17503_1_gram527_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8 box17503_1_gram527_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809190319180931091a4905292a19381a941903195a891a8a98591a49543 box17503_1_gram527_run16_eq (box17503_1_gram527_run24_eq)))

def box17503_1_gram527 : Tree 11 := .close 31 0x809190319180931091a4905292a19381a941903195a891a8a98591a495439381a94191a8a98591a49543938191a8a985954354a1938153a891a851a850a8
private theorem box17503_1_gram527_checked : box17503_1_gram527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram525_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram527_run (by decide +kernel)

def box17503_1_gram525 : Tree 11 := .split 11 0x504354a1438153a851a891a451a484a140a1a081a371 8 10 (-104364364575780) box17503_1_gram526 box17503_1_gram527
private theorem box17503_1_gram525_checked : box17503_1_gram525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram519_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram525_run box17503_1_gram525_left_eq box17503_1_gram525_right_eq box17503_1_gram526_checked box17503_1_gram527_checked

def box17503_1_gram519 : Tree 11 := .split 1 0x8031 1 10 (130282393000512) box17503_1_gram520 box17503_1_gram525
private theorem box17503_1_gram519_checked : box17503_1_gram519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram518_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram519_run box17503_1_gram519_left_eq box17503_1_gram519_right_eq box17503_1_gram520_checked box17503_1_gram525_checked

private def box17503_1_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram518_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31091a851a884a1a08184318031))).map Grid.toRows)
private def box17503_1_gram528_run0 : Option (Grid 11) := box17503_1_gram528_run0Rows.map Grid.ofRows
private theorem box17503_1_gram528_run0_eq : (box17503_1_gram518_right.bind (run row17503Orientation.signs 8 0x53a85198954354a193814381a31091a851a884a1a08184318031)) = box17503_1_gram528_run0 := by decide +kernel

private def box17503_1_gram528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram528_run0.bind (run row17503Orientation.signs 5 0x53a85198954354a19381))).map Grid.toRows)
private def box17503_1_gram528_run8 : Option (Grid 11) := box17503_1_gram528_run8Rows.map Grid.ofRows
private theorem box17503_1_gram528_run8_eq : (box17503_1_gram528_run0.bind (run row17503Orientation.signs 5 0x53a85198954354a19381)) = box17503_1_gram528_run8 := by decide +kernel

private theorem box17503_1_gram528_run : box17503_1_gram518_right.bind (run row17503Orientation.signs 13 0x53a85198954354a193814381a31091a851a884a1a08184318031) = box17503_1_gram528_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x53a85198954354a193814381a31091a851a884a1a08184318031 box17503_1_gram528_run0_eq (box17503_1_gram528_run8_eq)

private def box17503_1_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram528_run8 0 0 1 10 (130282393000512) false).map Grid.toRows)
private def box17503_1_gram528_left : Option (Grid 11) := box17503_1_gram528_leftRows.map Grid.ofRows
private theorem box17503_1_gram528_left_eq : splitChild? row17503Orientation.signs box17503_1_gram528_run8 0 0 1 10 (130282393000512) false = box17503_1_gram528_left := by decide +kernel

private def box17503_1_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram528_run8 0 0 1 10 (130282393000512) true).map Grid.toRows)
private def box17503_1_gram528_right : Option (Grid 11) := box17503_1_gram528_rightRows.map Grid.ofRows
private theorem box17503_1_gram528_right_eq : splitChild? row17503Orientation.signs box17503_1_gram528_run8 0 0 1 10 (130282393000512) true = box17503_1_gram528_right := by decide +kernel

private def box17503_1_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram528_left.bind (run row17503Orientation.signs 8 0x9310905292a19381903195a891a49381a94191a8a98591a495a850a8a9859543504354a140a1a941))).map Grid.toRows)
private def box17503_1_gram529_run0 : Option (Grid 11) := box17503_1_gram529_run0Rows.map Grid.ofRows
private theorem box17503_1_gram529_run0_eq : (box17503_1_gram528_left.bind (run row17503Orientation.signs 8 0x9310905292a19381903195a891a49381a94191a8a98591a495a850a8a9859543504354a140a1a941)) = box17503_1_gram529_run0 := by decide +kernel

private def box17503_1_gram529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram529_run0.bind (run row17503Orientation.signs 8 0x9310905292a19381903195a891a49381a94191a8a98591a4))).map Grid.toRows)
private def box17503_1_gram529_run8 : Option (Grid 11) := box17503_1_gram529_run8Rows.map Grid.ofRows
private theorem box17503_1_gram529_run8_eq : (box17503_1_gram529_run0.bind (run row17503Orientation.signs 8 0x9310905292a19381903195a891a49381a94191a8a98591a4)) = box17503_1_gram529_run8 := by decide +kernel

private def box17503_1_gram529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram529_run8.bind (run row17503Orientation.signs 4 0x9310905292a19381))).map Grid.toRows)
private def box17503_1_gram529_run16 : Option (Grid 11) := box17503_1_gram529_run16Rows.map Grid.ofRows
private theorem box17503_1_gram529_run16_eq : (box17503_1_gram529_run8.bind (run row17503Orientation.signs 4 0x9310905292a19381)) = box17503_1_gram529_run16 := by decide +kernel

private theorem box17503_1_gram529_run : box17503_1_gram528_left.bind (run row17503Orientation.signs 20 0x9310905292a19381903195a891a49381a94191a8a98591a495a850a8a9859543504354a140a1a941) = box17503_1_gram529_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x9310905292a19381903195a891a49381a94191a8a98591a495a850a8a9859543504354a140a1a941 box17503_1_gram529_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x9310905292a19381903195a891a49381a94191a8a98591a4 box17503_1_gram529_run8_eq (box17503_1_gram529_run16_eq))

def box17503_1_gram529 : Tree 11 := .close 20 0x9310905292a19381903195a891a49381a94191a8a98591a495a850a8a9859543504354a140a1a941
private theorem box17503_1_gram529_checked : box17503_1_gram529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram528_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram529_run (by decide +kernel)

private def box17503_1_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram528_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a98591a451a49543504354a140a1a081a941))).map Grid.toRows)
private def box17503_1_gram530_run0 : Option (Grid 11) := box17503_1_gram530_run0Rows.map Grid.ofRows
private theorem box17503_1_gram530_run0_eq : (box17503_1_gram528_right.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a98591a451a49543504354a140a1a081a941)) = box17503_1_gram530_run0 := by decide +kernel

private def box17503_1_gram530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram530_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a985))).map Grid.toRows)
private def box17503_1_gram530_run8 : Option (Grid 11) := box17503_1_gram530_run8Rows.map Grid.ofRows
private theorem box17503_1_gram530_run8_eq : (box17503_1_gram530_run0.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a985)) = box17503_1_gram530_run8 := by decide +kernel

private def box17503_1_gram530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram530_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198))).map Grid.toRows)
private def box17503_1_gram530_run16 : Option (Grid 11) := box17503_1_gram530_run16Rows.map Grid.ofRows
private theorem box17503_1_gram530_run16_eq : (box17503_1_gram530_run8.bind (run row17503Orientation.signs 8 0x931091a4905292a19381a251903195a891a85198)) = box17503_1_gram530_run16 := by decide +kernel

private def box17503_1_gram530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram530_run16.bind (run row17503Orientation.signs 2 0x931091a4))).map Grid.toRows)
private def box17503_1_gram530_run24 : Option (Grid 11) := box17503_1_gram530_run24Rows.map Grid.ofRows
private theorem box17503_1_gram530_run24_eq : (box17503_1_gram530_run16.bind (run row17503Orientation.signs 2 0x931091a4)) = box17503_1_gram530_run24 := by decide +kernel

private theorem box17503_1_gram530_run : box17503_1_gram528_right.bind (run row17503Orientation.signs 26 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a98591a451a49543504354a140a1a081a941) = box17503_1_gram530_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a98591a451a49543504354a140a1a081a941 box17503_1_gram530_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a985 box17503_1_gram530_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x931091a4905292a19381a251903195a891a85198 box17503_1_gram530_run16_eq (box17503_1_gram530_run24_eq)))

def box17503_1_gram530 : Tree 11 := .close 26 0x931091a4905292a19381a251903195a891a85198a98591a49381a94195a891a850a8a98591a451a49543504354a140a1a081a941
private theorem box17503_1_gram530_checked : box17503_1_gram530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram528_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram530_run (by decide +kernel)

def box17503_1_gram528 : Tree 11 := .split 13 0x53a85198954354a193814381a31091a851a884a1a08184318031 1 10 (130282393000512) box17503_1_gram529 box17503_1_gram530
private theorem box17503_1_gram528_checked : box17503_1_gram528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram518_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram528_run box17503_1_gram528_left_eq box17503_1_gram528_right_eq box17503_1_gram529_checked box17503_1_gram530_checked

def box17503_1_gram518 : Tree 11 := .split 1 0x53a8 1 8 (170019590148610) box17503_1_gram519 box17503_1_gram528
private theorem box17503_1_gram518_checked : box17503_1_gram518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram510_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram518_run box17503_1_gram518_left_eq box17503_1_gram518_right_eq box17503_1_gram519_checked box17503_1_gram528_checked

def box17503_1_gram510 : Tree 11 := .split 2 0x91a451a4 8 10 (-117323378788146) box17503_1_gram511 box17503_1_gram518
theorem box17503_1_gram510_checked : box17503_1_gram510.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram464_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram510_run box17503_1_gram510_left_eq box17503_1_gram510_right_eq box17503_1_gram511_checked box17503_1_gram518_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
