module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram505_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_26_gram506_run0 : Option (Grid 12) := box30328_26_gram506_run0Rows.map Grid.ofRows
private theorem box30328_26_gram506_run0_eq : (box30328_26_gram505_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075)) = box30328_26_gram506_run0 := by decide +kernel

private theorem box30328_26_gram506_run : box30328_26_gram505_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075) = box30328_26_gram506_run0 :=
  box30328_26_gram506_run0_eq

private def box30328_26_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram506_run0 0 0 0 5 (197456956895869) false).map Grid.toRows)
private def box30328_26_gram506_left : Option (Grid 12) := box30328_26_gram506_leftRows.map Grid.ofRows
private theorem box30328_26_gram506_left_eq : splitChild? row30328Orientation.signs box30328_26_gram506_run0 0 0 0 5 (197456956895869) false = box30328_26_gram506_left := by decide +kernel

private def box30328_26_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram506_run0 0 0 0 5 (197456956895869) true).map Grid.toRows)
private def box30328_26_gram506_right : Option (Grid 12) := box30328_26_gram506_rightRows.map Grid.ofRows
private theorem box30328_26_gram506_right_eq : splitChild? row30328Orientation.signs box30328_26_gram506_run0 0 0 0 5 (197456956895869) true = box30328_26_gram506_right := by decide +kernel

private def box30328_26_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram506_left.bind (run row30328Orientation.signs 4 0x6372327072502150))).map Grid.toRows)
private def box30328_26_gram507_run0 : Option (Grid 12) := box30328_26_gram507_run0Rows.map Grid.ofRows
private theorem box30328_26_gram507_run0_eq : (box30328_26_gram506_left.bind (run row30328Orientation.signs 4 0x6372327072502150)) = box30328_26_gram507_run0 := by decide +kernel

private theorem box30328_26_gram507_run : box30328_26_gram506_left.bind (run row30328Orientation.signs 4 0x6372327072502150) = box30328_26_gram507_run0 :=
  box30328_26_gram507_run0_eq

private def box30328_26_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram507_run0 0 0 0 7 (84273847033508) false).map Grid.toRows)
private def box30328_26_gram507_left : Option (Grid 12) := box30328_26_gram507_leftRows.map Grid.ofRows
private theorem box30328_26_gram507_left_eq : splitChild? row30328Orientation.signs box30328_26_gram507_run0 0 0 0 7 (84273847033508) false = box30328_26_gram507_left := by decide +kernel

private def box30328_26_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram507_run0 0 0 0 7 (84273847033508) true).map Grid.toRows)
private def box30328_26_gram507_right : Option (Grid 12) := box30328_26_gram507_rightRows.map Grid.ofRows
private theorem box30328_26_gram507_right_eq : splitChild? row30328Orientation.signs box30328_26_gram507_run0 0 0 0 7 (84273847033508) true = box30328_26_gram507_right := by decide +kernel

private def box30328_26_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram507_left.bind (run row30328Orientation.signs 11 0xa051a1b0b052a051a1b0b2a0a0b5b0a5a051a1b0b052))).map Grid.toRows)
private def box30328_26_gram508_run0 : Option (Grid 12) := box30328_26_gram508_run0Rows.map Grid.ofRows
private theorem box30328_26_gram508_run0_eq : (box30328_26_gram507_left.bind (run row30328Orientation.signs 11 0xa051a1b0b052a051a1b0b2a0a0b5b0a5a051a1b0b052)) = box30328_26_gram508_run0 := by decide +kernel

private theorem box30328_26_gram508_run : box30328_26_gram507_left.bind (run row30328Orientation.signs 11 0xa051a1b0b052a051a1b0b2a0a0b5b0a5a051a1b0b052) = box30328_26_gram508_run0 :=
  box30328_26_gram508_run0_eq

private def box30328_26_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram508_run0 0 0 5 7 (-157834064921689) false).map Grid.toRows)
private def box30328_26_gram508_left : Option (Grid 12) := box30328_26_gram508_leftRows.map Grid.ofRows
private theorem box30328_26_gram508_left_eq : splitChild? row30328Orientation.signs box30328_26_gram508_run0 0 0 5 7 (-157834064921689) false = box30328_26_gram508_left := by decide +kernel

private def box30328_26_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram508_run0 0 0 5 7 (-157834064921689) true).map Grid.toRows)
private def box30328_26_gram508_right : Option (Grid 12) := box30328_26_gram508_rightRows.map Grid.ofRows
private theorem box30328_26_gram508_right_eq : splitChild? row30328Orientation.signs box30328_26_gram508_run0 0 0 5 7 (-157834064921689) true = box30328_26_gram508_right := by decide +kernel

private def box30328_26_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram508_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram509_run0 : Option (Grid 12) := box30328_26_gram509_run0Rows.map Grid.ofRows
private theorem box30328_26_gram509_run0_eq : (box30328_26_gram508_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram509_run0 := by decide +kernel

private theorem box30328_26_gram509_run : box30328_26_gram508_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram509_run0 :=
  box30328_26_gram509_run0_eq

def box30328_26_gram509 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram509_checked : box30328_26_gram509.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram508_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram509_run (by decide +kernel)

private def box30328_26_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram508_right.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5b0a586733172b0527251a051a1b0b2a063703270b3a7a2b5a0b5b1a5b0a5a37260727152b052a051a1b0b2a0a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_26_gram510_run0 : Option (Grid 12) := box30328_26_gram510_run0Rows.map Grid.ofRows
private theorem box30328_26_gram510_run0_eq : (box30328_26_gram508_right.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5b0a586733172b0527251a051a1b0b2a063703270b3a7a2b5a0b5b1a5b0a5a37260727152b052a051a1b0b2a0a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370)) = box30328_26_gram510_run0 := by decide +kernel

private def box30328_26_gram510_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram510_run0.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_26_gram510_run32 : Option (Grid 12) := box30328_26_gram510_run32Rows.map Grid.ofRows
private theorem box30328_26_gram510_run32_eq : (box30328_26_gram510_run0.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5)) = box30328_26_gram510_run32 := by decide +kernel

private def box30328_26_gram510_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram510_run32.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a0))).map Grid.toRows)
private def box30328_26_gram510_run64 : Option (Grid 12) := box30328_26_gram510_run64Rows.map Grid.ofRows
private theorem box30328_26_gram510_run64_eq : (box30328_26_gram510_run32.bind (run row30328Orientation.signs 32 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a0)) = box30328_26_gram510_run64 := by decide +kernel

private def box30328_26_gram510_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram510_run64.bind (run row30328Orientation.signs 1 0x6083))).map Grid.toRows)
private def box30328_26_gram510_run96 : Option (Grid 12) := box30328_26_gram510_run96Rows.map Grid.ofRows
private theorem box30328_26_gram510_run96_eq : (box30328_26_gram510_run64.bind (run row30328Orientation.signs 1 0x6083)) = box30328_26_gram510_run96 := by decide +kernel

private theorem box30328_26_gram510_run : box30328_26_gram508_right.bind (run row30328Orientation.signs 97 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5b0a586733172b0527251a051a1b0b2a063703270b3a7a2b5a0b5b1a5b0a5a37260727152b052a051a1b0b2a0a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370) = box30328_26_gram510_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5b0a586733172b0527251a051a1b0b2a063703270b3a7a2b5a0b5b1a5b0a5a37260727152b052a051a1b0b2a0a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370 box30328_26_gram510_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5 box30328_26_gram510_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a0 box30328_26_gram510_run64_eq (box30328_26_gram510_run96_eq)))

def box30328_26_gram510 : Tree 12 := .close 97 0x6083867380736072805282a072a0637087608730763063b8a8b782b6a2b5b3a586738073a853875380528730b310531063b882b6b1a5b0a58673b0528052a05182a06370317031726072a1b071b0b2a072a03270b31063b8a8b782b6a2b5a0b5b1a5b0a586738073a8533172b052a051a1b0b2a072a03270b31063b8a2b5a0b5b1a5b0a586733172b0527251a051a1b0b2a063703270b3a7a2b5a0b5b1a5b0a5a37260727152b052a051a1b0b2a0a2b572b5a0b5b3a5b1a571a5b0a5ba7587535370
private theorem box30328_26_gram510_checked : box30328_26_gram510.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram508_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram510_run (by decide +kernel)

def box30328_26_gram508 : Tree 12 := .split 11 0xa051a1b0b052a051a1b0b2a0a0b5b0a5a051a1b0b052 5 7 (-157834064921689) box30328_26_gram509 box30328_26_gram510
private theorem box30328_26_gram508_checked : box30328_26_gram508.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram507_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram508_run box30328_26_gram508_left_eq box30328_26_gram508_right_eq box30328_26_gram509_checked box30328_26_gram510_checked

private def box30328_26_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram507_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram511_run0 : Option (Grid 12) := box30328_26_gram511_run0Rows.map Grid.ofRows
private theorem box30328_26_gram511_run0_eq : (box30328_26_gram507_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram511_run0 := by decide +kernel

private theorem box30328_26_gram511_run : box30328_26_gram507_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram511_run0 :=
  box30328_26_gram511_run0_eq

def box30328_26_gram511 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram511_checked : box30328_26_gram511.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram507_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram511_run (by decide +kernel)

def box30328_26_gram507 : Tree 12 := .split 4 0x6372327072502150 0 7 (84273847033508) box30328_26_gram508 box30328_26_gram511
private theorem box30328_26_gram507_checked : box30328_26_gram507.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram506_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram507_run box30328_26_gram507_left_eq box30328_26_gram507_right_eq box30328_26_gram508_checked box30328_26_gram511_checked

private def box30328_26_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram506_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_26_gram512_run0 : Option (Grid 12) := box30328_26_gram512_run0Rows.map Grid.ofRows
private theorem box30328_26_gram512_run0_eq : (box30328_26_gram506_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_26_gram512_run0 := by decide +kernel

private theorem box30328_26_gram512_run : box30328_26_gram506_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_26_gram512_run0 :=
  box30328_26_gram512_run0_eq

def box30328_26_gram512 : Tree 12 := .close 1 0x7150
private theorem box30328_26_gram512_checked : box30328_26_gram512.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram506_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram512_run (by decide +kernel)

def box30328_26_gram506 : Tree 12 := .split 6 0x72b5b2a0a0b5b0a5ba75b075 0 5 (197456956895869) box30328_26_gram507 box30328_26_gram512
theorem box30328_26_gram506_checked : box30328_26_gram506.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram505_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram506_run box30328_26_gram506_left_eq box30328_26_gram506_right_eq box30328_26_gram507_checked box30328_26_gram512_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
