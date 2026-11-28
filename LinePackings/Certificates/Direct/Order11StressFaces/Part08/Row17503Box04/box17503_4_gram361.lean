module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram360_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a2859041408184a582a5a28591a4a983))).map Grid.toRows)
private def box17503_4_gram361_run0 : Option (Grid 11) := box17503_4_gram361_run0Rows.map Grid.ofRows
private theorem box17503_4_gram361_run0_eq : (box17503_4_gram360_left.bind (run row17503Orientation.signs 8 0x82a5a28591a4a98082a5a2859041408184a582a5a28591a4a983)) = box17503_4_gram361_run0 := by decide +kernel

private def box17503_4_gram361_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram361_run0.bind (run row17503Orientation.signs 5 0x82a5a28591a4a98082a5))).map Grid.toRows)
private def box17503_4_gram361_run8 : Option (Grid 11) := box17503_4_gram361_run8Rows.map Grid.ofRows
private theorem box17503_4_gram361_run8_eq : (box17503_4_gram361_run0.bind (run row17503Orientation.signs 5 0x82a5a28591a4a98082a5)) = box17503_4_gram361_run8 := by decide +kernel

private theorem box17503_4_gram361_run : box17503_4_gram360_left.bind (run row17503Orientation.signs 13 0x82a5a28591a4a98082a5a2859041408184a582a5a28591a4a983) = box17503_4_gram361_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a5a28591a4a98082a5a2859041408184a582a5a28591a4a983 box17503_4_gram361_run0_eq (box17503_4_gram361_run8_eq)

private def box17503_4_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram361_run8 0 0 1 8 (47502543575728) false).map Grid.toRows)
private def box17503_4_gram361_left : Option (Grid 11) := box17503_4_gram361_leftRows.map Grid.ofRows
private theorem box17503_4_gram361_left_eq : splitChild? row17503Orientation.signs box17503_4_gram361_run8 0 0 1 8 (47502543575728) false = box17503_4_gram361_left := by decide +kernel

private def box17503_4_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram361_run8 0 0 1 8 (47502543575728) true).map Grid.toRows)
private def box17503_4_gram361_right : Option (Grid 11) := box17503_4_gram361_rightRows.map Grid.ofRows
private theorem box17503_4_gram361_right_eq : splitChild? row17503Orientation.signs box17503_4_gram361_run8 0 0 1 8 (47502543575728) true = box17503_4_gram361_right := by decide +kernel

private def box17503_4_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram361_left.bind (run row17503Orientation.signs 8 0xa980908191a4a980612032107081904187312180))).map Grid.toRows)
private def box17503_4_gram362_run0 : Option (Grid 11) := box17503_4_gram362_run0Rows.map Grid.ofRows
private theorem box17503_4_gram362_run0_eq : (box17503_4_gram361_left.bind (run row17503Orientation.signs 8 0xa980908191a4a980612032107081904187312180)) = box17503_4_gram362_run0 := by decide +kernel

private def box17503_4_gram362_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram362_run0.bind (run row17503Orientation.signs 2 0xa9809081))).map Grid.toRows)
private def box17503_4_gram362_run8 : Option (Grid 11) := box17503_4_gram362_run8Rows.map Grid.ofRows
private theorem box17503_4_gram362_run8_eq : (box17503_4_gram362_run0.bind (run row17503Orientation.signs 2 0xa9809081)) = box17503_4_gram362_run8 := by decide +kernel

private theorem box17503_4_gram362_run : box17503_4_gram361_left.bind (run row17503Orientation.signs 10 0xa980908191a4a980612032107081904187312180) = box17503_4_gram362_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa980908191a4a980612032107081904187312180 box17503_4_gram362_run0_eq (box17503_4_gram362_run8_eq)

private def box17503_4_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram362_run8 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram362_left : Option (Grid 11) := box17503_4_gram362_leftRows.map Grid.ofRows
private theorem box17503_4_gram362_left_eq : splitChild? row17503Orientation.signs box17503_4_gram362_run8 0 0 1 10 (170735203596235) false = box17503_4_gram362_left := by decide +kernel

private def box17503_4_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram362_run8 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram362_right : Option (Grid 11) := box17503_4_gram362_rightRows.map Grid.ofRows
private theorem box17503_4_gram362_right_eq : splitChild? row17503Orientation.signs box17503_4_gram362_run8 0 0 1 10 (170735203596235) true = box17503_4_gram362_right := by decide +kernel

private def box17503_4_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram362_left.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431092a14081a071))).map Grid.toRows)
private def box17503_4_gram363_run0 : Option (Grid 11) := box17503_4_gram363_run0Rows.map Grid.ofRows
private theorem box17503_4_gram363_run0_eq : (box17503_4_gram362_left.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431092a14081a071)) = box17503_4_gram363_run0 := by decide +kernel

private def box17503_4_gram363_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram363_run0.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081843143104081))).map Grid.toRows)
private def box17503_4_gram363_run8 : Option (Grid 11) := box17503_4_gram363_run8Rows.map Grid.ofRows
private theorem box17503_4_gram363_run8_eq : (box17503_4_gram363_run0.bind (run row17503Orientation.signs 8 0x4081843143104081843143104081843143104081843143104081843143104081)) = box17503_4_gram363_run8 := by decide +kernel

private def box17503_4_gram363_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram363_run8.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431))).map Grid.toRows)
private def box17503_4_gram363_run16 : Option (Grid 11) := box17503_4_gram363_run16Rows.map Grid.ofRows
private theorem box17503_4_gram363_run16_eq : (box17503_4_gram363_run8.bind (run row17503Orientation.signs 8 0x40818431431040818431431040818431)) = box17503_4_gram363_run16 := by decide +kernel

private theorem box17503_4_gram363_run : box17503_4_gram362_left.bind (run row17503Orientation.signs 24 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431092a14081a071) = box17503_4_gram363_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431092a14081a071 box17503_4_gram363_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x4081843143104081843143104081843143104081843143104081843143104081 box17503_4_gram363_run8_eq (box17503_4_gram363_run16_eq))

private def box17503_4_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram363_run16 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram363_left : Option (Grid 11) := box17503_4_gram363_leftRows.map Grid.ofRows
private theorem box17503_4_gram363_left_eq : splitChild? row17503Orientation.signs box17503_4_gram363_run16 0 0 8 10 (-170735203596236) false = box17503_4_gram363_left := by decide +kernel

private def box17503_4_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram363_run16 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram363_right : Option (Grid 11) := box17503_4_gram363_rightRows.map Grid.ofRows
private theorem box17503_4_gram363_right_eq : splitChild? row17503Orientation.signs box17503_4_gram363_run16 0 0 8 10 (-170735203596236) true = box17503_4_gram363_right := by decide +kernel

private def box17503_4_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram363_left.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a04280619497814281408184a0421091a4408184a0a980))).map Grid.toRows)
private def box17503_4_gram364_run0 : Option (Grid 11) := box17503_4_gram364_run0Rows.map Grid.ofRows
private theorem box17503_4_gram364_run0_eq : (box17503_4_gram363_left.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a04280619497814281408184a0421091a4408184a0a980)) = box17503_4_gram364_run0 := by decide +kernel

private def box17503_4_gram364_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram364_run0.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a0428061949781))).map Grid.toRows)
private def box17503_4_gram364_run8 : Option (Grid 11) := box17503_4_gram364_run8Rows.map Grid.ofRows
private theorem box17503_4_gram364_run8_eq : (box17503_4_gram364_run0.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a0428061949781)) = box17503_4_gram364_run8 := by decide +kernel

private def box17503_4_gram364_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram364_run8.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420))).map Grid.toRows)
private def box17503_4_gram364_run16 : Option (Grid 11) := box17503_4_gram364_run16Rows.map Grid.ofRows
private theorem box17503_4_gram364_run16_eq : (box17503_4_gram364_run8.bind (run row17503Orientation.signs 8 0x629492646482928186714280824084204296619440818490648091806420429690626420)) = box17503_4_gram364_run16 := by decide +kernel

private def box17503_4_gram364_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram364_run16.bind (run row17503Orientation.signs 8 0x6294926464829281867142808240842042966194))).map Grid.toRows)
private def box17503_4_gram364_run24 : Option (Grid 11) := box17503_4_gram364_run24Rows.map Grid.ofRows
private theorem box17503_4_gram364_run24_eq : (box17503_4_gram364_run16.bind (run row17503Orientation.signs 8 0x6294926464829281867142808240842042966194)) = box17503_4_gram364_run24 := by decide +kernel

private def box17503_4_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram364_run24.bind (run row17503Orientation.signs 2 0x62949264))).map Grid.toRows)
private def box17503_4_gram364_run32 : Option (Grid 11) := box17503_4_gram364_run32Rows.map Grid.ofRows
private theorem box17503_4_gram364_run32_eq : (box17503_4_gram364_run24.bind (run row17503Orientation.signs 2 0x62949264)) = box17503_4_gram364_run32 := by decide +kernel

private theorem box17503_4_gram364_run : box17503_4_gram363_left.bind (run row17503Orientation.signs 34 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a04280619497814281408184a0421091a4408184a0a980) = box17503_4_gram364_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a04280619497814281408184a0421091a4408184a0a980 box17503_4_gram364_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a0428061949781 box17503_4_gram364_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x629492646482928186714280824084204296619440818490648091806420429690626420 box17503_4_gram364_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x6294926464829281867142808240842042966194 box17503_4_gram364_run24_eq (box17503_4_gram364_run32_eq))))

def box17503_4_gram364 : Tree 11 := .close 34 0x629492646482928186714280824084204296619440818490648091806420429690626420608440818671927184a04280619497814281408184a0421091a4408184a0a980
private theorem box17503_4_gram364_checked : box17503_4_gram364.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram363_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram364_run (by decide +kernel)

private def box17503_4_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram363_right.bind (run row17503Orientation.signs 8 0x4210408161948431431091a44081867184312180431082a5))).map Grid.toRows)
private def box17503_4_gram365_run0 : Option (Grid 11) := box17503_4_gram365_run0Rows.map Grid.ofRows
private theorem box17503_4_gram365_run0_eq : (box17503_4_gram363_right.bind (run row17503Orientation.signs 8 0x4210408161948431431091a44081867184312180431082a5)) = box17503_4_gram365_run0 := by decide +kernel

private def box17503_4_gram365_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram365_run0.bind (run row17503Orientation.signs 4 0x4210408161948431))).map Grid.toRows)
private def box17503_4_gram365_run8 : Option (Grid 11) := box17503_4_gram365_run8Rows.map Grid.ofRows
private theorem box17503_4_gram365_run8_eq : (box17503_4_gram365_run0.bind (run row17503Orientation.signs 4 0x4210408161948431)) = box17503_4_gram365_run8 := by decide +kernel

private theorem box17503_4_gram365_run : box17503_4_gram363_right.bind (run row17503Orientation.signs 12 0x4210408161948431431091a44081867184312180431082a5) = box17503_4_gram365_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x4210408161948431431091a44081867184312180431082a5 box17503_4_gram365_run0_eq (box17503_4_gram365_run8_eq)

private def box17503_4_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram365_run8 0 0 1 8 (22691790961628) false).map Grid.toRows)
private def box17503_4_gram365_left : Option (Grid 11) := box17503_4_gram365_leftRows.map Grid.ofRows
private theorem box17503_4_gram365_left_eq : splitChild? row17503Orientation.signs box17503_4_gram365_run8 0 0 1 8 (22691790961628) false = box17503_4_gram365_left := by decide +kernel

private def box17503_4_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram365_run8 0 0 1 8 (22691790961628) true).map Grid.toRows)
private def box17503_4_gram365_right : Option (Grid 11) := box17503_4_gram365_rightRows.map Grid.ofRows
private theorem box17503_4_gram365_right_eq : splitChild? row17503Orientation.signs box17503_4_gram365_run8 0 0 1 8 (22691790961628) true = box17503_4_gram365_right := by decide +kernel

private def box17503_4_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram365_left.bind (run row17503Orientation.signs 8 0xa84184204296648192814281408186718041873184312180))).map Grid.toRows)
private def box17503_4_gram366_run0 : Option (Grid 11) := box17503_4_gram366_run0Rows.map Grid.ofRows
private theorem box17503_4_gram366_run0_eq : (box17503_4_gram365_left.bind (run row17503Orientation.signs 8 0xa84184204296648192814281408186718041873184312180)) = box17503_4_gram366_run0 := by decide +kernel

private def box17503_4_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram366_run0.bind (run row17503Orientation.signs 4 0xa841842042966481))).map Grid.toRows)
private def box17503_4_gram366_run8 : Option (Grid 11) := box17503_4_gram366_run8Rows.map Grid.ofRows
private theorem box17503_4_gram366_run8_eq : (box17503_4_gram366_run0.bind (run row17503Orientation.signs 4 0xa841842042966481)) = box17503_4_gram366_run8 := by decide +kernel

private theorem box17503_4_gram366_run : box17503_4_gram365_left.bind (run row17503Orientation.signs 12 0xa84184204296648192814281408186718041873184312180) = box17503_4_gram366_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa84184204296648192814281408186718041873184312180 box17503_4_gram366_run0_eq (box17503_4_gram366_run8_eq)

def box17503_4_gram366 : Tree 11 := .close 12 0xa84184204296648192814281408186718041873184312180
private theorem box17503_4_gram366_checked : box17503_4_gram366.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram365_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram366_run (by decide +kernel)

private def box17503_4_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram365_right.bind (run row17503Orientation.signs 8 0x2176619472816480918021806120906292814081867182718490218061207296906292816081408180312180))).map Grid.toRows)
private def box17503_4_gram367_run0 : Option (Grid 11) := box17503_4_gram367_run0Rows.map Grid.ofRows
private theorem box17503_4_gram367_run0_eq : (box17503_4_gram365_right.bind (run row17503Orientation.signs 8 0x2176619472816480918021806120906292814081867182718490218061207296906292816081408180312180)) = box17503_4_gram367_run0 := by decide +kernel

private def box17503_4_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram367_run0.bind (run row17503Orientation.signs 8 0x21766194728164809180218061209062928140818671827184902180))).map Grid.toRows)
private def box17503_4_gram367_run8 : Option (Grid 11) := box17503_4_gram367_run8Rows.map Grid.ofRows
private theorem box17503_4_gram367_run8_eq : (box17503_4_gram367_run0.bind (run row17503Orientation.signs 8 0x21766194728164809180218061209062928140818671827184902180)) = box17503_4_gram367_run8 := by decide +kernel

private def box17503_4_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram367_run8.bind (run row17503Orientation.signs 6 0x217661947281648091802180))).map Grid.toRows)
private def box17503_4_gram367_run16 : Option (Grid 11) := box17503_4_gram367_run16Rows.map Grid.ofRows
private theorem box17503_4_gram367_run16_eq : (box17503_4_gram367_run8.bind (run row17503Orientation.signs 6 0x217661947281648091802180)) = box17503_4_gram367_run16 := by decide +kernel

private theorem box17503_4_gram367_run : box17503_4_gram365_right.bind (run row17503Orientation.signs 22 0x2176619472816480918021806120906292814081867182718490218061207296906292816081408180312180) = box17503_4_gram367_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x2176619472816480918021806120906292814081867182718490218061207296906292816081408180312180 box17503_4_gram367_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194728164809180218061209062928140818671827184902180 box17503_4_gram367_run8_eq (box17503_4_gram367_run16_eq))

def box17503_4_gram367 : Tree 11 := .close 22 0x2176619472816480918021806120906292814081867182718490218061207296906292816081408180312180
private theorem box17503_4_gram367_checked : box17503_4_gram367.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram365_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram367_run (by decide +kernel)

def box17503_4_gram365 : Tree 11 := .split 12 0x4210408161948431431091a44081867184312180431082a5 1 8 (22691790961628) box17503_4_gram366 box17503_4_gram367
private theorem box17503_4_gram365_checked : box17503_4_gram365.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram363_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram365_run box17503_4_gram365_left_eq box17503_4_gram365_right_eq box17503_4_gram366_checked box17503_4_gram367_checked

def box17503_4_gram363 : Tree 11 := .split 24 0x40818431431040818431431040818431431040818431431040818431431040818431431040818431431092a14081a071 8 10 (-170735203596236) box17503_4_gram364 box17503_4_gram365
private theorem box17503_4_gram363_checked : box17503_4_gram363.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram362_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram363_run box17503_4_gram363_left_eq box17503_4_gram363_right_eq box17503_4_gram364_checked box17503_4_gram365_checked

private def box17503_4_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram362_right.bind (run row17503Orientation.signs 8 0x53a8a3856194908140818431431053a891a440818431a9804310908191a44081a071a041a321))).map Grid.toRows)
private def box17503_4_gram368_run0 : Option (Grid 11) := box17503_4_gram368_run0Rows.map Grid.ofRows
private theorem box17503_4_gram368_run0_eq : (box17503_4_gram362_right.bind (run row17503Orientation.signs 8 0x53a8a3856194908140818431431053a891a440818431a9804310908191a44081a071a041a321)) = box17503_4_gram368_run0 := by decide +kernel

private def box17503_4_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram368_run0.bind (run row17503Orientation.signs 8 0x53a8a3856194908140818431431053a891a440818431))).map Grid.toRows)
private def box17503_4_gram368_run8 : Option (Grid 11) := box17503_4_gram368_run8Rows.map Grid.ofRows
private theorem box17503_4_gram368_run8_eq : (box17503_4_gram368_run0.bind (run row17503Orientation.signs 8 0x53a8a3856194908140818431431053a891a440818431)) = box17503_4_gram368_run8 := by decide +kernel

private def box17503_4_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram368_run8.bind (run row17503Orientation.signs 3 0x53a8a3856194))).map Grid.toRows)
private def box17503_4_gram368_run16 : Option (Grid 11) := box17503_4_gram368_run16Rows.map Grid.ofRows
private theorem box17503_4_gram368_run16_eq : (box17503_4_gram368_run8.bind (run row17503Orientation.signs 3 0x53a8a3856194)) = box17503_4_gram368_run16 := by decide +kernel

private theorem box17503_4_gram368_run : box17503_4_gram362_right.bind (run row17503Orientation.signs 19 0x53a8a3856194908140818431431053a891a440818431a9804310908191a44081a071a041a321) = box17503_4_gram368_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x53a8a3856194908140818431431053a891a440818431a9804310908191a44081a071a041a321 box17503_4_gram368_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x53a8a3856194908140818431431053a891a440818431 box17503_4_gram368_run8_eq (box17503_4_gram368_run16_eq))

private def box17503_4_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram368_run16 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram368_left : Option (Grid 11) := box17503_4_gram368_leftRows.map Grid.ofRows
private theorem box17503_4_gram368_left_eq : splitChild? row17503Orientation.signs box17503_4_gram368_run16 0 0 8 10 (-170735203596236) false = box17503_4_gram368_left := by decide +kernel

private def box17503_4_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram368_run16 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram368_right : Option (Grid 11) := box17503_4_gram368_rightRows.map Grid.ofRows
private theorem box17503_4_gram368_right_eq : splitChild? row17503Orientation.signs box17503_4_gram368_run16 0 0 8 10 (-170735203596236) true = box17503_4_gram368_right := by decide +kernel

private def box17503_4_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram368_left.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a891a8a38591a497814081867184a0a980))).map Grid.toRows)
private def box17503_4_gram369_run0 : Option (Grid 11) := box17503_4_gram369_run0Rows.map Grid.ofRows
private theorem box17503_4_gram369_run0_eq : (box17503_4_gram368_left.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a891a8a38591a497814081867184a0a980)) = box17503_4_gram369_run0 := by decide +kernel

private def box17503_4_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram369_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a8))).map Grid.toRows)
private def box17503_4_gram369_run8 : Option (Grid 11) := box17503_4_gram369_run8Rows.map Grid.ofRows
private theorem box17503_4_gram369_run8_eq : (box17503_4_gram369_run0.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a8)) = box17503_4_gram369_run8 := by decide +kernel

private def box17503_4_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram369_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a2534281))).map Grid.toRows)
private def box17503_4_gram369_run16 : Option (Grid 11) := box17503_4_gram369_run16Rows.map Grid.ofRows
private theorem box17503_4_gram369_run16_eq : (box17503_4_gram369_run8.bind (run row17503Orientation.signs 8 0x8642862142802180824084206420429682a561946084a2534281)) = box17503_4_gram369_run16 := by decide +kernel

private def box17503_4_gram369_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram369_run16.bind (run row17503Orientation.signs 5 0x86428621428021808240))).map Grid.toRows)
private def box17503_4_gram369_run24 : Option (Grid 11) := box17503_4_gram369_run24Rows.map Grid.ofRows
private theorem box17503_4_gram369_run24_eq : (box17503_4_gram369_run16.bind (run row17503Orientation.signs 5 0x86428621428021808240)) = box17503_4_gram369_run24 := by decide +kernel

private theorem box17503_4_gram369_run : box17503_4_gram368_left.bind (run row17503Orientation.signs 29 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a891a8a38591a497814081867184a0a980) = box17503_4_gram369_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a891a8a38591a497814081867184a0a980 box17503_4_gram369_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a8 box17503_4_gram369_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8642862142802180824084206420429682a561946084a2534281 box17503_4_gram369_run16_eq (box17503_4_gram369_run24_eq)))

def box17503_4_gram369 : Tree 11 := .close 29 0x8642862142802180824084206420429682a561946084a25342814081927184a06480421084a964a953a891a8a38591a497814081867184a0a980
private theorem box17503_4_gram369_checked : box17503_4_gram369.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram368_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram369_run (by decide +kernel)

private def box17503_4_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram368_right.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a25340818431431053a840818431a9804310))).map Grid.toRows)
private def box17503_4_gram370_run0 : Option (Grid 11) := box17503_4_gram370_run0Rows.map Grid.ofRows
private theorem box17503_4_gram370_run0_eq : (box17503_4_gram368_right.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a25340818431431053a840818431a9804310)) = box17503_4_gram370_run0 := by decide +kernel

private def box17503_4_gram370_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram370_run0.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a253))).map Grid.toRows)
private def box17503_4_gram370_run8 : Option (Grid 11) := box17503_4_gram370_run8Rows.map Grid.ofRows
private theorem box17503_4_gram370_run8_eq : (box17503_4_gram370_run0.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a253)) = box17503_4_gram370_run8 := by decide +kernel

private def box17503_4_gram370_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram370_run8.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431))).map Grid.toRows)
private def box17503_4_gram370_run16 : Option (Grid 11) := box17503_4_gram370_run16Rows.map Grid.ofRows
private theorem box17503_4_gram370_run16_eq : (box17503_4_gram370_run8.bind (run row17503Orientation.signs 8 0x8431431082a56194a253408184314310321053a842a140818431)) = box17503_4_gram370_run16 := by decide +kernel

private def box17503_4_gram370_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram370_run16.bind (run row17503Orientation.signs 5 0x8431431082a56194a253))).map Grid.toRows)
private def box17503_4_gram370_run24 : Option (Grid 11) := box17503_4_gram370_run24Rows.map Grid.ofRows
private theorem box17503_4_gram370_run24_eq : (box17503_4_gram370_run16.bind (run row17503Orientation.signs 5 0x8431431082a56194a253)) = box17503_4_gram370_run24 := by decide +kernel

private theorem box17503_4_gram370_run : box17503_4_gram368_right.bind (run row17503Orientation.signs 29 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a25340818431431053a840818431a9804310) = box17503_4_gram370_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a25340818431431053a840818431a9804310 box17503_4_gram370_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a253 box17503_4_gram370_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8431431082a56194a253408184314310321053a842a140818431 box17503_4_gram370_run16_eq (box17503_4_gram370_run24_eq)))

private def box17503_4_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram370_run24 0 0 1 8 (22691790961628) false).map Grid.toRows)
private def box17503_4_gram370_left : Option (Grid 11) := box17503_4_gram370_leftRows.map Grid.ofRows
private theorem box17503_4_gram370_left_eq : splitChild? row17503Orientation.signs box17503_4_gram370_run24 0 0 1 8 (22691790961628) false = box17503_4_gram370_left := by decide +kernel

private def box17503_4_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram370_run24 0 0 1 8 (22691790961628) true).map Grid.toRows)
private def box17503_4_gram370_right : Option (Grid 11) := box17503_4_gram370_rightRows.map Grid.ofRows
private theorem box17503_4_gram370_right_eq : splitChild? row17503Orientation.signs box17503_4_gram370_run24 0 0 1 8 (22691790961628) true = box17503_4_gram370_right := by decide +kernel

private def box17503_4_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram370_left.bind (run row17503Orientation.signs 7 0x8421429664819281867187318431))).map Grid.toRows)
private def box17503_4_gram371_run0 : Option (Grid 11) := box17503_4_gram371_run0Rows.map Grid.ofRows
private theorem box17503_4_gram371_run0_eq : (box17503_4_gram370_left.bind (run row17503Orientation.signs 7 0x8421429664819281867187318431)) = box17503_4_gram371_run0 := by decide +kernel

private theorem box17503_4_gram371_run : box17503_4_gram370_left.bind (run row17503Orientation.signs 7 0x8421429664819281867187318431) = box17503_4_gram371_run0 :=
  box17503_4_gram371_run0_eq

def box17503_4_gram371 : Tree 11 := .close 7 0x8421429664819281867187318431
private theorem box17503_4_gram371_checked : box17503_4_gram371.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram370_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram371_run (by decide +kernel)

private def box17503_4_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram370_right.bind (run row17503Orientation.signs 8 0x2176619472816480918021806420906284a192814281608140818671803121806120))).map Grid.toRows)
private def box17503_4_gram372_run0 : Option (Grid 11) := box17503_4_gram372_run0Rows.map Grid.ofRows
private theorem box17503_4_gram372_run0_eq : (box17503_4_gram370_right.bind (run row17503Orientation.signs 8 0x2176619472816480918021806420906284a192814281608140818671803121806120)) = box17503_4_gram372_run0 := by decide +kernel

private def box17503_4_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram372_run0.bind (run row17503Orientation.signs 8 0x2176619472816480918021806420906284a1))).map Grid.toRows)
private def box17503_4_gram372_run8 : Option (Grid 11) := box17503_4_gram372_run8Rows.map Grid.ofRows
private theorem box17503_4_gram372_run8_eq : (box17503_4_gram372_run0.bind (run row17503Orientation.signs 8 0x2176619472816480918021806420906284a1)) = box17503_4_gram372_run8 := by decide +kernel

private def box17503_4_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram372_run8.bind (run row17503Orientation.signs 1 0x2176))).map Grid.toRows)
private def box17503_4_gram372_run16 : Option (Grid 11) := box17503_4_gram372_run16Rows.map Grid.ofRows
private theorem box17503_4_gram372_run16_eq : (box17503_4_gram372_run8.bind (run row17503Orientation.signs 1 0x2176)) = box17503_4_gram372_run16 := by decide +kernel

private theorem box17503_4_gram372_run : box17503_4_gram370_right.bind (run row17503Orientation.signs 17 0x2176619472816480918021806420906284a192814281608140818671803121806120) = box17503_4_gram372_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x2176619472816480918021806420906284a192814281608140818671803121806120 box17503_4_gram372_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x2176619472816480918021806420906284a1 box17503_4_gram372_run8_eq (box17503_4_gram372_run16_eq))

def box17503_4_gram372 : Tree 11 := .close 17 0x2176619472816480918021806420906284a192814281608140818671803121806120
private theorem box17503_4_gram372_checked : box17503_4_gram372.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram370_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram372_run (by decide +kernel)

def box17503_4_gram370 : Tree 11 := .split 29 0x8431431082a56194a253408184314310321053a842a140818431a32142a02180431082a5a38591a4a25340818431431053a840818431a9804310 1 8 (22691790961628) box17503_4_gram371 box17503_4_gram372
private theorem box17503_4_gram370_checked : box17503_4_gram370.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram368_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram370_run box17503_4_gram370_left_eq box17503_4_gram370_right_eq box17503_4_gram371_checked box17503_4_gram372_checked

def box17503_4_gram368 : Tree 11 := .split 19 0x53a8a3856194908140818431431053a891a440818431a9804310908191a44081a071a041a321 8 10 (-170735203596236) box17503_4_gram369 box17503_4_gram370
private theorem box17503_4_gram368_checked : box17503_4_gram368.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram362_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram368_run box17503_4_gram368_left_eq box17503_4_gram368_right_eq box17503_4_gram369_checked box17503_4_gram370_checked

def box17503_4_gram362 : Tree 11 := .split 10 0xa980908191a4a980612032107081904187312180 1 10 (170735203596235) box17503_4_gram363 box17503_4_gram368
private theorem box17503_4_gram362_checked : box17503_4_gram362.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram361_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram362_run box17503_4_gram362_left_eq box17503_4_gram362_right_eq box17503_4_gram363_checked box17503_4_gram368_checked

private def box17503_4_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram361_right.bind (run row17503Orientation.signs 3 0x612021808031))).map Grid.toRows)
private def box17503_4_gram373_run0 : Option (Grid 11) := box17503_4_gram373_run0Rows.map Grid.ofRows
private theorem box17503_4_gram373_run0_eq : (box17503_4_gram361_right.bind (run row17503Orientation.signs 3 0x612021808031)) = box17503_4_gram373_run0 := by decide +kernel

private theorem box17503_4_gram373_run : box17503_4_gram361_right.bind (run row17503Orientation.signs 3 0x612021808031) = box17503_4_gram373_run0 :=
  box17503_4_gram373_run0_eq

private def box17503_4_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram373_run0 0 0 1 10 (170735203596235) false).map Grid.toRows)
private def box17503_4_gram373_left : Option (Grid 11) := box17503_4_gram373_leftRows.map Grid.ofRows
private theorem box17503_4_gram373_left_eq : splitChild? row17503Orientation.signs box17503_4_gram373_run0 0 0 1 10 (170735203596235) false = box17503_4_gram373_left := by decide +kernel

private def box17503_4_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram373_run0 0 0 1 10 (170735203596235) true).map Grid.toRows)
private def box17503_4_gram373_right : Option (Grid 11) := box17503_4_gram373_rightRows.map Grid.ofRows
private theorem box17503_4_gram373_right_eq : splitChild? row17503Orientation.signs box17503_4_gram373_run0 0 0 1 10 (170735203596235) true = box17503_4_gram373_right := by decide +kernel

private def box17503_4_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram373_left.bind (run row17503Orientation.signs 6 0x91a4a98090414210408184a1))).map Grid.toRows)
private def box17503_4_gram374_run0 : Option (Grid 11) := box17503_4_gram374_run0Rows.map Grid.ofRows
private theorem box17503_4_gram374_run0_eq : (box17503_4_gram373_left.bind (run row17503Orientation.signs 6 0x91a4a98090414210408184a1)) = box17503_4_gram374_run0 := by decide +kernel

private theorem box17503_4_gram374_run : box17503_4_gram373_left.bind (run row17503Orientation.signs 6 0x91a4a98090414210408184a1) = box17503_4_gram374_run0 :=
  box17503_4_gram374_run0_eq

private def box17503_4_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram374_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram374_left : Option (Grid 11) := box17503_4_gram374_leftRows.map Grid.ofRows
private theorem box17503_4_gram374_left_eq : splitChild? row17503Orientation.signs box17503_4_gram374_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram374_left := by decide +kernel

private def box17503_4_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram374_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram374_right : Option (Grid 11) := box17503_4_gram374_rightRows.map Grid.ofRows
private theorem box17503_4_gram374_right_eq : splitChild? row17503Orientation.signs box17503_4_gram374_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram374_right := by decide +kernel

private def box17503_4_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram374_left.bind (run row17503Orientation.signs 8 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a09842819081408191a891a487a184a1a981))).map Grid.toRows)
private def box17503_4_gram375_run0 : Option (Grid 11) := box17503_4_gram375_run0Rows.map Grid.ofRows
private theorem box17503_4_gram375_run0_eq : (box17503_4_gram374_left.bind (run row17503Orientation.signs 8 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a09842819081408191a891a487a184a1a981)) = box17503_4_gram375_run0 := by decide +kernel

private def box17503_4_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram375_run0.bind (run row17503Orientation.signs 8 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a098))).map Grid.toRows)
private def box17503_4_gram375_run8 : Option (Grid 11) := box17503_4_gram375_run8Rows.map Grid.ofRows
private theorem box17503_4_gram375_run8_eq : (box17503_4_gram375_run0.bind (run row17503Orientation.signs 8 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a098)) = box17503_4_gram375_run8 := by decide +kernel

private def box17503_4_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram375_run8.bind (run row17503Orientation.signs 8 0x8120219882a782a5a285917297629281728182717261218082407296))).map Grid.toRows)
private def box17503_4_gram375_run16 : Option (Grid 11) := box17503_4_gram375_run16Rows.map Grid.ofRows
private theorem box17503_4_gram375_run16_eq : (box17503_4_gram375_run8.bind (run row17503Orientation.signs 8 0x8120219882a782a5a285917297629281728182717261218082407296)) = box17503_4_gram375_run16 := by decide +kernel

private def box17503_4_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram375_run16.bind (run row17503Orientation.signs 6 0x8120219882a782a5a2859172))).map Grid.toRows)
private def box17503_4_gram375_run24 : Option (Grid 11) := box17503_4_gram375_run24Rows.map Grid.ofRows
private theorem box17503_4_gram375_run24_eq : (box17503_4_gram375_run16.bind (run row17503Orientation.signs 6 0x8120219882a782a5a2859172)) = box17503_4_gram375_run24 := by decide +kernel

private theorem box17503_4_gram375_run : box17503_4_gram374_left.bind (run row17503Orientation.signs 30 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a09842819081408191a891a487a184a1a981) = box17503_4_gram375_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a09842819081408191a891a487a184a1a981 box17503_4_gram375_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a098 box17503_4_gram375_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x8120219882a782a5a285917297629281728182717261218082407296 box17503_4_gram375_run16_eq (box17503_4_gram375_run24_eq)))

def box17503_4_gram375 : Tree 11 := .close 30 0x8120219882a782a5a2859172976292817281827172612180824072964296619484a964a991a492a1a980a09842819081408191a891a487a184a1a981
private theorem box17503_4_gram375_checked : box17503_4_gram375.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram374_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram375_run (by decide +kernel)

private def box17503_4_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram374_right.bind (run row17503Orientation.signs 4 0x321082a5a385a285))).map Grid.toRows)
private def box17503_4_gram376_run0 : Option (Grid 11) := box17503_4_gram376_run0Rows.map Grid.ofRows
private theorem box17503_4_gram376_run0_eq : (box17503_4_gram374_right.bind (run row17503Orientation.signs 4 0x321082a5a385a285)) = box17503_4_gram376_run0 := by decide +kernel

private theorem box17503_4_gram376_run : box17503_4_gram374_right.bind (run row17503Orientation.signs 4 0x321082a5a385a285) = box17503_4_gram376_run0 :=
  box17503_4_gram376_run0_eq

private def box17503_4_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram376_run0 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram376_left : Option (Grid 11) := box17503_4_gram376_leftRows.map Grid.ofRows
private theorem box17503_4_gram376_left_eq : splitChild? row17503Orientation.signs box17503_4_gram376_run0 0 0 1 8 (72313296189828) false = box17503_4_gram376_left := by decide +kernel

private def box17503_4_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram376_run0 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram376_right : Option (Grid 11) := box17503_4_gram376_rightRows.map Grid.ofRows
private theorem box17503_4_gram376_right_eq : splitChild? row17503Orientation.signs box17503_4_gram376_run0 0 0 1 8 (72313296189828) true = box17503_4_gram376_right := by decide +kernel

private def box17503_4_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram376_left.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1938192819081708140818031a3212180))).map Grid.toRows)
private def box17503_4_gram377_run0 : Option (Grid 11) := box17503_4_gram377_run0Rows.map Grid.ofRows
private theorem box17503_4_gram377_run0_eq : (box17503_4_gram376_left.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1938192819081708140818031a3212180)) = box17503_4_gram377_run0 := by decide +kernel

private def box17503_4_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run0.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1))).map Grid.toRows)
private def box17503_4_gram377_run8 : Option (Grid 11) := box17503_4_gram377_run8Rows.map Grid.ofRows
private theorem box17503_4_gram377_run8_eq : (box17503_4_gram377_run0.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1)) = box17503_4_gram377_run8 := by decide +kernel

private def box17503_4_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run8.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a980))).map Grid.toRows)
private def box17503_4_gram377_run16 : Option (Grid 11) := box17503_4_gram377_run16Rows.map Grid.ofRows
private theorem box17503_4_gram377_run16_eq : (box17503_4_gram377_run8.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a980)) = box17503_4_gram377_run16 := by decide +kernel

private def box17503_4_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run16.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a3))).map Grid.toRows)
private def box17503_4_gram377_run24 : Option (Grid 11) := box17503_4_gram377_run24Rows.map Grid.ofRows
private theorem box17503_4_gram377_run24_eq : (box17503_4_gram377_run16.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a3)) = box17503_4_gram377_run24 := by decide +kernel

private def box17503_4_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run24.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a285619491729762905292817281))).map Grid.toRows)
private def box17503_4_gram377_run32 : Option (Grid 11) := box17503_4_gram377_run32Rows.map Grid.ofRows
private theorem box17503_4_gram377_run32_eq : (box17503_4_gram377_run24.bind (run row17503Orientation.signs 8 0x816282919281867182717261872191802180824061207296429682a5a285619491729762905292817281)) = box17503_4_gram377_run32 := by decide +kernel

private def box17503_4_gram377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run32.bind (run row17503Orientation.signs 8 0x8162829192818671827172618721918021808240612072964296))).map Grid.toRows)
private def box17503_4_gram377_run40 : Option (Grid 11) := box17503_4_gram377_run40Rows.map Grid.ofRows
private theorem box17503_4_gram377_run40_eq : (box17503_4_gram377_run32.bind (run row17503Orientation.signs 8 0x8162829192818671827172618721918021808240612072964296)) = box17503_4_gram377_run40 := by decide +kernel

private def box17503_4_gram377_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram377_run40.bind (run row17503Orientation.signs 5 0x81628291928186718271))).map Grid.toRows)
private def box17503_4_gram377_run48 : Option (Grid 11) := box17503_4_gram377_run48Rows.map Grid.ofRows
private theorem box17503_4_gram377_run48_eq : (box17503_4_gram377_run40.bind (run row17503Orientation.signs 5 0x81628291928186718271)) = box17503_4_gram377_run48 := by decide +kernel

private theorem box17503_4_gram377_run : box17503_4_gram376_left.bind (run row17503Orientation.signs 53 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1938192819081708140818031a3212180) = box17503_4_gram377_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1938192819081708140818031a3212180 box17503_4_gram377_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1 box17503_4_gram377_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a980 box17503_4_gram377_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a3 box17503_4_gram377_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x816282919281867182717261872191802180824061207296429682a5a285619491729762905292817281 box17503_4_gram377_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x8162829192818671827172618721918021808240612072964296 box17503_4_gram377_run40_eq (box17503_4_gram377_run48_eq))))))

def box17503_4_gram377 : Tree 11 := .close 53 0x816282919281867182717261872191802180824061207296429682a5a28561949172976290529281728182712180642050a8729682a591a495a35073a253928140818271a041a321a98042802180321075a853a8729684a142a1938192819081708140818031a3212180
private theorem box17503_4_gram377_checked : box17503_4_gram377.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram376_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram377_run (by decide +kernel)

private def box17503_4_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram376_right.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321a980218082a5a285a081908182318031))).map Grid.toRows)
private def box17503_4_gram378_run0 : Option (Grid 11) := box17503_4_gram378_run0Rows.map Grid.ofRows
private theorem box17503_4_gram378_run0_eq : (box17503_4_gram376_right.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321a980218082a5a285a081908182318031)) = box17503_4_gram378_run0 := by decide +kernel

private def box17503_4_gram378_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram378_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321))).map Grid.toRows)
private def box17503_4_gram378_run8 : Option (Grid 11) := box17503_4_gram378_run8Rows.map Grid.ofRows
private theorem box17503_4_gram378_run8_eq : (box17503_4_gram378_run0.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321)) = box17503_4_gram378_run8 := by decide +kernel

private def box17503_4_gram378_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram378_run8.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a9418231))).map Grid.toRows)
private def box17503_4_gram378_run16 : Option (Grid 11) := box17503_4_gram378_run16Rows.map Grid.ofRows
private theorem box17503_4_gram378_run16_eq : (box17503_4_gram378_run8.bind (run row17503Orientation.signs 8 0x93212130321032a921a9a28591a29381a9418231)) = box17503_4_gram378_run16 := by decide +kernel

private def box17503_4_gram378_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram378_run16.bind (run row17503Orientation.signs 2 0x93212130))).map Grid.toRows)
private def box17503_4_gram378_run24 : Option (Grid 11) := box17503_4_gram378_run24Rows.map Grid.ofRows
private theorem box17503_4_gram378_run24_eq : (box17503_4_gram378_run16.bind (run row17503Orientation.signs 2 0x93212130)) = box17503_4_gram378_run24 := by decide +kernel

private theorem box17503_4_gram378_run : box17503_4_gram376_right.bind (run row17503Orientation.signs 26 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321a980218082a5a285a081908182318031) = box17503_4_gram378_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321a980218082a5a285a081908182318031 box17503_4_gram378_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321 box17503_4_gram378_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93212130321032a921a9a28591a29381a9418231 box17503_4_gram378_run16_eq (box17503_4_gram378_run24_eq)))

def box17503_4_gram378 : Tree 11 := .close 26 0x93212130321032a921a9a28591a29381a94182312180321082a5a28591a491a28231a321a980218082a5a285a081908182318031
private theorem box17503_4_gram378_checked : box17503_4_gram378.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram376_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram378_run (by decide +kernel)

def box17503_4_gram376 : Tree 11 := .split 4 0x321082a5a385a285 1 8 (72313296189828) box17503_4_gram377 box17503_4_gram378
private theorem box17503_4_gram376_checked : box17503_4_gram376.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram374_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram376_run box17503_4_gram376_left_eq box17503_4_gram376_right_eq box17503_4_gram377_checked box17503_4_gram378_checked

def box17503_4_gram374 : Tree 11 := .split 6 0x91a4a98090414210408184a1 8 10 (-170735203596236) box17503_4_gram375 box17503_4_gram376
private theorem box17503_4_gram374_checked : box17503_4_gram374.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram373_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram374_run box17503_4_gram374_left_eq box17503_4_gram374_right_eq box17503_4_gram375_checked box17503_4_gram376_checked

private def box17503_4_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram373_right.bind (run row17503Orientation.signs 2 0x9041a041))).map Grid.toRows)
private def box17503_4_gram379_run0 : Option (Grid 11) := box17503_4_gram379_run0Rows.map Grid.ofRows
private theorem box17503_4_gram379_run0_eq : (box17503_4_gram373_right.bind (run row17503Orientation.signs 2 0x9041a041)) = box17503_4_gram379_run0 := by decide +kernel

private theorem box17503_4_gram379_run : box17503_4_gram373_right.bind (run row17503Orientation.signs 2 0x9041a041) = box17503_4_gram379_run0 :=
  box17503_4_gram379_run0_eq

private def box17503_4_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram379_run0 0 0 8 10 (-170735203596236) false).map Grid.toRows)
private def box17503_4_gram379_left : Option (Grid 11) := box17503_4_gram379_leftRows.map Grid.ofRows
private theorem box17503_4_gram379_left_eq : splitChild? row17503Orientation.signs box17503_4_gram379_run0 0 0 8 10 (-170735203596236) false = box17503_4_gram379_left := by decide +kernel

private def box17503_4_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram379_run0 0 0 8 10 (-170735203596236) true).map Grid.toRows)
private def box17503_4_gram379_right : Option (Grid 11) := box17503_4_gram379_rightRows.map Grid.ofRows
private theorem box17503_4_gram379_right_eq : splitChild? row17503Orientation.signs box17503_4_gram379_run0 0 0 8 10 (-170735203596236) true = box17503_4_gram379_right := by decide +kernel

private def box17503_4_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram379_left.bind (run row17503Orientation.signs 8 0x21766194729197817281648081a991a891a47183867387a184a1a981))).map Grid.toRows)
private def box17503_4_gram380_run0 : Option (Grid 11) := box17503_4_gram380_run0Rows.map Grid.ofRows
private theorem box17503_4_gram380_run0_eq : (box17503_4_gram379_left.bind (run row17503Orientation.signs 8 0x21766194729197817281648081a991a891a47183867387a184a1a981)) = box17503_4_gram380_run0 := by decide +kernel

private def box17503_4_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram380_run0.bind (run row17503Orientation.signs 6 0x217661947291978172816480))).map Grid.toRows)
private def box17503_4_gram380_run8 : Option (Grid 11) := box17503_4_gram380_run8Rows.map Grid.ofRows
private theorem box17503_4_gram380_run8_eq : (box17503_4_gram380_run0.bind (run row17503Orientation.signs 6 0x217661947291978172816480)) = box17503_4_gram380_run8 := by decide +kernel

private theorem box17503_4_gram380_run : box17503_4_gram379_left.bind (run row17503Orientation.signs 14 0x21766194729197817281648081a991a891a47183867387a184a1a981) = box17503_4_gram380_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21766194729197817281648081a991a891a47183867387a184a1a981 box17503_4_gram380_run0_eq (box17503_4_gram380_run8_eq)

def box17503_4_gram380 : Tree 11 := .close 14 0x21766194729197817281648081a991a891a47183867387a184a1a981
private theorem box17503_4_gram380_checked : box17503_4_gram380.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram379_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram380_run (by decide +kernel)

private def box17503_4_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram379_right.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a3859081a32175a853a891a890a891a4a980))).map Grid.toRows)
private def box17503_4_gram381_run0 : Option (Grid 11) := box17503_4_gram381_run0Rows.map Grid.ofRows
private theorem box17503_4_gram381_run0_eq : (box17503_4_gram379_right.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a3859081a32175a853a891a890a891a4a980)) = box17503_4_gram381_run0 := by decide +kernel

private def box17503_4_gram381_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram381_run0.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a385))).map Grid.toRows)
private def box17503_4_gram381_run8 : Option (Grid 11) := box17503_4_gram381_run8Rows.map Grid.ofRows
private theorem box17503_4_gram381_run8_eq : (box17503_4_gram381_run0.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a385)) = box17503_4_gram381_run8 := by decide +kernel

private def box17503_4_gram381_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram381_run8.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a8))).map Grid.toRows)
private def box17503_4_gram381_run16 : Option (Grid 11) := box17503_4_gram381_run16Rows.map Grid.ofRows
private theorem box17503_4_gram381_run16_eq : (box17503_4_gram381_run8.bind (run row17503Orientation.signs 8 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a8)) = box17503_4_gram381_run16 := by decide +kernel

private def box17503_4_gram381_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram381_run16.bind (run row17503Orientation.signs 6 0x7296321053a882a591a492a1))).map Grid.toRows)
private def box17503_4_gram381_run24 : Option (Grid 11) := box17503_4_gram381_run24Rows.map Grid.ofRows
private theorem box17503_4_gram381_run24_eq : (box17503_4_gram381_run16.bind (run row17503Orientation.signs 6 0x7296321053a882a591a492a1)) = box17503_4_gram381_run24 := by decide +kernel

private theorem box17503_4_gram381_run : box17503_4_gram379_right.bind (run row17503Orientation.signs 30 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a3859081a32175a853a891a890a891a4a980) = box17503_4_gram381_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a3859081a32175a853a891a890a891a4a980 box17503_4_gram381_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a385 box17503_4_gram381_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a8 box17503_4_gram381_run16_eq (box17503_4_gram381_run24_eq)))

private def box17503_4_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram381_run24 0 0 1 8 (72313296189828) false).map Grid.toRows)
private def box17503_4_gram381_left : Option (Grid 11) := box17503_4_gram381_leftRows.map Grid.ofRows
private theorem box17503_4_gram381_left_eq : splitChild? row17503Orientation.signs box17503_4_gram381_run24 0 0 1 8 (72313296189828) false = box17503_4_gram381_left := by decide +kernel

private def box17503_4_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram381_run24 0 0 1 8 (72313296189828) true).map Grid.toRows)
private def box17503_4_gram381_right : Option (Grid 11) := box17503_4_gram381_rightRows.map Grid.ofRows
private theorem box17503_4_gram381_right_eq : splitChild? row17503Orientation.signs box17503_4_gram381_run24 0 0 1 8 (72313296189828) true = box17503_4_gram381_right := by decide +kernel

private def box17503_4_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram381_left.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1938192819081708182718031a3212180))).map Grid.toRows)
private def box17503_4_gram382_run0 : Option (Grid 11) := box17503_4_gram382_run0Rows.map Grid.ofRows
private theorem box17503_4_gram382_run0_eq : (box17503_4_gram381_left.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1938192819081708182718031a3212180)) = box17503_4_gram382_run0 := by decide +kernel

private def box17503_4_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram382_run0.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1))).map Grid.toRows)
private def box17503_4_gram382_run8 : Option (Grid 11) := box17503_4_gram382_run8Rows.map Grid.ofRows
private theorem box17503_4_gram382_run8_eq : (box17503_4_gram382_run0.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1)) = box17503_4_gram382_run8 := by decide +kernel

private def box17503_4_gram382_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram382_run8.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098))).map Grid.toRows)
private def box17503_4_gram382_run16 : Option (Grid 11) := box17503_4_gram382_run16Rows.map Grid.ofRows
private theorem box17503_4_gram382_run16_eq : (box17503_4_gram382_run8.bind (run row17503Orientation.signs 8 0x876187218690829021808620729661946084869290528291928140818271218050a8a098)) = box17503_4_gram382_run16 := by decide +kernel

private def box17503_4_gram382_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram382_run16.bind (run row17503Orientation.signs 8 0x8761872186908290218086207296619460848692))).map Grid.toRows)
private def box17503_4_gram382_run24 : Option (Grid 11) := box17503_4_gram382_run24Rows.map Grid.ofRows
private theorem box17503_4_gram382_run24_eq : (box17503_4_gram382_run16.bind (run row17503Orientation.signs 8 0x8761872186908290218086207296619460848692)) = box17503_4_gram382_run24 := by decide +kernel

private def box17503_4_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram382_run24.bind (run row17503Orientation.signs 2 0x87618721))).map Grid.toRows)
private def box17503_4_gram382_run32 : Option (Grid 11) := box17503_4_gram382_run32Rows.map Grid.ofRows
private theorem box17503_4_gram382_run32_eq : (box17503_4_gram382_run24.bind (run row17503Orientation.signs 2 0x87618721)) = box17503_4_gram382_run32 := by decide +kernel

private theorem box17503_4_gram382_run : box17503_4_gram381_left.bind (run row17503Orientation.signs 34 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1938192819081708182718031a3212180) = box17503_4_gram382_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1938192819081708182718031a3212180 box17503_4_gram382_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1 box17503_4_gram382_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x876187218690829021808620729661946084869290528291928140818271218050a8a098 box17503_4_gram382_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x8761872186908290218086207296619460848692 box17503_4_gram382_run24_eq (box17503_4_gram382_run32_eq))))

def box17503_4_gram382 : Tree 11 := .close 34 0x876187218690829021808620729661946084869290528291928140818271218050a8a098729682a595a382a35073a25391a284a1938192819081708182718031a3212180
private theorem box17503_4_gram382_checked : box17503_4_gram382.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram381_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram382_run (by decide +kernel)

private def box17503_4_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram381_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a991a4a25391a2a98193813281))).map Grid.toRows)
private def box17503_4_gram383_run0 : Option (Grid 11) := box17503_4_gram383_run0Rows.map Grid.ofRows
private theorem box17503_4_gram383_run0_eq : (box17503_4_gram381_right.bind (run row17503Orientation.signs 8 0x8291923182312130321032a921a991a4a25391a2a98193813281)) = box17503_4_gram383_run0 := by decide +kernel

private def box17503_4_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram383_run0.bind (run row17503Orientation.signs 5 0x82919231823121303210))).map Grid.toRows)
private def box17503_4_gram383_run8 : Option (Grid 11) := box17503_4_gram383_run8Rows.map Grid.ofRows
private theorem box17503_4_gram383_run8_eq : (box17503_4_gram383_run0.bind (run row17503Orientation.signs 5 0x82919231823121303210)) = box17503_4_gram383_run8 := by decide +kernel

private theorem box17503_4_gram383_run : box17503_4_gram381_right.bind (run row17503Orientation.signs 13 0x8291923182312130321032a921a991a4a25391a2a98193813281) = box17503_4_gram383_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8291923182312130321032a921a991a4a25391a2a98193813281 box17503_4_gram383_run0_eq (box17503_4_gram383_run8_eq)

def box17503_4_gram383 : Tree 11 := .close 13 0x8291923182312130321032a921a991a4a25391a2a98193813281
private theorem box17503_4_gram383_checked : box17503_4_gram383.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram381_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram383_run (by decide +kernel)

def box17503_4_gram381 : Tree 11 := .split 30 0x7296321053a882a591a492a1a980a25391a29081a031a321218053a882a5a38591a4a253a980321053a8a3859081a32175a853a891a890a891a4a980 1 8 (72313296189828) box17503_4_gram382 box17503_4_gram383
private theorem box17503_4_gram381_checked : box17503_4_gram381.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram379_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram381_run box17503_4_gram381_left_eq box17503_4_gram381_right_eq box17503_4_gram382_checked box17503_4_gram383_checked

def box17503_4_gram379 : Tree 11 := .split 2 0x9041a041 8 10 (-170735203596236) box17503_4_gram380 box17503_4_gram381
private theorem box17503_4_gram379_checked : box17503_4_gram379.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram373_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram379_run box17503_4_gram379_left_eq box17503_4_gram379_right_eq box17503_4_gram380_checked box17503_4_gram381_checked

def box17503_4_gram373 : Tree 11 := .split 3 0x612021808031 1 10 (170735203596235) box17503_4_gram374 box17503_4_gram379
private theorem box17503_4_gram373_checked : box17503_4_gram373.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram361_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram373_run box17503_4_gram373_left_eq box17503_4_gram373_right_eq box17503_4_gram374_checked box17503_4_gram379_checked

def box17503_4_gram361 : Tree 11 := .split 13 0x82a5a28591a4a98082a5a2859041408184a582a5a28591a4a983 1 8 (47502543575728) box17503_4_gram362 box17503_4_gram373
theorem box17503_4_gram361_checked : box17503_4_gram361.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram360_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram361_run box17503_4_gram361_left_eq box17503_4_gram361_right_eq box17503_4_gram362_checked box17503_4_gram373_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
