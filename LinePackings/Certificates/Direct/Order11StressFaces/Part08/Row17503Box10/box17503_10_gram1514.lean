module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1513_left.bind (run row17503Orientation.signs 5 0x84a554a151a8a083a381))).map Grid.toRows)
private def box17503_10_gram1514_run0 : Option (Grid 11) := box17503_10_gram1514_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1514_run0_eq : (box17503_10_gram1513_left.bind (run row17503Orientation.signs 5 0x84a554a151a8a083a381)) = box17503_10_gram1514_run0 := by decide +kernel

private theorem box17503_10_gram1514_run : box17503_10_gram1513_left.bind (run row17503Orientation.signs 5 0x84a554a151a8a083a381) = box17503_10_gram1514_run0 :=
  box17503_10_gram1514_run0_eq

private def box17503_10_gram1514_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1514_run0 0 0 1 8 (174642295447019) false).map Grid.toRows)
private def box17503_10_gram1514_left : Option (Grid 11) := box17503_10_gram1514_leftRows.map Grid.ofRows
private theorem box17503_10_gram1514_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1514_run0 0 0 1 8 (174642295447019) false = box17503_10_gram1514_left := by decide +kernel

private def box17503_10_gram1514_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1514_run0 0 0 1 8 (174642295447019) true).map Grid.toRows)
private def box17503_10_gram1514_right : Option (Grid 11) := box17503_10_gram1514_rightRows.map Grid.ofRows
private theorem box17503_10_gram1514_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1514_run0 0 0 1 8 (174642295447019) true = box17503_10_gram1514_right := by decide +kernel

private def box17503_10_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1514_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031))).map Grid.toRows)
private def box17503_10_gram1515_run0 : Option (Grid 11) := box17503_10_gram1515_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1515_run0_eq : (box17503_10_gram1514_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031)) = box17503_10_gram1515_run0 := by decide +kernel

private theorem box17503_10_gram1515_run : box17503_10_gram1514_left.bind (run row17503Orientation.signs 5 0x9381918484a1a0818031) = box17503_10_gram1515_run0 :=
  box17503_10_gram1515_run0_eq

private def box17503_10_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1515_run0 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1515_left : Option (Grid 11) := box17503_10_gram1515_leftRows.map Grid.ofRows
private theorem box17503_10_gram1515_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1515_run0 0 0 8 10 (-11066392646451) false = box17503_10_gram1515_left := by decide +kernel

private def box17503_10_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1515_run0 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1515_right : Option (Grid 11) := box17503_10_gram1515_rightRows.map Grid.ofRows
private theorem box17503_10_gram1515_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1515_run0 0 0 8 10 (-11066392646451) true = box17503_10_gram1515_right := by decide +kernel

private def box17503_10_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1515_left.bind (run row17503Orientation.signs 2 0x87a3a381))).map Grid.toRows)
private def box17503_10_gram1516_run0 : Option (Grid 11) := box17503_10_gram1516_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1516_run0_eq : (box17503_10_gram1515_left.bind (run row17503Orientation.signs 2 0x87a3a381)) = box17503_10_gram1516_run0 := by decide +kernel

private theorem box17503_10_gram1516_run : box17503_10_gram1515_left.bind (run row17503Orientation.signs 2 0x87a3a381) = box17503_10_gram1516_run0 :=
  box17503_10_gram1516_run0_eq

private def box17503_10_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1516_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1516_left : Option (Grid 11) := box17503_10_gram1516_leftRows.map Grid.ofRows
private theorem box17503_10_gram1516_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1516_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1516_left := by decide +kernel

private def box17503_10_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1516_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1516_right : Option (Grid 11) := box17503_10_gram1516_rightRows.map Grid.ofRows
private theorem box17503_10_gram1516_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1516_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1516_right := by decide +kernel

private def box17503_10_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1516_left.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a08791849183718370838173807387a184a1))).map Grid.toRows)
private def box17503_10_gram1517_run0 : Option (Grid 11) := box17503_10_gram1517_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1517_run0_eq : (box17503_10_gram1516_left.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a08791849183718370838173807387a184a1)) = box17503_10_gram1517_run0 := by decide +kernel

private def box17503_10_gram1517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1517_run0.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a087))).map Grid.toRows)
private def box17503_10_gram1517_run8 : Option (Grid 11) := box17503_10_gram1517_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1517_run8_eq : (box17503_10_gram1517_run0.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a087)) = box17503_10_gram1517_run8 := by decide +kernel

private def box17503_10_gram1517_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1517_run8.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0))).map Grid.toRows)
private def box17503_10_gram1517_run16 : Option (Grid 11) := box17503_10_gram1517_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1517_run16_eq : (box17503_10_gram1517_run8.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0)) = box17503_10_gram1517_run16 := by decide +kernel

private def box17503_10_gram1517_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1517_run16.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081))).map Grid.toRows)
private def box17503_10_gram1517_run24 : Option (Grid 11) := box17503_10_gram1517_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1517_run24_eq : (box17503_10_gram1517_run16.bind (run row17503Orientation.signs 8 0x907690846073976284a192a140a1a9819781a0819081)) = box17503_10_gram1517_run24 := by decide +kernel

private def box17503_10_gram1517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1517_run24.bind (run row17503Orientation.signs 3 0x907690846073))).map Grid.toRows)
private def box17503_10_gram1517_run32 : Option (Grid 11) := box17503_10_gram1517_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1517_run32_eq : (box17503_10_gram1517_run24.bind (run row17503Orientation.signs 3 0x907690846073)) = box17503_10_gram1517_run32 := by decide +kernel

private theorem box17503_10_gram1517_run : box17503_10_gram1516_left.bind (run row17503Orientation.signs 35 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a08791849183718370838173807387a184a1) = box17503_10_gram1517_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a08791849183718370838173807387a184a1 box17503_10_gram1517_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a087 box17503_10_gram1517_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0 box17503_10_gram1517_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x907690846073976284a192a140a1a9819781a0819081 box17503_10_gram1517_run24_eq (box17503_10_gram1517_run32_eq))))

def box17503_10_gram1517 : Tree 11 := .close 35 0x907690846073976284a192a140a1a9819781a0819081a871a2517251a94187318031703121a0a250723075a851a850a86387a187a08791849183718370838173807387a184a1
private theorem box17503_10_gram1517_checked : box17503_10_gram1517.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1516_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1517_run (by decide +kernel)

private def box17503_10_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1516_right.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a871a851a870a8a08751a487a140a1a041))).map Grid.toRows)
private def box17503_10_gram1518_run0 : Option (Grid 11) := box17503_10_gram1518_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run0_eq : (box17503_10_gram1516_right.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a871a851a870a8a08751a487a140a1a041)) = box17503_10_gram1518_run0 := by decide +kernel

private def box17503_10_gram1518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1518_run0.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a8))).map Grid.toRows)
private def box17503_10_gram1518_run8 : Option (Grid 11) := box17503_10_gram1518_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run8_eq : (box17503_10_gram1518_run0.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a8)) = box17503_10_gram1518_run8 := by decide +kernel

private def box17503_10_gram1518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1518_run8.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a1))).map Grid.toRows)
private def box17503_10_gram1518_run16 : Option (Grid 11) := box17503_10_gram1518_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run16_eq : (box17503_10_gram1518_run8.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a1)) = box17503_10_gram1518_run16 := by decide +kernel

private def box17503_10_gram1518_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1518_run16.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a0))).map Grid.toRows)
private def box17503_10_gram1518_run24 : Option (Grid 11) := box17503_10_gram1518_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run24_eq : (box17503_10_gram1518_run16.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a0)) = box17503_10_gram1518_run24 := by decide +kernel

private def box17503_10_gram1518_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1518_run24.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721))).map Grid.toRows)
private def box17503_10_gram1518_run32 : Option (Grid 11) := box17503_10_gram1518_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run32_eq : (box17503_10_gram1518_run24.bind (run row17503Orientation.signs 8 0x976272917251923197212130321021977296927692319721)) = box17503_10_gram1518_run32 := by decide +kernel

private def box17503_10_gram1518_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1518_run32.bind (run row17503Orientation.signs 4 0x9762729172519231))).map Grid.toRows)
private def box17503_10_gram1518_run40 : Option (Grid 11) := box17503_10_gram1518_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1518_run40_eq : (box17503_10_gram1518_run32.bind (run row17503Orientation.signs 4 0x9762729172519231)) = box17503_10_gram1518_run40 := by decide +kernel

private theorem box17503_10_gram1518_run : box17503_10_gram1516_right.bind (run row17503Orientation.signs 44 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a871a851a870a8a08751a487a140a1a041) = box17503_10_gram1518_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a871a851a870a8a08751a487a140a1a041 box17503_10_gram1518_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a8 box17503_10_gram1518_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a1 box17503_10_gram1518_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a0 box17503_10_gram1518_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x976272917251923197212130321021977296927692319721 box17503_10_gram1518_run32_eq (box17503_10_gram1518_run40_eq)))))

def box17503_10_gram1518 : Tree 11 := .close 44 0x976272917251923197212130321021977296927692319721213093a89276328591849781938184a082a0723053a872859184a974918374a140a19781a3717451a251703184a075a871a851a870a8a08751a487a140a1a041
private theorem box17503_10_gram1518_checked : box17503_10_gram1518.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1516_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1518_run (by decide +kernel)

def box17503_10_gram1516 : Tree 11 := .split 2 0x87a3a381 1 10 (111268983051703) box17503_10_gram1517 box17503_10_gram1518
private theorem box17503_10_gram1516_checked : box17503_10_gram1516.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1515_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1516_run box17503_10_gram1516_left_eq box17503_10_gram1516_right_eq box17503_10_gram1517_checked box17503_10_gram1518_checked

private def box17503_10_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1515_right.bind (run row17503Orientation.signs 8 0x9321213032102197729692769781923132707230918371837083817387a19381725175a887a39183a385918484a1a381))).map Grid.toRows)
private def box17503_10_gram1519_run0 : Option (Grid 11) := box17503_10_gram1519_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1519_run0_eq : (box17503_10_gram1515_right.bind (run row17503Orientation.signs 8 0x9321213032102197729692769781923132707230918371837083817387a19381725175a887a39183a385918484a1a381)) = box17503_10_gram1519_run0 := by decide +kernel

private def box17503_10_gram1519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1519_run0.bind (run row17503Orientation.signs 8 0x9321213032102197729692769781923132707230918371837083817387a19381))).map Grid.toRows)
private def box17503_10_gram1519_run8 : Option (Grid 11) := box17503_10_gram1519_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1519_run8_eq : (box17503_10_gram1519_run0.bind (run row17503Orientation.signs 8 0x9321213032102197729692769781923132707230918371837083817387a19381)) = box17503_10_gram1519_run8 := by decide +kernel

private def box17503_10_gram1519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1519_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819231))).map Grid.toRows)
private def box17503_10_gram1519_run16 : Option (Grid 11) := box17503_10_gram1519_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1519_run16_eq : (box17503_10_gram1519_run8.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819231)) = box17503_10_gram1519_run16 := by decide +kernel

private theorem box17503_10_gram1519_run : box17503_10_gram1515_right.bind (run row17503Orientation.signs 24 0x9321213032102197729692769781923132707230918371837083817387a19381725175a887a39183a385918484a1a381) = box17503_10_gram1519_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x9321213032102197729692769781923132707230918371837083817387a19381725175a887a39183a385918484a1a381 box17503_10_gram1519_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x9321213032102197729692769781923132707230918371837083817387a19381 box17503_10_gram1519_run8_eq (box17503_10_gram1519_run16_eq))

def box17503_10_gram1519 : Tree 11 := .close 24 0x9321213032102197729692769781923132707230918371837083817387a19381725175a887a39183a385918484a1a381
private theorem box17503_10_gram1519_checked : box17503_10_gram1519.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1515_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1519_run (by decide +kernel)

def box17503_10_gram1515 : Tree 11 := .split 5 0x9381918484a1a0818031 8 10 (-11066392646451) box17503_10_gram1516 box17503_10_gram1519
private theorem box17503_10_gram1515_checked : box17503_10_gram1515.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1514_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1515_run box17503_10_gram1515_left_eq box17503_10_gram1515_right_eq box17503_10_gram1516_checked box17503_10_gram1519_checked

private def box17503_10_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1514_right.bind (run row17503Orientation.signs 8 0x9381438191849183a08384a1a38184318031))).map Grid.toRows)
private def box17503_10_gram1520_run0 : Option (Grid 11) := box17503_10_gram1520_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1520_run0_eq : (box17503_10_gram1514_right.bind (run row17503Orientation.signs 8 0x9381438191849183a08384a1a38184318031)) = box17503_10_gram1520_run0 := by decide +kernel

private def box17503_10_gram1520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1520_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_10_gram1520_run8 : Option (Grid 11) := box17503_10_gram1520_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1520_run8_eq : (box17503_10_gram1520_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_10_gram1520_run8 := by decide +kernel

private theorem box17503_10_gram1520_run : box17503_10_gram1514_right.bind (run row17503Orientation.signs 9 0x9381438191849183a08384a1a38184318031) = box17503_10_gram1520_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9381438191849183a08384a1a38184318031 box17503_10_gram1520_run0_eq (box17503_10_gram1520_run8_eq)

private def box17503_10_gram1520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1520_run8 0 0 8 10 (-11066392646451) false).map Grid.toRows)
private def box17503_10_gram1520_left : Option (Grid 11) := box17503_10_gram1520_leftRows.map Grid.ofRows
private theorem box17503_10_gram1520_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1520_run8 0 0 8 10 (-11066392646451) false = box17503_10_gram1520_left := by decide +kernel

private def box17503_10_gram1520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1520_run8 0 0 8 10 (-11066392646451) true).map Grid.toRows)
private def box17503_10_gram1520_right : Option (Grid 11) := box17503_10_gram1520_rightRows.map Grid.ofRows
private theorem box17503_10_gram1520_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1520_run8 0 0 8 10 (-11066392646451) true = box17503_10_gram1520_right := by decide +kernel

private def box17503_10_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1520_left.bind (run row17503Orientation.signs 2 0xa2859031))).map Grid.toRows)
private def box17503_10_gram1521_run0 : Option (Grid 11) := box17503_10_gram1521_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1521_run0_eq : (box17503_10_gram1520_left.bind (run row17503Orientation.signs 2 0xa2859031)) = box17503_10_gram1521_run0 := by decide +kernel

private theorem box17503_10_gram1521_run : box17503_10_gram1520_left.bind (run row17503Orientation.signs 2 0xa2859031) = box17503_10_gram1521_run0 :=
  box17503_10_gram1521_run0_eq

private def box17503_10_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1521_run0 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1521_left : Option (Grid 11) := box17503_10_gram1521_leftRows.map Grid.ofRows
private theorem box17503_10_gram1521_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1521_run0 0 0 1 10 (111268983051703) false = box17503_10_gram1521_left := by decide +kernel

private def box17503_10_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1521_run0 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1521_right : Option (Grid 11) := box17503_10_gram1521_rightRows.map Grid.ofRows
private theorem box17503_10_gram1521_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1521_run0 0 0 1 10 (111268983051703) true = box17503_10_gram1521_right := by decide +kernel

private def box17503_10_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839381a3879183708387a154a1938151a8918487a384a1a381))).map Grid.toRows)
private def box17503_10_gram1522_run0 : Option (Grid 11) := box17503_10_gram1522_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1522_run0_eq : (box17503_10_gram1521_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839381a3879183708387a154a1938151a8918487a384a1a381)) = box17503_10_gram1522_run0 := by decide +kernel

private def box17503_10_gram1522_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1522_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839381a38791837083))).map Grid.toRows)
private def box17503_10_gram1522_run8 : Option (Grid 11) := box17503_10_gram1522_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1522_run8_eq : (box17503_10_gram1522_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a94191839381a38791837083)) = box17503_10_gram1522_run8 := by decide +kernel

private def box17503_10_gram1522_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1522_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_10_gram1522_run16 : Option (Grid 11) := box17503_10_gram1522_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1522_run16_eq : (box17503_10_gram1522_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_10_gram1522_run16 := by decide +kernel

private theorem box17503_10_gram1522_run : box17503_10_gram1521_left.bind (run row17503Orientation.signs 18 0x93a8a941918393a8a94191839381a3879183708387a154a1938151a8918487a384a1a381) = box17503_10_gram1522_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a941918393a8a94191839381a3879183708387a154a1938151a8918487a384a1a381 box17503_10_gram1522_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a94191839381a38791837083 box17503_10_gram1522_run8_eq (box17503_10_gram1522_run16_eq))

private def box17503_10_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1522_run16 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1522_left : Option (Grid 11) := box17503_10_gram1522_leftRows.map Grid.ofRows
private theorem box17503_10_gram1522_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1522_run16 0 0 1 8 (186794272551659) false = box17503_10_gram1522_left := by decide +kernel

private def box17503_10_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1522_run16 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1522_right : Option (Grid 11) := box17503_10_gram1522_rightRows.map Grid.ofRows
private theorem box17503_10_gram1522_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1522_run16 0 0 1 8 (186794272551659) true = box17503_10_gram1522_right := by decide +kernel

private def box17503_10_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1522_left.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a9819781a251a94192313270723071a851a870a89184918387a184a1a0818031))).map Grid.toRows)
private def box17503_10_gram1523_run0 : Option (Grid 11) := box17503_10_gram1523_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1523_run0_eq : (box17503_10_gram1522_left.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a9819781a251a94192313270723071a851a870a89184918387a184a1a0818031)) = box17503_10_gram1523_run0 := by decide +kernel

private def box17503_10_gram1523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1523_run0.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a9819781a251a94192313270723071a8))).map Grid.toRows)
private def box17503_10_gram1523_run8 : Option (Grid 11) := box17503_10_gram1523_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1523_run8_eq : (box17503_10_gram1523_run0.bind (run row17503Orientation.signs 8 0x312021a9a28772969276a9819781a251a94192313270723071a8)) = box17503_10_gram1523_run8 := by decide +kernel

private def box17503_10_gram1523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1523_run8.bind (run row17503Orientation.signs 5 0x312021a9a28772969276))).map Grid.toRows)
private def box17503_10_gram1523_run16 : Option (Grid 11) := box17503_10_gram1523_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1523_run16_eq : (box17503_10_gram1523_run8.bind (run row17503Orientation.signs 5 0x312021a9a28772969276)) = box17503_10_gram1523_run16 := by decide +kernel

private theorem box17503_10_gram1523_run : box17503_10_gram1522_left.bind (run row17503Orientation.signs 21 0x312021a9a28772969276a9819781a251a94192313270723071a851a870a89184918387a184a1a0818031) = box17503_10_gram1523_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312021a9a28772969276a9819781a251a94192313270723071a851a870a89184918387a184a1a0818031 box17503_10_gram1523_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a9a28772969276a9819781a251a94192313270723071a8 box17503_10_gram1523_run8_eq (box17503_10_gram1523_run16_eq))

def box17503_10_gram1523 : Tree 11 := .close 21 0x312021a9a28772969276a9819781a251a94192313270723071a851a870a89184918387a184a1a0818031
private theorem box17503_10_gram1523_checked : box17503_10_gram1523.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1522_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1523_run (by decide +kernel)

private def box17503_10_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1522_right.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a843989184918384a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1524_run0 : Option (Grid 11) := box17503_10_gram1524_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1524_run0_eq : (box17503_10_gram1522_right.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a843989184918384a1a3814381a0818031)) = box17503_10_gram1524_run0 := by decide +kernel

private def box17503_10_gram1524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1524_run0.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a8))).map Grid.toRows)
private def box17503_10_gram1524_run8 : Option (Grid 11) := box17503_10_gram1524_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1524_run8_eq : (box17503_10_gram1524_run0.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a8)) = box17503_10_gram1524_run8 := by decide +kernel

private def box17503_10_gram1524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1524_run8.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1))).map Grid.toRows)
private def box17503_10_gram1524_run16 : Option (Grid 11) := box17503_10_gram1524_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1524_run16_eq : (box17503_10_gram1524_run8.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1)) = box17503_10_gram1524_run16 := by decide +kernel

private def box17503_10_gram1524_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1524_run16.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a941))).map Grid.toRows)
private def box17503_10_gram1524_run24 : Option (Grid 11) := box17503_10_gram1524_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1524_run24_eq : (box17503_10_gram1524_run16.bind (run row17503Orientation.signs 8 0x906292a1a271a251a941213091a890a860a8a697729692769183a941)) = box17503_10_gram1524_run24 := by decide +kernel

private def box17503_10_gram1524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1524_run24.bind (run row17503Orientation.signs 6 0x906292a1a271a251a9412130))).map Grid.toRows)
private def box17503_10_gram1524_run32 : Option (Grid 11) := box17503_10_gram1524_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1524_run32_eq : (box17503_10_gram1524_run24.bind (run row17503Orientation.signs 6 0x906292a1a271a251a9412130)) = box17503_10_gram1524_run32 := by decide +kernel

private theorem box17503_10_gram1524_run : box17503_10_gram1522_right.bind (run row17503Orientation.signs 38 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a843989184918384a1a3814381a0818031) = box17503_10_gram1524_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a843989184918384a1a3814381a0818031 box17503_10_gram1524_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a8 box17503_10_gram1524_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1 box17503_10_gram1524_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x906292a1a271a251a941213091a890a860a8a697729692769183a941 box17503_10_gram1524_run24_eq (box17503_10_gram1524_run32_eq))))

def box17503_10_gram1524 : Tree 11 := .close 38 0x906292a1a271a251a941213091a890a860a8a697729692769183a94192313240723097a893a891a8325454a1a9814251a9417031403153a871a851a843989184918384a1a3814381a0818031
private theorem box17503_10_gram1524_checked : box17503_10_gram1524.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1522_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1524_run (by decide +kernel)

def box17503_10_gram1522 : Tree 11 := .split 18 0x93a8a941918393a8a94191839381a3879183708387a154a1938151a8918487a384a1a381 1 8 (186794272551659) box17503_10_gram1523 box17503_10_gram1524
private theorem box17503_10_gram1522_checked : box17503_10_gram1522.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1521_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1522_run box17503_10_gram1522_left_eq box17503_10_gram1522_right_eq box17503_10_gram1523_checked box17503_10_gram1524_checked

private def box17503_10_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1521_right.bind (run row17503Orientation.signs 8 0x91839381918387a1938187a5918375a154a151a851a4918484a1))).map Grid.toRows)
private def box17503_10_gram1525_run0 : Option (Grid 11) := box17503_10_gram1525_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1525_run0_eq : (box17503_10_gram1521_right.bind (run row17503Orientation.signs 8 0x91839381918387a1938187a5918375a154a151a851a4918484a1)) = box17503_10_gram1525_run0 := by decide +kernel

private def box17503_10_gram1525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1525_run0.bind (run row17503Orientation.signs 5 0x91839381918387a19381))).map Grid.toRows)
private def box17503_10_gram1525_run8 : Option (Grid 11) := box17503_10_gram1525_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1525_run8_eq : (box17503_10_gram1525_run0.bind (run row17503Orientation.signs 5 0x91839381918387a19381)) = box17503_10_gram1525_run8 := by decide +kernel

private theorem box17503_10_gram1525_run : box17503_10_gram1521_right.bind (run row17503Orientation.signs 13 0x91839381918387a1938187a5918375a154a151a851a4918484a1) = box17503_10_gram1525_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x91839381918387a1938187a5918375a154a151a851a4918484a1 box17503_10_gram1525_run0_eq (box17503_10_gram1525_run8_eq)

private def box17503_10_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1525_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1525_left : Option (Grid 11) := box17503_10_gram1525_leftRows.map Grid.ofRows
private theorem box17503_10_gram1525_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1525_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1525_left := by decide +kernel

private def box17503_10_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1525_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1525_right : Option (Grid 11) := box17503_10_gram1525_rightRows.map Grid.ofRows
private theorem box17503_10_gram1525_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1525_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1525_right := by decide +kernel

private def box17503_10_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1525_left.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a843989184918387a184a1a38193814381a081a9418031))).map Grid.toRows)
private def box17503_10_gram1526_run0 : Option (Grid 11) := box17503_10_gram1526_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run0_eq : (box17503_10_gram1525_left.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a843989184918387a184a1a38193814381a081a9418031)) = box17503_10_gram1526_run0 := by decide +kernel

private def box17503_10_gram1526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1526_run0.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a8439891849183))).map Grid.toRows)
private def box17503_10_gram1526_run8 : Option (Grid 11) := box17503_10_gram1526_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run8_eq : (box17503_10_gram1526_run0.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a8439891849183)) = box17503_10_gram1526_run8 := by decide +kernel

private def box17503_10_gram1526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1526_run8.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941))).map Grid.toRows)
private def box17503_10_gram1526_run16 : Option (Grid 11) := box17503_10_gram1526_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run16_eq : (box17503_10_gram1526_run8.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941)) = box17503_10_gram1526_run16 := by decide +kernel

private def box17503_10_gram1526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1526_run16.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251))).map Grid.toRows)
private def box17503_10_gram1526_run24 : Option (Grid 11) := box17503_10_gram1526_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run24_eq : (box17503_10_gram1526_run16.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251)) = box17503_10_gram1526_run24 := by decide +kernel

private def box17503_10_gram1526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1526_run24.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251))).map Grid.toRows)
private def box17503_10_gram1526_run32 : Option (Grid 11) := box17503_10_gram1526_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run32_eq : (box17503_10_gram1526_run24.bind (run row17503Orientation.signs 8 0x431040989076607297a8729692a1a981a251)) = box17503_10_gram1526_run32 := by decide +kernel

private def box17503_10_gram1526_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1526_run32.bind (run row17503Orientation.signs 1 0x4310))).map Grid.toRows)
private def box17503_10_gram1526_run40 : Option (Grid 11) := box17503_10_gram1526_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1526_run40_eq : (box17503_10_gram1526_run32.bind (run row17503Orientation.signs 1 0x4310)) = box17503_10_gram1526_run40 := by decide +kernel

private theorem box17503_10_gram1526_run : box17503_10_gram1525_left.bind (run row17503Orientation.signs 41 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a843989184918387a184a1a38193814381a081a9418031) = box17503_10_gram1526_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a843989184918387a184a1a38193814381a081a9418031 box17503_10_gram1526_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a8439891849183 box17503_10_gram1526_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941 box17503_10_gram1526_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251 box17503_10_gram1526_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x431040989076607297a8729692a1a981a251 box17503_10_gram1526_run32_eq (box17503_10_gram1526_run40_eq)))))

def box17503_10_gram1526 : Tree 11 := .close 41 0x431040989076607297a8729692a1a981a251a941213097a891a832549183a9814251a941213093a83254918354a14251a941403193a853a851a870a843989184918387a184a1a38193814381a081a9418031
private theorem box17503_10_gram1526_checked : box17503_10_gram1526.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1525_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1526_run (by decide +kernel)

private def box17503_10_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1525_right.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a870a89184918384a1a381a081a9418031))).map Grid.toRows)
private def box17503_10_gram1527_run0 : Option (Grid 11) := box17503_10_gram1527_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run0_eq : (box17503_10_gram1525_right.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a870a89184918384a1a381a081a9418031)) = box17503_10_gram1527_run0 := by decide +kernel

private def box17503_10_gram1527_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a8))).map Grid.toRows)
private def box17503_10_gram1527_run8 : Option (Grid 11) := box17503_10_gram1527_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run8_eq : (box17503_10_gram1527_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a8)) = box17503_10_gram1527_run8 := by decide +kernel

private def box17503_10_gram1527_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_10_gram1527_run16 : Option (Grid 11) := box17503_10_gram1527_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run16_eq : (box17503_10_gram1527_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a8)) = box17503_10_gram1527_run16 := by decide +kernel

private def box17503_10_gram1527_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a8))).map Grid.toRows)
private def box17503_10_gram1527_run24 : Option (Grid 11) := box17503_10_gram1527_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run24_eq : (box17503_10_gram1527_run16.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a8)) = box17503_10_gram1527_run24 := by decide +kernel

private def box17503_10_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296))).map Grid.toRows)
private def box17503_10_gram1527_run32 : Option (Grid 11) := box17503_10_gram1527_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run32_eq : (box17503_10_gram1527_run24.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296)) = box17503_10_gram1527_run32 := by decide +kernel

private def box17503_10_gram1527_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183))).map Grid.toRows)
private def box17503_10_gram1527_run40 : Option (Grid 11) := box17503_10_gram1527_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run40_eq : (box17503_10_gram1527_run32.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183)) = box17503_10_gram1527_run40 := by decide +kernel

private def box17503_10_gram1527_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run40.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391))).map Grid.toRows)
private def box17503_10_gram1527_run48 : Option (Grid 11) := box17503_10_gram1527_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run48_eq : (box17503_10_gram1527_run40.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391)) = box17503_10_gram1527_run48 := by decide +kernel

private def box17503_10_gram1527_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run48.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a09890769183))).map Grid.toRows)
private def box17503_10_gram1527_run56 : Option (Grid 11) := box17503_10_gram1527_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run56_eq : (box17503_10_gram1527_run48.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a09890769183)) = box17503_10_gram1527_run56 := by decide +kernel

private def box17503_10_gram1527_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run56.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941))).map Grid.toRows)
private def box17503_10_gram1527_run64 : Option (Grid 11) := box17503_10_gram1527_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run64_eq : (box17503_10_gram1527_run56.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941)) = box17503_10_gram1527_run64 := by decide +kernel

private def box17503_10_gram1527_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1527_run64.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a8))).map Grid.toRows)
private def box17503_10_gram1527_run72 : Option (Grid 11) := box17503_10_gram1527_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1527_run72_eq : (box17503_10_gram1527_run64.bind (run row17503Orientation.signs 8 0x906292a1a251a941a290215060a991a8)) = box17503_10_gram1527_run72 := by decide +kernel

private theorem box17503_10_gram1527_run : box17503_10_gram1525_right.bind (run row17503Orientation.signs 80 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a870a89184918384a1a381a081a9418031) = box17503_10_gram1527_run72 :=
  run_from_eq row17503Orientation.signs 8 72 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a870a89184918384a1a381a081a9418031 box17503_10_gram1527_run0_eq (run_from_eq row17503Orientation.signs 8 64 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a8 box17503_10_gram1527_run8_eq (run_from_eq row17503Orientation.signs 8 56 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a8 box17503_10_gram1527_run16_eq (run_from_eq row17503Orientation.signs 8 48 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a8 box17503_10_gram1527_run24_eq (run_from_eq row17503Orientation.signs 8 40 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296 box17503_10_gram1527_run32_eq (run_from_eq row17503Orientation.signs 8 32 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183 box17503_10_gram1527_run40_eq (run_from_eq row17503Orientation.signs 8 24 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391 box17503_10_gram1527_run48_eq (run_from_eq row17503Orientation.signs 8 16 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a09890769183 box17503_10_gram1527_run56_eq (run_from_eq row17503Orientation.signs 8 8 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941 box17503_10_gram1527_run64_eq (box17503_10_gram1527_run72_eq)))))))))

def box17503_10_gram1527 : Tree 11 := .close 80 0x906292a1a251a941a290215060a991a890a850a8a098a6979183906292a1a941a290a980938091a890a8a098907691836072a94197a893a891a872969183a391a9819271a94197a893a891a872969183a391a9819271a94197a893a891a87296918392a1a391a981a94197a893a891a89183a94193a891a89183a94193a891a89183a94193a89183a251a94193a851a870a89184918384a1a381a081a9418031
private theorem box17503_10_gram1527_checked : box17503_10_gram1527.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1525_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1527_run (by decide +kernel)

def box17503_10_gram1525 : Tree 11 := .split 13 0x91839381918387a1938187a5918375a154a151a851a4918484a1 1 8 (186794272551659) box17503_10_gram1526 box17503_10_gram1527
private theorem box17503_10_gram1525_checked : box17503_10_gram1525.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1521_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1525_run box17503_10_gram1525_left_eq box17503_10_gram1525_right_eq box17503_10_gram1526_checked box17503_10_gram1527_checked

def box17503_10_gram1521 : Tree 11 := .split 2 0xa2859031 1 10 (111268983051703) box17503_10_gram1522 box17503_10_gram1525
private theorem box17503_10_gram1521_checked : box17503_10_gram1521.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1520_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1521_run box17503_10_gram1521_left_eq box17503_10_gram1521_right_eq box17503_10_gram1522_checked box17503_10_gram1525_checked

private def box17503_10_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1520_right.bind (run row17503Orientation.signs 8 0x75a871a8918387a19381745187a5918375a1938154a851a850a8a285918484a1a0819031))).map Grid.toRows)
private def box17503_10_gram1528_run0 : Option (Grid 11) := box17503_10_gram1528_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1528_run0_eq : (box17503_10_gram1520_right.bind (run row17503Orientation.signs 8 0x75a871a8918387a19381745187a5918375a1938154a851a850a8a285918484a1a0819031)) = box17503_10_gram1528_run0 := by decide +kernel

private def box17503_10_gram1528_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1528_run0.bind (run row17503Orientation.signs 8 0x75a871a8918387a19381745187a5918375a19381))).map Grid.toRows)
private def box17503_10_gram1528_run8 : Option (Grid 11) := box17503_10_gram1528_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1528_run8_eq : (box17503_10_gram1528_run0.bind (run row17503Orientation.signs 8 0x75a871a8918387a19381745187a5918375a19381)) = box17503_10_gram1528_run8 := by decide +kernel

private def box17503_10_gram1528_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1528_run8.bind (run row17503Orientation.signs 2 0x75a871a8))).map Grid.toRows)
private def box17503_10_gram1528_run16 : Option (Grid 11) := box17503_10_gram1528_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1528_run16_eq : (box17503_10_gram1528_run8.bind (run row17503Orientation.signs 2 0x75a871a8)) = box17503_10_gram1528_run16 := by decide +kernel

private theorem box17503_10_gram1528_run : box17503_10_gram1520_right.bind (run row17503Orientation.signs 18 0x75a871a8918387a19381745187a5918375a1938154a851a850a8a285918484a1a0819031) = box17503_10_gram1528_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x75a871a8918387a19381745187a5918375a1938154a851a850a8a285918484a1a0819031 box17503_10_gram1528_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x75a871a8918387a19381745187a5918375a19381 box17503_10_gram1528_run8_eq (box17503_10_gram1528_run16_eq))

private def box17503_10_gram1528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1528_run16 0 0 1 10 (111268983051703) false).map Grid.toRows)
private def box17503_10_gram1528_left : Option (Grid 11) := box17503_10_gram1528_leftRows.map Grid.ofRows
private theorem box17503_10_gram1528_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1528_run16 0 0 1 10 (111268983051703) false = box17503_10_gram1528_left := by decide +kernel

private def box17503_10_gram1528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1528_run16 0 0 1 10 (111268983051703) true).map Grid.toRows)
private def box17503_10_gram1528_right : Option (Grid 11) := box17503_10_gram1528_rightRows.map Grid.ofRows
private theorem box17503_10_gram1528_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1528_run16 0 0 1 10 (111268983051703) true = box17503_10_gram1528_right := by decide +kernel

private def box17503_10_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1528_left.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a871a8439881a7a387708387a184a1a941))).map Grid.toRows)
private def box17503_10_gram1529_run0 : Option (Grid 11) := box17503_10_gram1529_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1529_run0_eq : (box17503_10_gram1528_left.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a871a8439881a7a387708387a184a1a941)) = box17503_10_gram1529_run0 := by decide +kernel

private def box17503_10_gram1529_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1529_run0.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a8))).map Grid.toRows)
private def box17503_10_gram1529_run8 : Option (Grid 11) := box17503_10_gram1529_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1529_run8_eq : (box17503_10_gram1529_run0.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a8)) = box17503_10_gram1529_run8 := by decide +kernel

private def box17503_10_gram1529_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1529_run8.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a1))).map Grid.toRows)
private def box17503_10_gram1529_run16 : Option (Grid 11) := box17503_10_gram1529_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1529_run16_eq : (box17503_10_gram1529_run8.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a1)) = box17503_10_gram1529_run16 := by decide +kernel

private def box17503_10_gram1529_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1529_run16.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7))).map Grid.toRows)
private def box17503_10_gram1529_run24 : Option (Grid 11) := box17503_10_gram1529_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1529_run24_eq : (box17503_10_gram1529_run16.bind (run row17503Orientation.signs 8 0x431043984098906292318031403184a0327072302130439843a781a7)) = box17503_10_gram1529_run24 := by decide +kernel

private def box17503_10_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1529_run24.bind (run row17503Orientation.signs 6 0x431043984098906292318031))).map Grid.toRows)
private def box17503_10_gram1529_run32 : Option (Grid 11) := box17503_10_gram1529_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1529_run32_eq : (box17503_10_gram1529_run24.bind (run row17503Orientation.signs 6 0x431043984098906292318031)) = box17503_10_gram1529_run32 := by decide +kernel

private theorem box17503_10_gram1529_run : box17503_10_gram1528_left.bind (run row17503Orientation.signs 38 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a871a8439881a7a387708387a184a1a941) = box17503_10_gram1529_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a871a8439881a7a387708387a184a1a941 box17503_10_gram1529_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a8 box17503_10_gram1529_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a1 box17503_10_gram1529_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x431043984098906292318031403184a0327072302130439843a781a7 box17503_10_gram1529_run24_eq (box17503_10_gram1529_run32_eq))))

def box17503_10_gram1529 : Tree 11 := .close 38 0x431043984098906292318031403184a0327072302130439843a781a7a087927632a597a491a4a983607384a174a1a371725170314031723093a853a871a8439881a7a387708387a184a1a941
private theorem box17503_10_gram1529_checked : box17503_10_gram1529.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1528_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1529_run (by decide +kernel)

private def box17503_10_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1528_right.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a8439851a46194918484a174a1a381a371a941))).map Grid.toRows)
private def box17503_10_gram1530_run0 : Option (Grid 11) := box17503_10_gram1530_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run0_eq : (box17503_10_gram1528_right.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a8439851a46194918484a174a1a381a371a941)) = box17503_10_gram1530_run0 := by decide +kernel

private def box17503_10_gram1530_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run0.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a84398))).map Grid.toRows)
private def box17503_10_gram1530_run8 : Option (Grid 11) := box17503_10_gram1530_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run8_eq : (box17503_10_gram1530_run0.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a84398)) = box17503_10_gram1530_run8 := by decide +kernel

private def box17503_10_gram1530_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run8.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450))).map Grid.toRows)
private def box17503_10_gram1530_run16 : Option (Grid 11) := box17503_10_gram1530_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run16_eq : (box17503_10_gram1530_run8.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450)) = box17503_10_gram1530_run16 := by decide +kernel

private def box17503_10_gram1530_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run16.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a8))).map Grid.toRows)
private def box17503_10_gram1530_run24 : Option (Grid 11) := box17503_10_gram1530_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run24_eq : (box17503_10_gram1530_run16.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a8)) = box17503_10_gram1530_run24 := by decide +kernel

private def box17503_10_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run24.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941))).map Grid.toRows)
private def box17503_10_gram1530_run32 : Option (Grid 11) := box17503_10_gram1530_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run32_eq : (box17503_10_gram1530_run24.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941)) = box17503_10_gram1530_run32 := by decide +kernel

private def box17503_10_gram1530_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run32.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a8))).map Grid.toRows)
private def box17503_10_gram1530_run40 : Option (Grid 11) := box17503_10_gram1530_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run40_eq : (box17503_10_gram1530_run32.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a8)) = box17503_10_gram1530_run40 := by decide +kernel

private def box17503_10_gram1530_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run40.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a941))).map Grid.toRows)
private def box17503_10_gram1530_run48 : Option (Grid 11) := box17503_10_gram1530_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run48_eq : (box17503_10_gram1530_run40.bind (run row17503Orientation.signs 8 0x9183657193a891a86194a941645091a891836571a941)) = box17503_10_gram1530_run48 := by decide +kernel

private def box17503_10_gram1530_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_run48.bind (run row17503Orientation.signs 3 0x9183657193a8))).map Grid.toRows)
private def box17503_10_gram1530_run56 : Option (Grid 11) := box17503_10_gram1530_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1530_run56_eq : (box17503_10_gram1530_run48.bind (run row17503Orientation.signs 3 0x9183657193a8)) = box17503_10_gram1530_run56 := by decide +kernel

private theorem box17503_10_gram1530_run : box17503_10_gram1528_right.bind (run row17503Orientation.signs 59 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a8439851a46194918484a174a1a381a371a941) = box17503_10_gram1530_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a8439851a46194918484a174a1a381a371a941 box17503_10_gram1530_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a84398 box17503_10_gram1530_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450 box17503_10_gram1530_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a8 box17503_10_gram1530_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941 box17503_10_gram1530_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a8 box17503_10_gram1530_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x9183657193a891a86194a941645091a891836571a941 box17503_10_gram1530_run48_eq (box17503_10_gram1530_run56_eq)))))))

private def box17503_10_gram1530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1530_run56 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1530_left : Option (Grid 11) := box17503_10_gram1530_leftRows.map Grid.ofRows
private theorem box17503_10_gram1530_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1530_run56 0 0 1 8 (186794272551659) false = box17503_10_gram1530_left := by decide +kernel

private def box17503_10_gram1530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1530_run56 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1530_right : Option (Grid 11) := box17503_10_gram1530_rightRows.map Grid.ofRows
private theorem box17503_10_gram1530_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1530_run56 0 0 1 8 (186794272551659) true = box17503_10_gram1530_right := by decide +kernel

private def box17503_10_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_left.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a184a1a9814381a081a941923180316450))).map Grid.toRows)
private def box17503_10_gram1531_run0 : Option (Grid 11) := box17503_10_gram1531_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1531_run0_eq : (box17503_10_gram1530_left.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a184a1a9814381a081a941923180316450)) = box17503_10_gram1531_run0 := by decide +kernel

private def box17503_10_gram1531_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1531_run0.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a1))).map Grid.toRows)
private def box17503_10_gram1531_run8 : Option (Grid 11) := box17503_10_gram1531_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1531_run8_eq : (box17503_10_gram1531_run0.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a1)) = box17503_10_gram1531_run8 := by decide +kernel

private def box17503_10_gram1531_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1531_run8.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8))).map Grid.toRows)
private def box17503_10_gram1531_run16 : Option (Grid 11) := box17503_10_gram1531_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1531_run16_eq : (box17503_10_gram1531_run8.bind (run row17503Orientation.signs 8 0x9062923121a032707230213090a870a860a8)) = box17503_10_gram1531_run16 := by decide +kernel

private def box17503_10_gram1531_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1531_run16.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_10_gram1531_run24 : Option (Grid 11) := box17503_10_gram1531_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1531_run24_eq : (box17503_10_gram1531_run16.bind (run row17503Orientation.signs 1 0x9062)) = box17503_10_gram1531_run24 := by decide +kernel

private theorem box17503_10_gram1531_run : box17503_10_gram1530_left.bind (run row17503Orientation.signs 25 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a184a1a9814381a081a941923180316450) = box17503_10_gram1531_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a184a1a9814381a081a941923180316450 box17503_10_gram1531_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a1 box17503_10_gram1531_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x9062923121a032707230213090a870a860a8 box17503_10_gram1531_run16_eq (box17503_10_gram1531_run24_eq)))

def box17503_10_gram1531 : Tree 11 := .close 25 0x9062923121a032707230213090a870a860a8a697a087729697a491a48694325487a184a1a9814381a081a941923180316450
private theorem box17503_10_gram1531_checked : box17503_10_gram1531.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1530_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1531_run (by decide +kernel)

private def box17503_10_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1530_right.bind (run row17503Orientation.signs 8 0x431040989076605454a1403197a851a870a850a8439884a14381a0818031))).map Grid.toRows)
private def box17503_10_gram1532_run0 : Option (Grid 11) := box17503_10_gram1532_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1532_run0_eq : (box17503_10_gram1530_right.bind (run row17503Orientation.signs 8 0x431040989076605454a1403197a851a870a850a8439884a14381a0818031)) = box17503_10_gram1532_run0 := by decide +kernel

private def box17503_10_gram1532_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1532_run0.bind (run row17503Orientation.signs 7 0x431040989076605454a1403197a8))).map Grid.toRows)
private def box17503_10_gram1532_run8 : Option (Grid 11) := box17503_10_gram1532_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1532_run8_eq : (box17503_10_gram1532_run0.bind (run row17503Orientation.signs 7 0x431040989076605454a1403197a8)) = box17503_10_gram1532_run8 := by decide +kernel

private theorem box17503_10_gram1532_run : box17503_10_gram1530_right.bind (run row17503Orientation.signs 15 0x431040989076605454a1403197a851a870a850a8439884a14381a0818031) = box17503_10_gram1532_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x431040989076605454a1403197a851a870a850a8439884a14381a0818031 box17503_10_gram1532_run0_eq (box17503_10_gram1532_run8_eq)

def box17503_10_gram1532 : Tree 11 := .close 15 0x431040989076605454a1403197a851a870a850a8439884a14381a0818031
private theorem box17503_10_gram1532_checked : box17503_10_gram1532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1530_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1532_run (by decide +kernel)

def box17503_10_gram1530 : Tree 11 := .split 59 0x9183657193a891a86194a941645091a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a941645093a891a891836571a94193a891a861949183a94193a891a84251a9416450918354a16571403193a853a851a8439851a46194918484a174a1a381a371a941 1 8 (186794272551659) box17503_10_gram1531 box17503_10_gram1532
private theorem box17503_10_gram1530_checked : box17503_10_gram1530.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1528_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1530_run box17503_10_gram1530_left_eq box17503_10_gram1530_right_eq box17503_10_gram1531_checked box17503_10_gram1532_checked

def box17503_10_gram1528 : Tree 11 := .split 18 0x75a871a8918387a19381745187a5918375a1938154a851a850a8a285918484a1a0819031 1 10 (111268983051703) box17503_10_gram1529 box17503_10_gram1530
private theorem box17503_10_gram1528_checked : box17503_10_gram1528.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1520_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1528_run box17503_10_gram1528_left_eq box17503_10_gram1528_right_eq box17503_10_gram1529_checked box17503_10_gram1530_checked

def box17503_10_gram1520 : Tree 11 := .split 9 0x9381438191849183a08384a1a38184318031 8 10 (-11066392646451) box17503_10_gram1521 box17503_10_gram1528
private theorem box17503_10_gram1520_checked : box17503_10_gram1520.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1514_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1520_run box17503_10_gram1520_left_eq box17503_10_gram1520_right_eq box17503_10_gram1521_checked box17503_10_gram1528_checked

def box17503_10_gram1514 : Tree 11 := .split 5 0x84a554a151a8a083a381 1 8 (174642295447019) box17503_10_gram1515 box17503_10_gram1520
theorem box17503_10_gram1514_checked : box17503_10_gram1514.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1513_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1514_run box17503_10_gram1514_left_eq box17503_10_gram1514_right_eq box17503_10_gram1515_checked box17503_10_gram1520_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
