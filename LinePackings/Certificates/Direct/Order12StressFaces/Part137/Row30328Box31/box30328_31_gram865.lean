module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_31_gram865_run : box30328_31_gram841_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram841_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram841_right

private def box30328_31_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram841_right 0 0 0 7 (142471575078895) false).map Grid.toRows)
private def box30328_31_gram865_left : Option (Grid 12) := box30328_31_gram865_leftRows.map Grid.ofRows
private theorem box30328_31_gram865_left_eq : splitChild? row30328Orientation.signs box30328_31_gram841_right 0 0 0 7 (142471575078895) false = box30328_31_gram865_left := by decide +kernel

private def box30328_31_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram841_right 0 0 0 7 (142471575078895) true).map Grid.toRows)
private def box30328_31_gram865_right : Option (Grid 12) := box30328_31_gram865_rightRows.map Grid.ofRows
private theorem box30328_31_gram865_right_eq : splitChild? row30328Orientation.signs box30328_31_gram841_right 0 0 0 7 (142471575078895) true = box30328_31_gram865_right := by decide +kernel

private def box30328_31_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram865_left.bind (run row30328Orientation.signs 2 0x63723270))).map Grid.toRows)
private def box30328_31_gram866_run0 : Option (Grid 12) := box30328_31_gram866_run0Rows.map Grid.ofRows
private theorem box30328_31_gram866_run0_eq : (box30328_31_gram865_left.bind (run row30328Orientation.signs 2 0x63723270)) = box30328_31_gram866_run0 := by decide +kernel

private theorem box30328_31_gram866_run : box30328_31_gram865_left.bind (run row30328Orientation.signs 2 0x63723270) = box30328_31_gram866_run0 :=
  box30328_31_gram866_run0_eq

private def box30328_31_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram866_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram866_left : Option (Grid 12) := box30328_31_gram866_leftRows.map Grid.ofRows
private theorem box30328_31_gram866_left_eq : splitChild? row30328Orientation.signs box30328_31_gram866_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram866_left := by decide +kernel

private def box30328_31_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram866_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram866_right : Option (Grid 12) := box30328_31_gram866_rightRows.map Grid.ofRows
private theorem box30328_31_gram866_right_eq : splitChild? row30328Orientation.signs box30328_31_gram866_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram866_right := by decide +kernel

private def box30328_31_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram866_left.bind (run row30328Orientation.signs 32 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572a372b05287b0b3a0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a032a0b2a7b0a7a0b5b0a5ba75b075a372537032707250))).map Grid.toRows)
private def box30328_31_gram867_run0 : Option (Grid 12) := box30328_31_gram867_run0Rows.map Grid.ofRows
private theorem box30328_31_gram867_run0_eq : (box30328_31_gram866_left.bind (run row30328Orientation.signs 32 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572a372b05287b0b3a0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a032a0b2a7b0a7a0b5b0a5ba75b075a372537032707250)) = box30328_31_gram867_run0 := by decide +kernel

private def box30328_31_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram867_run0.bind (run row30328Orientation.signs 32 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572))).map Grid.toRows)
private def box30328_31_gram867_run32 : Option (Grid 12) := box30328_31_gram867_run32Rows.map Grid.ofRows
private theorem box30328_31_gram867_run32_eq : (box30328_31_gram867_run0.bind (run row30328Orientation.signs 32 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572)) = box30328_31_gram867_run32 := by decide +kernel

private def box30328_31_gram867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram867_run32.bind (run row30328Orientation.signs 28 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a8538052))).map Grid.toRows)
private def box30328_31_gram867_run64 : Option (Grid 12) := box30328_31_gram867_run64Rows.map Grid.ofRows
private theorem box30328_31_gram867_run64_eq : (box30328_31_gram867_run32.bind (run row30328Orientation.signs 28 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a8538052)) = box30328_31_gram867_run64 := by decide +kernel

private theorem box30328_31_gram867_run : box30328_31_gram866_left.bind (run row30328Orientation.signs 92 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572a372b05287b0b3a0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a032a0b2a7b0a7a0b5b0a5ba75b075a372537032707250) = box30328_31_gram867_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572a372b05287b0b3a0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a032a0b2a7b0a7a0b5b0a5ba75b075a372537032707250 box30328_31_gram867_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572 box30328_31_gram867_run32_eq (box30328_31_gram867_run64_eq))

private def box30328_31_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram867_run64 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram867_left : Option (Grid 12) := box30328_31_gram867_leftRows.map Grid.ofRows
private theorem box30328_31_gram867_left_eq : splitChild? row30328Orientation.signs box30328_31_gram867_run64 0 0 0 5 (153676122173985) false = box30328_31_gram867_left := by decide +kernel

private def box30328_31_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram867_run64 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram867_right : Option (Grid 12) := box30328_31_gram867_rightRows.map Grid.ofRows
private theorem box30328_31_gram867_right_eq : splitChild? row30328Orientation.signs box30328_31_gram867_run64 0 0 0 5 (153676122173985) true = box30328_31_gram867_right := by decide +kernel

private def box30328_31_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram867_left.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_31_gram868_run0 : Option (Grid 12) := box30328_31_gram868_run0Rows.map Grid.ofRows
private theorem box30328_31_gram868_run0_eq : (box30328_31_gram867_left.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_31_gram868_run0 := by decide +kernel

private theorem box30328_31_gram868_run : box30328_31_gram867_left.bind (run row30328Orientation.signs 2 0x70636052) = box30328_31_gram868_run0 :=
  box30328_31_gram868_run0_eq

def box30328_31_gram868 : Tree 12 := .close 2 0x70636052
private theorem box30328_31_gram868_checked : box30328_31_gram868.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram867_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram868_run (by decide +kernel)

private def box30328_31_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram867_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram869_run0 : Option (Grid 12) := box30328_31_gram869_run0Rows.map Grid.ofRows
private theorem box30328_31_gram869_run0_eq : (box30328_31_gram867_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram869_run0 := by decide +kernel

private theorem box30328_31_gram869_run : box30328_31_gram867_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram869_run0 :=
  box30328_31_gram869_run0_eq

def box30328_31_gram869 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram869_checked : box30328_31_gram869.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram867_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram869_run (by decide +kernel)

def box30328_31_gram867 : Tree 12 := .split 92 0x63b86587b38786b08670873080736073805287b0825063b882b6805286a06370823082b6a8758073a8b087b086a08730a8b78073a853805287b053b782b6805286a0b3a082b6a853a672a372605286a032a08230a8b753b772b58073a853a6726572a372605287b0b3a0b2a032a053b772b5a0b580736572a372b05287b0b3a0b2a032a072b5a0b58073a372b05287b0b2a072a032a0a0b58073a372b05287b0b2a032a0b2a7b0a7a0b5b0a5ba75b075a372537032707250 0 5 (153676122173985) box30328_31_gram868 box30328_31_gram869
private theorem box30328_31_gram867_checked : box30328_31_gram867.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram866_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram867_run box30328_31_gram867_left_eq box30328_31_gram867_right_eq box30328_31_gram868_checked box30328_31_gram869_checked

private def box30328_31_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram866_right.bind (run row30328Orientation.signs 4 0x65a7b2a6a0b5ba75))).map Grid.toRows)
private def box30328_31_gram870_run0 : Option (Grid 12) := box30328_31_gram870_run0Rows.map Grid.ofRows
private theorem box30328_31_gram870_run0_eq : (box30328_31_gram866_right.bind (run row30328Orientation.signs 4 0x65a7b2a6a0b5ba75)) = box30328_31_gram870_run0 := by decide +kernel

private theorem box30328_31_gram870_run : box30328_31_gram866_right.bind (run row30328Orientation.signs 4 0x65a7b2a6a0b5ba75) = box30328_31_gram870_run0 :=
  box30328_31_gram870_run0_eq

private def box30328_31_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram870_run0 0 0 0 5 (153676122173985) false).map Grid.toRows)
private def box30328_31_gram870_left : Option (Grid 12) := box30328_31_gram870_leftRows.map Grid.ofRows
private theorem box30328_31_gram870_left_eq : splitChild? row30328Orientation.signs box30328_31_gram870_run0 0 0 0 5 (153676122173985) false = box30328_31_gram870_left := by decide +kernel

private def box30328_31_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram870_run0 0 0 0 5 (153676122173985) true).map Grid.toRows)
private def box30328_31_gram870_right : Option (Grid 12) := box30328_31_gram870_rightRows.map Grid.ofRows
private theorem box30328_31_gram870_right_eq : splitChild? row30328Orientation.signs box30328_31_gram870_run0 0 0 0 5 (153676122173985) true = box30328_31_gram870_right := by decide +kernel

private def box30328_31_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram870_left.bind (run row30328Orientation.signs 3 0xa120b0522150))).map Grid.toRows)
private def box30328_31_gram871_run0 : Option (Grid 12) := box30328_31_gram871_run0Rows.map Grid.ofRows
private theorem box30328_31_gram871_run0_eq : (box30328_31_gram870_left.bind (run row30328Orientation.signs 3 0xa120b0522150)) = box30328_31_gram871_run0 := by decide +kernel

private theorem box30328_31_gram871_run : box30328_31_gram870_left.bind (run row30328Orientation.signs 3 0xa120b0522150) = box30328_31_gram871_run0 :=
  box30328_31_gram871_run0_eq

private def box30328_31_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram871_run0 0 0 0 7 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram871_left : Option (Grid 12) := box30328_31_gram871_leftRows.map Grid.ofRows
private theorem box30328_31_gram871_left_eq : splitChild? row30328Orientation.signs box30328_31_gram871_run0 0 0 0 7 (131267027983804) false = box30328_31_gram871_left := by decide +kernel

private def box30328_31_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram871_run0 0 0 0 7 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram871_right : Option (Grid 12) := box30328_31_gram871_rightRows.map Grid.ofRows
private theorem box30328_31_gram871_right_eq : splitChild? row30328Orientation.signs box30328_31_gram871_run0 0 0 0 7 (131267027983804) true = box30328_31_gram871_right := by decide +kernel

private def box30328_31_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram871_left.bind (run row30328Orientation.signs 32 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0b2a671a5a6726572a372a172a07272a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a0a07272a03270a07271203120))).map Grid.toRows)
private def box30328_31_gram872_run0 : Option (Grid 12) := box30328_31_gram872_run0Rows.map Grid.ofRows
private theorem box30328_31_gram872_run0_eq : (box30328_31_gram871_left.bind (run row30328Orientation.signs 32 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0b2a671a5a6726572a372a172a07272a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a0a07272a03270a07271203120)) = box30328_31_gram872_run0 := by decide +kernel

private def box30328_31_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram872_run0.bind (run row30328Orientation.signs 26 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0))).map Grid.toRows)
private def box30328_31_gram872_run32 : Option (Grid 12) := box30328_31_gram872_run32Rows.map Grid.ofRows
private theorem box30328_31_gram872_run32_eq : (box30328_31_gram872_run0.bind (run row30328Orientation.signs 26 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0)) = box30328_31_gram872_run32 := by decide +kernel

private theorem box30328_31_gram872_run : box30328_31_gram871_left.bind (run row30328Orientation.signs 58 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0b2a671a5a6726572a372a172a07272a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a0a07272a03270a07271203120) = box30328_31_gram872_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0b2a671a5a6726572a372a172a07272a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a0a07272a03270a07271203120 box30328_31_gram872_run0_eq (box30328_31_gram872_run32_eq)

private def box30328_31_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram872_run32 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram872_left : Option (Grid 12) := box30328_31_gram872_leftRows.map Grid.ofRows
private theorem box30328_31_gram872_left_eq : splitChild? row30328Orientation.signs box30328_31_gram872_run32 0 0 5 7 (-140781877456101) false = box30328_31_gram872_left := by decide +kernel

private def box30328_31_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram872_run32 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram872_right : Option (Grid 12) := box30328_31_gram872_rightRows.map Grid.ofRows
private theorem box30328_31_gram872_right_eq : splitChild? row30328Orientation.signs box30328_31_gram872_run32 0 0 5 7 (-140781877456101) true = box30328_31_gram872_right := by decide +kernel

private def box30328_31_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram872_left.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b753b7a2b5a0b571a5b27586738073a85387533172b0526052a1b0b3a0b2a072a032a0531063b853b7b3a7b2a7a2b5a0b5b1a571a5b0a5ba7586756572a1727130))).map Grid.toRows)
private def box30328_31_gram873_run0 : Option (Grid 12) := box30328_31_gram873_run0Rows.map Grid.ofRows
private theorem box30328_31_gram873_run0_eq : (box30328_31_gram872_left.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b753b7a2b5a0b571a5b27586738073a85387533172b0526052a1b0b3a0b2a072a032a0531063b853b7b3a7b2a7a2b5a0b5b1a571a5b0a5ba7586756572a1727130)) = box30328_31_gram873_run0 := by decide +kernel

private def box30328_31_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram873_run0.bind (run row30328Orientation.signs 28 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b7))).map Grid.toRows)
private def box30328_31_gram873_run32 : Option (Grid 12) := box30328_31_gram873_run32Rows.map Grid.ofRows
private theorem box30328_31_gram873_run32_eq : (box30328_31_gram873_run0.bind (run row30328Orientation.signs 28 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b7)) = box30328_31_gram873_run32 := by decide +kernel

private theorem box30328_31_gram873_run : box30328_31_gram872_left.bind (run row30328Orientation.signs 60 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b753b7a2b5a0b571a5b27586738073a85387533172b0526052a1b0b3a0b2a072a032a0531063b853b7b3a7b2a7a2b5a0b5b1a571a5b0a5ba7586756572a1727130) = box30328_31_gram873_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b753b7a2b5a0b571a5b27586738073a85387533172b0526052a1b0b3a0b2a072a032a0531063b853b7b3a7b2a7a2b5a0b5b1a571a5b0a5ba7586756572a1727130 box30328_31_gram873_run0_eq (box30328_31_gram873_run32_eq)

def box30328_31_gram873 : Tree 12 := .close 60 0x856386535382637276328532653272a0321063b853b782b6a2b5b27586538253657286a0b3a072a032a0637031708230531063b8a8b7a3b753b7a2b5a0b571a5b27586738073a85387533172b0526052a1b0b3a0b2a072a032a0531063b853b7b3a7b2a7a2b5a0b5b1a571a5b0a5ba7586756572a1727130
private theorem box30328_31_gram873_checked : box30328_31_gram873.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram872_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram873_run (by decide +kernel)

private def box30328_31_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram872_right.bind (run row30328Orientation.signs 32 0x76535382653232a08250531063b853b782b680b6b3a58273b0738073607387538653a3723172a072b052653272a032a0531063b8a3b753b7b3a7a2b5ba758675b275))).map Grid.toRows)
private def box30328_31_gram874_run0 : Option (Grid 12) := box30328_31_gram874_run0Rows.map Grid.ofRows
private theorem box30328_31_gram874_run0_eq : (box30328_31_gram872_right.bind (run row30328Orientation.signs 32 0x76535382653232a08250531063b853b782b680b6b3a58273b0738073607387538653a3723172a072b052653272a032a0531063b8a3b753b7b3a7a2b5ba758675b275)) = box30328_31_gram874_run0 := by decide +kernel

private def box30328_31_gram874_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram874_run0.bind (run row30328Orientation.signs 1 0x7653))).map Grid.toRows)
private def box30328_31_gram874_run32 : Option (Grid 12) := box30328_31_gram874_run32Rows.map Grid.ofRows
private theorem box30328_31_gram874_run32_eq : (box30328_31_gram874_run0.bind (run row30328Orientation.signs 1 0x7653)) = box30328_31_gram874_run32 := by decide +kernel

private theorem box30328_31_gram874_run : box30328_31_gram872_right.bind (run row30328Orientation.signs 33 0x76535382653232a08250531063b853b782b680b6b3a58273b0738073607387538653a3723172a072b052653272a032a0531063b8a3b753b7b3a7a2b5ba758675b275) = box30328_31_gram874_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x76535382653232a08250531063b853b782b680b6b3a58273b0738073607387538653a3723172a072b052653272a032a0531063b8a3b753b7b3a7a2b5ba758675b275 box30328_31_gram874_run0_eq (box30328_31_gram874_run32_eq)

def box30328_31_gram874 : Tree 12 := .close 33 0x76535382653232a08250531063b853b782b680b6b3a58273b0738073607387538653a3723172a072b052653272a032a0531063b8a3b753b7b3a7a2b5ba758675b275
private theorem box30328_31_gram874_checked : box30328_31_gram874.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram872_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram874_run (by decide +kernel)

def box30328_31_gram872 : Tree 12 := .split 58 0x317271a5a372a172b3a032a0713071a5a372a172317232a071a5a372a17272a032a063707130a3723172a072b052605272a032a0b2a671a5a6726572a372a172a07272a032a071303172a07272a032a071a5b0a5a372a172a07272a032a071a5a372a172a07272a0a07272a03270a07271203120 5 7 (-140781877456101) box30328_31_gram873 box30328_31_gram874
private theorem box30328_31_gram872_checked : box30328_31_gram872.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram871_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram872_run box30328_31_gram872_left_eq box30328_31_gram872_right_eq box30328_31_gram873_checked box30328_31_gram874_checked

private def box30328_31_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram871_right.bind (run row30328Orientation.signs 24 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a032a0b2a7a0b5b0a5a0736572a3727230))).map Grid.toRows)
private def box30328_31_gram875_run0 : Option (Grid 12) := box30328_31_gram875_run0Rows.map Grid.ofRows
private theorem box30328_31_gram875_run0_eq : (box30328_31_gram871_right.bind (run row30328Orientation.signs 24 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a032a0b2a7a0b5b0a5a0736572a3727230)) = box30328_31_gram875_run0 := by decide +kernel

private theorem box30328_31_gram875_run : box30328_31_gram871_right.bind (run row30328Orientation.signs 24 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a032a0b2a7a0b5b0a5a0736572a3727230) = box30328_31_gram875_run0 :=
  box30328_31_gram875_run0_eq

def box30328_31_gram875 : Tree 12 := .close 24 0x763063b886b086a0b3a0a8b78073a672a372a072b0526052a8b087b0b2a072a032a0b2a7a0b5b0a5a0736572a3727230
private theorem box30328_31_gram875_checked : box30328_31_gram875.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram871_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram875_run (by decide +kernel)

def box30328_31_gram871 : Tree 12 := .split 3 0xa120b0522150 0 7 (131267027983804) box30328_31_gram872 box30328_31_gram875
private theorem box30328_31_gram871_checked : box30328_31_gram871.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram870_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram871_run box30328_31_gram871_left_eq box30328_31_gram871_right_eq box30328_31_gram872_checked box30328_31_gram875_checked

private def box30328_31_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram870_right.bind (run row30328Orientation.signs 32 0x652060b865878073805287b08250873082b68073805287b086a0825082b680b6b0a580736052a8b087b086a08230a8b7a0b58073a6726572b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052))).map Grid.toRows)
private def box30328_31_gram876_run0 : Option (Grid 12) := box30328_31_gram876_run0Rows.map Grid.ofRows
private theorem box30328_31_gram876_run0_eq : (box30328_31_gram870_right.bind (run row30328Orientation.signs 32 0x652060b865878073805287b08250873082b68073805287b086a0825082b680b6b0a580736052a8b087b086a08230a8b7a0b58073a6726572b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052)) = box30328_31_gram876_run0 := by decide +kernel

private def box30328_31_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram876_run0.bind (run row30328Orientation.signs 7 0x652060b865878073805287b08250))).map Grid.toRows)
private def box30328_31_gram876_run32 : Option (Grid 12) := box30328_31_gram876_run32Rows.map Grid.ofRows
private theorem box30328_31_gram876_run32_eq : (box30328_31_gram876_run0.bind (run row30328Orientation.signs 7 0x652060b865878073805287b08250)) = box30328_31_gram876_run32 := by decide +kernel

private theorem box30328_31_gram876_run : box30328_31_gram870_right.bind (run row30328Orientation.signs 39 0x652060b865878073805287b08250873082b68073805287b086a0825082b680b6b0a580736052a8b087b086a08230a8b7a0b58073a6726572b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052) = box30328_31_gram876_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x652060b865878073805287b08250873082b68073805287b086a0825082b680b6b0a580736052a8b087b086a08230a8b7a0b58073a6726572b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052 box30328_31_gram876_run0_eq (box30328_31_gram876_run32_eq)

def box30328_31_gram876 : Tree 12 := .close 39 0x652060b865878073805287b08250873082b68073805287b086a0825082b680b6b0a580736052a8b087b086a08230a8b7a0b58073a6726572b052a8b087b0b2a072a032a0a0b5b0a5a372b0526052
private theorem box30328_31_gram876_checked : box30328_31_gram876.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram870_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram876_run (by decide +kernel)

def box30328_31_gram870 : Tree 12 := .split 4 0x65a7b2a6a0b5ba75 0 5 (153676122173985) box30328_31_gram871 box30328_31_gram876
private theorem box30328_31_gram870_checked : box30328_31_gram870.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram866_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram870_run box30328_31_gram870_left_eq box30328_31_gram870_right_eq box30328_31_gram871_checked box30328_31_gram876_checked

def box30328_31_gram866 : Tree 12 := .split 2 0x63723270 5 7 (-150627160340864) box30328_31_gram867 box30328_31_gram870
private theorem box30328_31_gram866_checked : box30328_31_gram866.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram865_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram866_run box30328_31_gram866_left_eq box30328_31_gram866_right_eq box30328_31_gram867_checked box30328_31_gram870_checked

private def box30328_31_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram865_right.bind (run row30328Orientation.signs 32 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b680b6b376b076b2658073605287b086a065a063a0a8b7b2a7b0a5807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230))).map Grid.toRows)
private def box30328_31_gram877_run0 : Option (Grid 12) := box30328_31_gram877_run0Rows.map Grid.ofRows
private theorem box30328_31_gram877_run0_eq : (box30328_31_gram865_right.bind (run row30328Orientation.signs 32 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b680b6b376b076b2658073605287b086a065a063a0a8b7b2a7b0a5807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230)) = box30328_31_gram877_run0 := by decide +kernel

private def box30328_31_gram877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram877_run0.bind (run row30328Orientation.signs 21 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b6))).map Grid.toRows)
private def box30328_31_gram877_run32 : Option (Grid 12) := box30328_31_gram877_run32Rows.map Grid.ofRows
private theorem box30328_31_gram877_run32_eq : (box30328_31_gram877_run0.bind (run row30328Orientation.signs 21 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b6)) = box30328_31_gram877_run32 := by decide +kernel

private theorem box30328_31_gram877_run : box30328_31_gram865_right.bind (run row30328Orientation.signs 53 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b680b6b376b076b2658073605287b086a065a063a0a8b7b2a7b0a5807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230) = box30328_31_gram877_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b680b6b376b076b2658073605287b086a065a063a0a8b7b2a7b0a5807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230 box30328_31_gram877_run0_eq (box30328_31_gram877_run32_eq)

def box30328_31_gram877 : Tree 12 := .close 53 0x652060b850a86587b08780a6a086b0a5a085a87580736073805287b086a0a850a8308730823063b882b680b6b376b076b2658073605287b086a065a063a0a8b7b2a7b0a5807360a2a6726572a3726372a062605287b03270a85072a6b0a5a0738073a6726572a0727230
private theorem box30328_31_gram877_checked : box30328_31_gram877.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram865_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram877_run (by decide +kernel)

def box30328_31_gram865 : Tree 12 := .split 0 0x0 0 7 (142471575078895) box30328_31_gram866 box30328_31_gram877
theorem box30328_31_gram865_checked : box30328_31_gram865.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram841_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram865_run box30328_31_gram865_left_eq box30328_31_gram865_right_eq box30328_31_gram866_checked box30328_31_gram877_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
