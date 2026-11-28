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
private def box17503_10_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram968_left.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_10_gram969_run0 : Option (Grid 11) := box17503_10_gram969_run0Rows.map Grid.ofRows
private theorem box17503_10_gram969_run0_eq : (box17503_10_gram968_left.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_10_gram969_run0 := by decide +kernel

private theorem box17503_10_gram969_run : box17503_10_gram968_left.bind (run row17503Orientation.signs 2 0x93818031) = box17503_10_gram969_run0 :=
  box17503_10_gram969_run0_eq

private def box17503_10_gram969_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram969_run0 0 0 8 10 (-111268983051704) false).map Grid.toRows)
private def box17503_10_gram969_left : Option (Grid 11) := box17503_10_gram969_leftRows.map Grid.ofRows
private theorem box17503_10_gram969_left_eq : splitChild? row17503Orientation.signs box17503_10_gram969_run0 0 0 8 10 (-111268983051704) false = box17503_10_gram969_left := by decide +kernel

private def box17503_10_gram969_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram969_run0 0 0 8 10 (-111268983051704) true).map Grid.toRows)
private def box17503_10_gram969_right : Option (Grid 11) := box17503_10_gram969_rightRows.map Grid.ofRows
private theorem box17503_10_gram969_right_eq : splitChild? row17503Orientation.signs box17503_10_gram969_run0 0 0 8 10 (-111268983051704) true = box17503_10_gram969_right := by decide +kernel

private def box17503_10_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram969_left.bind (run row17503Orientation.signs 4 0x9381903153a891a8))).map Grid.toRows)
private def box17503_10_gram970_run0 : Option (Grid 11) := box17503_10_gram970_run0Rows.map Grid.ofRows
private theorem box17503_10_gram970_run0_eq : (box17503_10_gram969_left.bind (run row17503Orientation.signs 4 0x9381903153a891a8)) = box17503_10_gram970_run0 := by decide +kernel

private theorem box17503_10_gram970_run : box17503_10_gram969_left.bind (run row17503Orientation.signs 4 0x9381903153a891a8) = box17503_10_gram970_run0 :=
  box17503_10_gram970_run0_eq

private def box17503_10_gram970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram970_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram970_left : Option (Grid 11) := box17503_10_gram970_leftRows.map Grid.ofRows
private theorem box17503_10_gram970_left_eq : splitChild? row17503Orientation.signs box17503_10_gram970_run0 0 0 1 10 (136319630653016) false = box17503_10_gram970_left := by decide +kernel

private def box17503_10_gram970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram970_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram970_right : Option (Grid 11) := box17503_10_gram970_rightRows.map Grid.ofRows
private theorem box17503_10_gram970_right_eq : splitChild? row17503Orientation.signs box17503_10_gram970_run0 0 0 1 10 (136319630653016) true = box17503_10_gram970_right := by decide +kernel

private def box17503_10_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram970_left.bind (run row17503Orientation.signs 8 0x95a86194954354a1438164a953a851a884a1a371a941))).map Grid.toRows)
private def box17503_10_gram971_run0 : Option (Grid 11) := box17503_10_gram971_run0Rows.map Grid.ofRows
private theorem box17503_10_gram971_run0_eq : (box17503_10_gram970_left.bind (run row17503Orientation.signs 8 0x95a86194954354a1438164a953a851a884a1a371a941)) = box17503_10_gram971_run0 := by decide +kernel

private def box17503_10_gram971_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram971_run0.bind (run row17503Orientation.signs 3 0x95a861949543))).map Grid.toRows)
private def box17503_10_gram971_run8 : Option (Grid 11) := box17503_10_gram971_run8Rows.map Grid.ofRows
private theorem box17503_10_gram971_run8_eq : (box17503_10_gram971_run0.bind (run row17503Orientation.signs 3 0x95a861949543)) = box17503_10_gram971_run8 := by decide +kernel

private theorem box17503_10_gram971_run : box17503_10_gram970_left.bind (run row17503Orientation.signs 11 0x95a86194954354a1438164a953a851a884a1a371a941) = box17503_10_gram971_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x95a86194954354a1438164a953a851a884a1a371a941 box17503_10_gram971_run0_eq (box17503_10_gram971_run8_eq)

private def box17503_10_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram971_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram971_left : Option (Grid 11) := box17503_10_gram971_leftRows.map Grid.ofRows
private theorem box17503_10_gram971_left_eq : splitChild? row17503Orientation.signs box17503_10_gram971_run8 0 0 1 8 (162490318342379) false = box17503_10_gram971_left := by decide +kernel

private def box17503_10_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram971_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram971_right : Option (Grid 11) := box17503_10_gram971_rightRows.map Grid.ofRows
private theorem box17503_10_gram971_right_eq : splitChild? row17503Orientation.signs box17503_10_gram971_run8 0 0 1 8 (162490318342379) true = box17503_10_gram971_right := by decide +kernel

private def box17503_10_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram971_left.bind (run row17503Orientation.signs 8 0x97a175a1978170815198718387a190818031))).map Grid.toRows)
private def box17503_10_gram972_run0 : Option (Grid 11) := box17503_10_gram972_run0Rows.map Grid.ofRows
private theorem box17503_10_gram972_run0_eq : (box17503_10_gram971_left.bind (run row17503Orientation.signs 8 0x97a175a1978170815198718387a190818031)) = box17503_10_gram972_run0 := by decide +kernel

private def box17503_10_gram972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram972_run0.bind (run row17503Orientation.signs 1 0x97a1))).map Grid.toRows)
private def box17503_10_gram972_run8 : Option (Grid 11) := box17503_10_gram972_run8Rows.map Grid.ofRows
private theorem box17503_10_gram972_run8_eq : (box17503_10_gram972_run0.bind (run row17503Orientation.signs 1 0x97a1)) = box17503_10_gram972_run8 := by decide +kernel

private theorem box17503_10_gram972_run : box17503_10_gram971_left.bind (run row17503Orientation.signs 9 0x97a175a1978170815198718387a190818031) = box17503_10_gram972_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x97a175a1978170815198718387a190818031 box17503_10_gram972_run0_eq (box17503_10_gram972_run8_eq)

private def box17503_10_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram972_run8 0 0 8 10 (-117531644952033) false).map Grid.toRows)
private def box17503_10_gram972_left : Option (Grid 11) := box17503_10_gram972_leftRows.map Grid.ofRows
private theorem box17503_10_gram972_left_eq : splitChild? row17503Orientation.signs box17503_10_gram972_run8 0 0 8 10 (-117531644952033) false = box17503_10_gram972_left := by decide +kernel

private def box17503_10_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram972_run8 0 0 8 10 (-117531644952033) true).map Grid.toRows)
private def box17503_10_gram972_right : Option (Grid 11) := box17503_10_gram972_rightRows.map Grid.ofRows
private theorem box17503_10_gram972_right_eq : splitChild? row17503Orientation.signs box17503_10_gram972_run8 0 0 8 10 (-117531644952033) true = box17503_10_gram972_right := by decide +kernel

private def box17503_10_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram972_left.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a851a8718387a184a170a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram973_run0 : Option (Grid 11) := box17503_10_gram973_run0Rows.map Grid.ofRows
private theorem box17503_10_gram973_run0_eq : (box17503_10_gram972_left.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a851a8718387a184a170a140a1a381a081)) = box17503_10_gram973_run0 := by decide +kernel

private def box17503_10_gram973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram973_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a8))).map Grid.toRows)
private def box17503_10_gram973_run8 : Option (Grid 11) := box17503_10_gram973_run8Rows.map Grid.ofRows
private theorem box17503_10_gram973_run8_eq : (box17503_10_gram973_run0.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a8)) = box17503_10_gram973_run8 := by decide +kernel

private def box17503_10_gram973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram973_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671))).map Grid.toRows)
private def box17503_10_gram973_run16 : Option (Grid 11) := box17503_10_gram973_run16Rows.map Grid.ofRows
private theorem box17503_10_gram973_run16_eq : (box17503_10_gram973_run8.bind (run row17503Orientation.signs 8 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671)) = box17503_10_gram973_run16 := by decide +kernel

private def box17503_10_gram973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram973_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619460846052657172514031869064802150))).map Grid.toRows)
private def box17503_10_gram973_run24 : Option (Grid 11) := box17503_10_gram973_run24Rows.map Grid.ofRows
private theorem box17503_10_gram973_run24_eq : (box17503_10_gram973_run16.bind (run row17503Orientation.signs 8 0x4210409621769076619460846052657172514031869064802150)) = box17503_10_gram973_run24 := by decide +kernel

private def box17503_10_gram973_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram973_run24.bind (run row17503Orientation.signs 5 0x42104096217690766194))).map Grid.toRows)
private def box17503_10_gram973_run32 : Option (Grid 11) := box17503_10_gram973_run32Rows.map Grid.ofRows
private theorem box17503_10_gram973_run32_eq : (box17503_10_gram973_run24.bind (run row17503Orientation.signs 5 0x42104096217690766194)) = box17503_10_gram973_run32 := by decide +kernel

private theorem box17503_10_gram973_run : box17503_10_gram972_left.bind (run row17503Orientation.signs 37 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a851a8718387a184a170a140a1a381a081) = box17503_10_gram973_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a851a8718387a184a170a140a1a381a081 box17503_10_gram973_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a8 box17503_10_gram973_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671 box17503_10_gram973_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409621769076619460846052657172514031869064802150 box17503_10_gram973_run24_eq (box17503_10_gram973_run32_eq))))

def box17503_10_gram973 : Tree 11 := .close 37 0x42104096217690766194608460526571725140318690648021506120509890766194605297a175a18671657143514251503195a853a891a861a851a8718387a184a170a140a1a381a081
private theorem box17503_10_gram973_checked : box17503_10_gram973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram972_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram973_run (by decide +kernel)

private def box17503_10_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram972_right.bind (run row17503Orientation.signs 8 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a14381408186716571503153a861a851a884a1a381))).map Grid.toRows)
private def box17503_10_gram974_run0 : Option (Grid 11) := box17503_10_gram974_run0Rows.map Grid.ofRows
private theorem box17503_10_gram974_run0_eq : (box17503_10_gram972_right.bind (run row17503Orientation.signs 8 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a14381408186716571503153a861a851a884a1a381)) = box17503_10_gram974_run0 := by decide +kernel

private def box17503_10_gram974_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram974_run0.bind (run row17503Orientation.signs 8 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a143814081))).map Grid.toRows)
private def box17503_10_gram974_run8 : Option (Grid 11) := box17503_10_gram974_run8Rows.map Grid.ofRows
private theorem box17503_10_gram974_run8_eq : (box17503_10_gram974_run0.bind (run row17503Orientation.signs 8 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a143814081)) = box17503_10_gram974_run8 := by decide +kernel

private def box17503_10_gram974_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram974_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571648061206194605265717251))).map Grid.toRows)
private def box17503_10_gram974_run16 : Option (Grid 11) := box17503_10_gram974_run16Rows.map Grid.ofRows
private theorem box17503_10_gram974_run16_eq : (box17503_10_gram974_run8.bind (run row17503Orientation.signs 8 0x51205098217690766194615260526571648061206194605265717251)) = box17503_10_gram974_run16 := by decide +kernel

private def box17503_10_gram974_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram974_run16.bind (run row17503Orientation.signs 6 0x512050982176907661946152))).map Grid.toRows)
private def box17503_10_gram974_run24 : Option (Grid 11) := box17503_10_gram974_run24Rows.map Grid.ofRows
private theorem box17503_10_gram974_run24_eq : (box17503_10_gram974_run16.bind (run row17503Orientation.signs 6 0x512050982176907661946152)) = box17503_10_gram974_run24 := by decide +kernel

private theorem box17503_10_gram974_run : box17503_10_gram972_right.bind (run row17503Orientation.signs 30 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a14381408186716571503153a861a851a884a1a381) = box17503_10_gram974_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a14381408186716571503153a861a851a884a1a381 box17503_10_gram974_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a143814081 box17503_10_gram974_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x51205098217690766194615260526571648061206194605265717251 box17503_10_gram974_run16_eq (box17503_10_gram974_run24_eq)))

def box17503_10_gram974 : Tree 11 := .close 30 0x512050982176907661946152605265716480612061946052657172516480215061205043605254a14381408186716571503153a861a851a884a1a381
private theorem box17503_10_gram974_checked : box17503_10_gram974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram972_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram974_run (by decide +kernel)

def box17503_10_gram972 : Tree 11 := .split 9 0x97a175a1978170815198718387a190818031 8 10 (-117531644952033) box17503_10_gram973 box17503_10_gram974
private theorem box17503_10_gram972_checked : box17503_10_gram972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram971_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram972_run box17503_10_gram972_left_eq box17503_10_gram972_right_eq box17503_10_gram973_checked box17503_10_gram974_checked

private def box17503_10_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram971_right.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a861a851a85198718387a184a1a981a381))).map Grid.toRows)
private def box17503_10_gram975_run0 : Option (Grid 11) := box17503_10_gram975_run0Rows.map Grid.ofRows
private theorem box17503_10_gram975_run0_eq : (box17503_10_gram971_right.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a861a851a85198718387a184a1a981a381)) = box17503_10_gram975_run0 := by decide +kernel

private def box17503_10_gram975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram975_run0.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a8))).map Grid.toRows)
private def box17503_10_gram975_run8 : Option (Grid 11) := box17503_10_gram975_run8Rows.map Grid.ofRows
private theorem box17503_10_gram975_run8_eq : (box17503_10_gram975_run0.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a8)) = box17503_10_gram975_run8 := by decide +kernel

private def box17503_10_gram975_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram975_run8.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a851986194))).map Grid.toRows)
private def box17503_10_gram975_run16 : Option (Grid 11) := box17503_10_gram975_run16Rows.map Grid.ofRows
private theorem box17503_10_gram975_run16_eq : (box17503_10_gram975_run8.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a851986194)) = box17503_10_gram975_run16 := by decide +kernel

private def box17503_10_gram975_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram975_run16.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571))).map Grid.toRows)
private def box17503_10_gram975_run24 : Option (Grid 11) := box17503_10_gram975_run24Rows.map Grid.ofRows
private theorem box17503_10_gram975_run24_eq : (box17503_10_gram975_run16.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571)) = box17503_10_gram975_run24 := by decide +kernel

private def box17503_10_gram975_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram975_run24.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130))).map Grid.toRows)
private def box17503_10_gram975_run32 : Option (Grid 11) := box17503_10_gram975_run32Rows.map Grid.ofRows
private theorem box17503_10_gram975_run32_eq : (box17503_10_gram975_run24.bind (run row17503Orientation.signs 8 0x32103276217663946194615265714351725164802130)) = box17503_10_gram975_run32 := by decide +kernel

private def box17503_10_gram975_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram975_run32.bind (run row17503Orientation.signs 3 0x321032762176))).map Grid.toRows)
private def box17503_10_gram975_run40 : Option (Grid 11) := box17503_10_gram975_run40Rows.map Grid.ofRows
private theorem box17503_10_gram975_run40_eq : (box17503_10_gram975_run32.bind (run row17503Orientation.signs 3 0x321032762176)) = box17503_10_gram975_run40 := by decide +kernel

private theorem box17503_10_gram975_run : box17503_10_gram971_right.bind (run row17503Orientation.signs 43 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a861a851a85198718387a184a1a981a381) = box17503_10_gram975_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a861a851a85198718387a184a1a981a381 box17503_10_gram975_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a8 box17503_10_gram975_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a851986194 box17503_10_gram975_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571 box17503_10_gram975_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x32103276217663946194615265714351725164802130 box17503_10_gram975_run32_eq (box17503_10_gram975_run40_eq)))))

def box17503_10_gram975 : Tree 11 := .close 43 0x32103276217663946194615265714351725164802130519832956194605254a192a186716571a25150314031215064a995a85198619475a193814381a941503164a953a891a861a851a85198718387a184a1a981a381
private theorem box17503_10_gram975_checked : box17503_10_gram975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram971_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram975_run (by decide +kernel)

def box17503_10_gram971 : Tree 11 := .split 11 0x95a86194954354a1438164a953a851a884a1a371a941 1 8 (162490318342379) box17503_10_gram972 box17503_10_gram975
private theorem box17503_10_gram971_checked : box17503_10_gram971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram970_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram971_run box17503_10_gram971_left_eq box17503_10_gram971_right_eq box17503_10_gram972_checked box17503_10_gram975_checked

private def box17503_10_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram970_right.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a495a3718387a184a140a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram976_run0 : Option (Grid 11) := box17503_10_gram976_run0Rows.map Grid.ofRows
private theorem box17503_10_gram976_run0_eq : (box17503_10_gram970_right.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a495a3718387a184a140a1a381a081a941)) = box17503_10_gram976_run0 := by decide +kernel

private def box17503_10_gram976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a4))).map Grid.toRows)
private def box17503_10_gram976_run8 : Option (Grid 11) := box17503_10_gram976_run8Rows.map Grid.ofRows
private theorem box17503_10_gram976_run8_eq : (box17503_10_gram976_run0.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a4)) = box17503_10_gram976_run8 := by decide +kernel

private def box17503_10_gram976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a8))).map Grid.toRows)
private def box17503_10_gram976_run16 : Option (Grid 11) := box17503_10_gram976_run16Rows.map Grid.ofRows
private theorem box17503_10_gram976_run16_eq : (box17503_10_gram976_run8.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a8)) = box17503_10_gram976_run16 := by decide +kernel

private def box17503_10_gram976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run16.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a186715031))).map Grid.toRows)
private def box17503_10_gram976_run24 : Option (Grid 11) := box17503_10_gram976_run24Rows.map Grid.ofRows
private theorem box17503_10_gram976_run24_eq : (box17503_10_gram976_run16.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a186715031)) = box17503_10_gram976_run24 := by decide +kernel

private def box17503_10_gram976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67161808630613063105098619460849062605265718690648061306310509863946194608490626052867165716480619460846052))).map Grid.toRows)
private def box17503_10_gram976_run32 : Option (Grid 11) := box17503_10_gram976_run32Rows.map Grid.ofRows
private theorem box17503_10_gram976_run32_eq : (box17503_10_gram976_run24.bind (run row17503Orientation.signs 8 0x605265a16081a67161808630613063105098619460849062605265718690648061306310509863946194608490626052867165716480619460846052)) = box17503_10_gram976_run32 := by decide +kernel

private def box17503_10_gram976_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run32.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084))).map Grid.toRows)
private def box17503_10_gram976_run40 : Option (Grid 11) := box17503_10_gram976_run40Rows.map Grid.ofRows
private theorem box17503_10_gram976_run40_eq : (box17503_10_gram976_run32.bind (run row17503Orientation.signs 8 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084)) = box17503_10_gram976_run40 := by decide +kernel

private def box17503_10_gram976_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run40.bind (run row17503Orientation.signs 8 0x605265a16081a6716180863061306310509861946084906260526571))).map Grid.toRows)
private def box17503_10_gram976_run48 : Option (Grid 11) := box17503_10_gram976_run48Rows.map Grid.ofRows
private theorem box17503_10_gram976_run48_eq : (box17503_10_gram976_run40.bind (run row17503Orientation.signs 8 0x605265a16081a6716180863061306310509861946084906260526571)) = box17503_10_gram976_run48 := by decide +kernel

private def box17503_10_gram976_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram976_run48.bind (run row17503Orientation.signs 6 0x605265a16081a67161808630))).map Grid.toRows)
private def box17503_10_gram976_run56 : Option (Grid 11) := box17503_10_gram976_run56Rows.map Grid.ofRows
private theorem box17503_10_gram976_run56_eq : (box17503_10_gram976_run48.bind (run row17503Orientation.signs 6 0x605265a16081a67161808630)) = box17503_10_gram976_run56 := by decide +kernel

private theorem box17503_10_gram976_run : box17503_10_gram970_right.bind (run row17503Orientation.signs 62 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a495a3718387a184a140a1a381a081a941) = box17503_10_gram976_run56 :=
  run_from_eq row17503Orientation.signs 8 54 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a495a3718387a184a140a1a381a081a941 box17503_10_gram976_run0_eq (run_from_eq row17503Orientation.signs 8 46 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a4 box17503_10_gram976_run8_eq (run_from_eq row17503Orientation.signs 8 38 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a8 box17503_10_gram976_run16_eq (run_from_eq row17503Orientation.signs 8 30 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a186715031 box17503_10_gram976_run24_eq (run_from_eq row17503Orientation.signs 8 22 0x605265a16081a67161808630613063105098619460849062605265718690648061306310509863946194608490626052867165716480619460846052 box17503_10_gram976_run32_eq (run_from_eq row17503Orientation.signs 8 14 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084 box17503_10_gram976_run40_eq (run_from_eq row17503Orientation.signs 8 6 0x605265a16081a6716180863061306310509861946084906260526571 box17503_10_gram976_run48_eq (box17503_10_gram976_run56_eq)))))))

def box17503_10_gram976 : Tree 11 := .close 62 0x605265a16081a671618086306130631050986194608490626052657186906480613063105098639461946084906260528671657164806194608460524351648065986084605254a1867150316598519892856194903164a961a995a853a884919381a94175a891a886a791a495a3718387a184a140a1a381a081a941
private theorem box17503_10_gram976_checked : box17503_10_gram976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram970_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram976_run (by decide +kernel)

def box17503_10_gram970 : Tree 11 := .split 4 0x9381903153a891a8 1 10 (136319630653016) box17503_10_gram971 box17503_10_gram976
private theorem box17503_10_gram970_checked : box17503_10_gram970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram969_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram970_run box17503_10_gram970_left_eq box17503_10_gram970_right_eq box17503_10_gram971_checked box17503_10_gram976_checked

private def box17503_10_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram969_right.bind (run row17503Orientation.signs 3 0x903175a891a8))).map Grid.toRows)
private def box17503_10_gram977_run0 : Option (Grid 11) := box17503_10_gram977_run0Rows.map Grid.ofRows
private theorem box17503_10_gram977_run0_eq : (box17503_10_gram969_right.bind (run row17503Orientation.signs 3 0x903175a891a8)) = box17503_10_gram977_run0 := by decide +kernel

private theorem box17503_10_gram977_run : box17503_10_gram969_right.bind (run row17503Orientation.signs 3 0x903175a891a8) = box17503_10_gram977_run0 :=
  box17503_10_gram977_run0_eq

private def box17503_10_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram977_run0 0 0 1 10 (136319630653016) false).map Grid.toRows)
private def box17503_10_gram977_left : Option (Grid 11) := box17503_10_gram977_leftRows.map Grid.ofRows
private theorem box17503_10_gram977_left_eq : splitChild? row17503Orientation.signs box17503_10_gram977_run0 0 0 1 10 (136319630653016) false = box17503_10_gram977_left := by decide +kernel

private def box17503_10_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram977_run0 0 0 1 10 (136319630653016) true).map Grid.toRows)
private def box17503_10_gram977_right : Option (Grid 11) := box17503_10_gram977_rightRows.map Grid.ofRows
private theorem box17503_10_gram977_right_eq : splitChild? row17503Orientation.signs box17503_10_gram977_run0 0 0 1 10 (136319630653016) true = box17503_10_gram977_right := by decide +kernel

private def box17503_10_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram977_left.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_10_gram978_run0 : Option (Grid 11) := box17503_10_gram978_run0Rows.map Grid.ofRows
private theorem box17503_10_gram978_run0_eq : (box17503_10_gram977_left.bind (run row17503Orientation.signs 1 0xa941)) = box17503_10_gram978_run0 := by decide +kernel

private theorem box17503_10_gram978_run : box17503_10_gram977_left.bind (run row17503Orientation.signs 1 0xa941) = box17503_10_gram978_run0 :=
  box17503_10_gram978_run0_eq

private def box17503_10_gram978_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram978_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram978_left : Option (Grid 11) := box17503_10_gram978_leftRows.map Grid.ofRows
private theorem box17503_10_gram978_left_eq : splitChild? row17503Orientation.signs box17503_10_gram978_run0 0 0 1 8 (162490318342379) false = box17503_10_gram978_left := by decide +kernel

private def box17503_10_gram978_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram978_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram978_right : Option (Grid 11) := box17503_10_gram978_rightRows.map Grid.ofRows
private theorem box17503_10_gram978_right_eq : splitChild? row17503Orientation.signs box17503_10_gram978_run0 0 0 1 8 (162490318342379) true = box17503_10_gram978_right := by decide +kernel

private def box17503_10_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram978_left.bind (run row17503Orientation.signs 8 0x82a07451a251215050a8954375a154a140a14381a081a03153a851a884a1a3818031))).map Grid.toRows)
private def box17503_10_gram979_run0 : Option (Grid 11) := box17503_10_gram979_run0Rows.map Grid.ofRows
private theorem box17503_10_gram979_run0_eq : (box17503_10_gram978_left.bind (run row17503Orientation.signs 8 0x82a07451a251215050a8954375a154a140a14381a081a03153a851a884a1a3818031)) = box17503_10_gram979_run0 := by decide +kernel

private def box17503_10_gram979_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram979_run0.bind (run row17503Orientation.signs 8 0x82a07451a251215050a8954375a154a140a1))).map Grid.toRows)
private def box17503_10_gram979_run8 : Option (Grid 11) := box17503_10_gram979_run8Rows.map Grid.ofRows
private theorem box17503_10_gram979_run8_eq : (box17503_10_gram979_run0.bind (run row17503Orientation.signs 8 0x82a07451a251215050a8954375a154a140a1)) = box17503_10_gram979_run8 := by decide +kernel

private def box17503_10_gram979_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram979_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_10_gram979_run16 : Option (Grid 11) := box17503_10_gram979_run16Rows.map Grid.ofRows
private theorem box17503_10_gram979_run16_eq : (box17503_10_gram979_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_10_gram979_run16 := by decide +kernel

private theorem box17503_10_gram979_run : box17503_10_gram978_left.bind (run row17503Orientation.signs 17 0x82a07451a251215050a8954375a154a140a14381a081a03153a851a884a1a3818031) = box17503_10_gram979_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a07451a251215050a8954375a154a140a14381a081a03153a851a884a1a3818031 box17503_10_gram979_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a07451a251215050a8954375a154a140a1 box17503_10_gram979_run8_eq (box17503_10_gram979_run16_eq))

private def box17503_10_gram979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram979_run16 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram979_left : Option (Grid 11) := box17503_10_gram979_leftRows.map Grid.ofRows
private theorem box17503_10_gram979_left_eq : splitChild? row17503Orientation.signs box17503_10_gram979_run16 0 0 8 10 (-105006321151376) false = box17503_10_gram979_left := by decide +kernel

private def box17503_10_gram979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram979_run16 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram979_right : Option (Grid 11) := box17503_10_gram979_rightRows.map Grid.ofRows
private theorem box17503_10_gram979_right_eq : splitChild? row17503Orientation.signs box17503_10_gram979_run16 0 0 8 10 (-105006321151376) true = box17503_10_gram979_right := by decide +kernel

private def box17503_10_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram979_left.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a891a851a8a285718387a184a1a381a081))).map Grid.toRows)
private def box17503_10_gram980_run0 : Option (Grid 11) := box17503_10_gram980_run0Rows.map Grid.ofRows
private theorem box17503_10_gram980_run0_eq : (box17503_10_gram979_left.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a891a851a8a285718387a184a1a381a081)) = box17503_10_gram980_run0 := by decide +kernel

private def box17503_10_gram980_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run0.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a8))).map Grid.toRows)
private def box17503_10_gram980_run8 : Option (Grid 11) := box17503_10_gram980_run8Rows.map Grid.ofRows
private theorem box17503_10_gram980_run8_eq : (box17503_10_gram980_run0.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a8)) = box17503_10_gram980_run8 := by decide +kernel

private def box17503_10_gram980_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run8.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a943))).map Grid.toRows)
private def box17503_10_gram980_run16 : Option (Grid 11) := box17503_10_gram980_run16Rows.map Grid.ofRows
private theorem box17503_10_gram980_run16_eq : (box17503_10_gram980_run8.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a943)) = box17503_10_gram980_run16 := by decide +kernel

private def box17503_10_gram980_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run16.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a25132519180213032109052))).map Grid.toRows)
private def box17503_10_gram980_run24 : Option (Grid 11) := box17503_10_gram980_run24Rows.map Grid.ofRows
private theorem box17503_10_gram980_run24_eq : (box17503_10_gram980_run16.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a25132519180213032109052)) = box17503_10_gram980_run24 := by decide +kernel

private def box17503_10_gram980_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run24.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210))).map Grid.toRows)
private def box17503_10_gram980_run32 : Option (Grid 11) := box17503_10_gram980_run32Rows.map Grid.ofRows
private theorem box17503_10_gram980_run32_eq : (box17503_10_gram980_run24.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210)) = box17503_10_gram980_run32 := by decide +kernel

private def box17503_10_gram980_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run32.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1))).map Grid.toRows)
private def box17503_10_gram980_run40 : Option (Grid 11) := box17503_10_gram980_run40Rows.map Grid.ofRows
private theorem box17503_10_gram980_run40_eq : (box17503_10_gram980_run32.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1)) = box17503_10_gram980_run40 := by decide +kernel

private def box17503_10_gram980_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run40.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a941))).map Grid.toRows)
private def box17503_10_gram980_run48 : Option (Grid 11) := box17503_10_gram980_run48Rows.map Grid.ofRows
private theorem box17503_10_gram980_run48_eq : (box17503_10_gram980_run40.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a941)) = box17503_10_gram980_run48 := by decide +kernel

private def box17503_10_gram980_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run48.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762))).map Grid.toRows)
private def box17503_10_gram980_run56 : Option (Grid 11) := box17503_10_gram980_run56Rows.map Grid.ofRows
private theorem box17503_10_gram980_run56_eq : (box17503_10_gram980_run48.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762)) = box17503_10_gram980_run56 := by decide +kernel

private def box17503_10_gram980_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run56.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a94182319180))).map Grid.toRows)
private def box17503_10_gram980_run64 : Option (Grid 11) := box17503_10_gram980_run64Rows.map Grid.ofRows
private theorem box17503_10_gram980_run64_eq : (box17503_10_gram980_run56.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a94182319180)) = box17503_10_gram980_run64 := by decide +kernel

private def box17503_10_gram980_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run64.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372))).map Grid.toRows)
private def box17503_10_gram980_run72 : Option (Grid 11) := box17503_10_gram980_run72Rows.map Grid.ofRows
private theorem box17503_10_gram980_run72_eq : (box17503_10_gram980_run64.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372)) = box17503_10_gram980_run72 := by decide +kernel

private def box17503_10_gram980_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run72.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a9519840984276))).map Grid.toRows)
private def box17503_10_gram980_run80 : Option (Grid 11) := box17503_10_gram980_run80Rows.map Grid.ofRows
private theorem box17503_10_gram980_run80_eq : (box17503_10_gram980_run72.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a9519840984276)) = box17503_10_gram980_run80 := by decide +kernel

private def box17503_10_gram980_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run80.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a241652184908240))).map Grid.toRows)
private def box17503_10_gram980_run88 : Option (Grid 11) := box17503_10_gram980_run88Rows.map Grid.ofRows
private theorem box17503_10_gram980_run88_eq : (box17503_10_gram980_run80.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a241652184908240)) = box17503_10_gram980_run88 := by decide +kernel

private def box17503_10_gram980_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run88.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a14381))).map Grid.toRows)
private def box17503_10_gram980_run96 : Option (Grid 11) := box17503_10_gram980_run96Rows.map Grid.ofRows
private theorem box17503_10_gram980_run96_eq : (box17503_10_gram980_run88.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052654263426432703254a192a142a14381)) = box17503_10_gram980_run96 := by decide +kernel

private def box17503_10_gram980_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run96.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052))).map Grid.toRows)
private def box17503_10_gram980_run104 : Option (Grid 11) := box17503_10_gram980_run104Rows.map Grid.ofRows
private theorem box17503_10_gram980_run104_eq : (box17503_10_gram980_run96.bind (run row17503Orientation.signs 8 0x20636043649260926082408263726072846286529052)) = box17503_10_gram980_run104 := by decide +kernel

private def box17503_10_gram980_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram980_run104.bind (run row17503Orientation.signs 3 0x206360436492))).map Grid.toRows)
private def box17503_10_gram980_run112 : Option (Grid 11) := box17503_10_gram980_run112Rows.map Grid.ofRows
private theorem box17503_10_gram980_run112_eq : (box17503_10_gram980_run104.bind (run row17503Orientation.signs 3 0x206360436492)) = box17503_10_gram980_run112 := by decide +kernel

private theorem box17503_10_gram980_run : box17503_10_gram979_left.bind (run row17503Orientation.signs 115 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a891a851a8a285718387a184a1a381a081) = box17503_10_gram980_run112 :=
  run_from_eq row17503Orientation.signs 8 107 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a891a851a8a285718387a184a1a381a081 box17503_10_gram980_run0_eq (run_from_eq row17503Orientation.signs 8 99 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a8 box17503_10_gram980_run8_eq (run_from_eq row17503Orientation.signs 8 91 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a943 box17503_10_gram980_run16_eq (run_from_eq row17503Orientation.signs 8 83 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a25132519180213032109052 box17503_10_gram980_run24_eq (run_from_eq row17503Orientation.signs 8 75 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210 box17503_10_gram980_run32_eq (run_from_eq row17503Orientation.signs 8 67 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1 box17503_10_gram980_run40_eq (run_from_eq row17503Orientation.signs 8 59 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a941 box17503_10_gram980_run48_eq (run_from_eq row17503Orientation.signs 8 51 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762 box17503_10_gram980_run56_eq (run_from_eq row17503Orientation.signs 8 43 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a94182319180 box17503_10_gram980_run64_eq (run_from_eq row17503Orientation.signs 8 35 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372 box17503_10_gram980_run72_eq (run_from_eq row17503Orientation.signs 8 27 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a9519840984276 box17503_10_gram980_run80_eq (run_from_eq row17503Orientation.signs 8 19 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a241652184908240 box17503_10_gram980_run88_eq (run_from_eq row17503Orientation.signs 8 11 0x20636043649260926082408263726072846286529052654263426432703254a192a142a14381 box17503_10_gram980_run96_eq (run_from_eq row17503Orientation.signs 8 3 0x20636043649260926082408263726072846286529052 box17503_10_gram980_run104_eq (box17503_10_gram980_run112_eq))))))))))))))

def box17503_10_gram980 : Tree 11 := .close 115 0x20636043649260926082408263726072846286529052654263426432703254a192a142a143813281726164517251a24165218490824021306120321082a932a95198409842768295a28561947183645390a265926372905292a142a193817251a941823191802130321032a995a8729687a5a2859762905297a175a174a192a193817251a9418231918021303210a2857183905292a1a25142513251a9418231918021303210905292a1a2513251918021303210905292a1a25132512130321095a887a5a94375a154a1938143819081325121a053a891a851a8a285718387a184a1a381a081
private theorem box17503_10_gram980_checked : box17503_10_gram980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram979_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram980_run (by decide +kernel)

private def box17503_10_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram979_right.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a9439381438182a091a8a28584a1a381a081))).map Grid.toRows)
private def box17503_10_gram981_run0 : Option (Grid 11) := box17503_10_gram981_run0Rows.map Grid.ofRows
private theorem box17503_10_gram981_run0_eq : (box17503_10_gram979_right.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a9439381438182a091a8a28584a1a381a081)) = box17503_10_gram981_run0 := by decide +kernel

private def box17503_10_gram981_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram981_run0.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a943))).map Grid.toRows)
private def box17503_10_gram981_run8 : Option (Grid 11) := box17503_10_gram981_run8Rows.map Grid.ofRows
private theorem box17503_10_gram981_run8_eq : (box17503_10_gram981_run0.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a943)) = box17503_10_gram981_run8 := by decide +kernel

private def box17503_10_gram981_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram981_run8.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a9419180))).map Grid.toRows)
private def box17503_10_gram981_run16 : Option (Grid 11) := box17503_10_gram981_run16Rows.map Grid.ofRows
private theorem box17503_10_gram981_run16_eq : (box17503_10_gram981_run8.bind (run row17503Orientation.signs 8 0xa194a980918090a2905292a1a9419180213032a88295905295a8a9419180)) = box17503_10_gram981_run16 := by decide +kernel

private def box17503_10_gram981_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram981_run16.bind (run row17503Orientation.signs 7 0xa194a980918090a2905292a1a941))).map Grid.toRows)
private def box17503_10_gram981_run24 : Option (Grid 11) := box17503_10_gram981_run24Rows.map Grid.ofRows
private theorem box17503_10_gram981_run24_eq : (box17503_10_gram981_run16.bind (run row17503Orientation.signs 7 0xa194a980918090a2905292a1a941)) = box17503_10_gram981_run24 := by decide +kernel

private theorem box17503_10_gram981_run : box17503_10_gram979_right.bind (run row17503Orientation.signs 31 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a9439381438182a091a8a28584a1a381a081) = box17503_10_gram981_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a9439381438182a091a8a28584a1a381a081 box17503_10_gram981_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a943 box17503_10_gram981_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa194a980918090a2905292a1a9419180213032a88295905295a8a9419180 box17503_10_gram981_run16_eq (box17503_10_gram981_run24_eq)))

def box17503_10_gram981 : Tree 11 := .close 31 0xa194a980918090a2905292a1a9419180213032a88295905295a8a94191803210905292a1908121a095a8a285a9439381438182a091a8a28584a1a381a081
private theorem box17503_10_gram981_checked : box17503_10_gram981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram979_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram981_run (by decide +kernel)

def box17503_10_gram979 : Tree 11 := .split 17 0x82a07451a251215050a8954375a154a140a14381a081a03153a851a884a1a3818031 8 10 (-105006321151376) box17503_10_gram980 box17503_10_gram981
private theorem box17503_10_gram979_checked : box17503_10_gram979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram978_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram979_run box17503_10_gram979_left_eq box17503_10_gram979_right_eq box17503_10_gram980_checked box17503_10_gram981_checked

private def box17503_10_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram978_right.bind (run row17503Orientation.signs 8 0x64a95198954354a1938143819081a94153a891a851a884a1a3818031))).map Grid.toRows)
private def box17503_10_gram982_run0 : Option (Grid 11) := box17503_10_gram982_run0Rows.map Grid.ofRows
private theorem box17503_10_gram982_run0_eq : (box17503_10_gram978_right.bind (run row17503Orientation.signs 8 0x64a95198954354a1938143819081a94153a891a851a884a1a3818031)) = box17503_10_gram982_run0 := by decide +kernel

private def box17503_10_gram982_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram982_run0.bind (run row17503Orientation.signs 6 0x64a95198954354a193814381))).map Grid.toRows)
private def box17503_10_gram982_run8 : Option (Grid 11) := box17503_10_gram982_run8Rows.map Grid.ofRows
private theorem box17503_10_gram982_run8_eq : (box17503_10_gram982_run0.bind (run row17503Orientation.signs 6 0x64a95198954354a193814381)) = box17503_10_gram982_run8 := by decide +kernel

private theorem box17503_10_gram982_run : box17503_10_gram978_right.bind (run row17503Orientation.signs 14 0x64a95198954354a1938143819081a94153a891a851a884a1a3818031) = box17503_10_gram982_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x64a95198954354a1938143819081a94153a891a851a884a1a3818031 box17503_10_gram982_run0_eq (box17503_10_gram982_run8_eq)

private def box17503_10_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram982_run8 0 0 8 10 (-105006321151376) false).map Grid.toRows)
private def box17503_10_gram982_left : Option (Grid 11) := box17503_10_gram982_leftRows.map Grid.ofRows
private theorem box17503_10_gram982_left_eq : splitChild? row17503Orientation.signs box17503_10_gram982_run8 0 0 8 10 (-105006321151376) false = box17503_10_gram982_left := by decide +kernel

private def box17503_10_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram982_run8 0 0 8 10 (-105006321151376) true).map Grid.toRows)
private def box17503_10_gram982_right : Option (Grid 11) := box17503_10_gram982_rightRows.map Grid.ofRows
private theorem box17503_10_gram982_right_eq : splitChild? row17503Orientation.signs box17503_10_gram982_run8 0 0 8 10 (-105006321151376) true = box17503_10_gram982_right := by decide +kernel

private def box17503_10_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram982_left.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a851a886a7718387a184a170a1a381a081))).map Grid.toRows)
private def box17503_10_gram983_run0 : Option (Grid 11) := box17503_10_gram983_run0Rows.map Grid.ofRows
private theorem box17503_10_gram983_run0_eq : (box17503_10_gram982_left.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a851a886a7718387a184a170a1a381a081)) = box17503_10_gram983_run0 := by decide +kernel

private def box17503_10_gram983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram983_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a8))).map Grid.toRows)
private def box17503_10_gram983_run8 : Option (Grid 11) := box17503_10_gram983_run8Rows.map Grid.ofRows
private theorem box17503_10_gram983_run8_eq : (box17503_10_gram983_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a8)) = box17503_10_gram983_run8 := by decide +kernel

private def box17503_10_gram983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram983_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a1))).map Grid.toRows)
private def box17503_10_gram983_run16 : Option (Grid 11) := box17503_10_gram983_run16Rows.map Grid.ofRows
private theorem box17503_10_gram983_run16_eq : (box17503_10_gram983_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a1)) = box17503_10_gram983_run16 := by decide +kernel

private def box17503_10_gram983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram983_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a1))).map Grid.toRows)
private def box17503_10_gram983_run24 : Option (Grid 11) := box17503_10_gram983_run24Rows.map Grid.ofRows
private theorem box17503_10_gram983_run24_eq : (box17503_10_gram983_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a1)) = box17503_10_gram983_run24 := by decide +kernel

private def box17503_10_gram983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram983_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1))).map Grid.toRows)
private def box17503_10_gram983_run32 : Option (Grid 11) := box17503_10_gram983_run32Rows.map Grid.ofRows
private theorem box17503_10_gram983_run32_eq : (box17503_10_gram983_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571869021306120907632956194605292a1)) = box17503_10_gram983_run32 := by decide +kernel

private def box17503_10_gram983_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram983_run32.bind (run row17503Orientation.signs 5 0x9062605292a160816571))).map Grid.toRows)
private def box17503_10_gram983_run40 : Option (Grid 11) := box17503_10_gram983_run40Rows.map Grid.ofRows
private theorem box17503_10_gram983_run40_eq : (box17503_10_gram983_run32.bind (run row17503Orientation.signs 5 0x9062605292a160816571)) = box17503_10_gram983_run40 := by decide +kernel

private theorem box17503_10_gram983_run : box17503_10_gram982_left.bind (run row17503Orientation.signs 45 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a851a886a7718387a184a170a1a381a081) = box17503_10_gram983_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a851a886a7718387a184a170a1a381a081 box17503_10_gram983_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a8 box17503_10_gram983_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a1 box17503_10_gram983_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a1 box17503_10_gram983_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x9062605292a160816571869021306120907632956194605292a1 box17503_10_gram983_run32_eq (box17503_10_gram983_run40_eq)))))

def box17503_10_gram983 : Tree 11 := .close 45 0x9062605292a160816571869021306120907632956194605292a1657164802130612032956194605292a16571a2514031215064a995a8619497a175a193814351a941503153a891a861a851a886a7718387a184a170a1a381a081
private theorem box17503_10_gram983_checked : box17503_10_gram983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram982_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram983_run (by decide +kernel)

private def box17503_10_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram982_right.bind (run row17503Orientation.signs 5 0x503153a891a851a8a381))).map Grid.toRows)
private def box17503_10_gram984_run0 : Option (Grid 11) := box17503_10_gram984_run0Rows.map Grid.ofRows
private theorem box17503_10_gram984_run0_eq : (box17503_10_gram982_right.bind (run row17503Orientation.signs 5 0x503153a891a851a8a381)) = box17503_10_gram984_run0 := by decide +kernel

private theorem box17503_10_gram984_run : box17503_10_gram982_right.bind (run row17503Orientation.signs 5 0x503153a891a851a8a381) = box17503_10_gram984_run0 :=
  box17503_10_gram984_run0_eq

private def box17503_10_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram984_run0 0 0 1 10 (130056968752688) false).map Grid.toRows)
private def box17503_10_gram984_left : Option (Grid 11) := box17503_10_gram984_leftRows.map Grid.ofRows
private theorem box17503_10_gram984_left_eq : splitChild? row17503Orientation.signs box17503_10_gram984_run0 0 0 1 10 (130056968752688) false = box17503_10_gram984_left := by decide +kernel

private def box17503_10_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram984_run0 0 0 1 10 (130056968752688) true).map Grid.toRows)
private def box17503_10_gram984_right : Option (Grid 11) := box17503_10_gram984_rightRows.map Grid.ofRows
private theorem box17503_10_gram984_right_eq : splitChild? row17503Orientation.signs box17503_10_gram984_run0 0 0 1 10 (130056968752688) true = box17503_10_gram984_right := by decide +kernel

private def box17503_10_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram984_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251215095a851a887a3718387a1a381a941))).map Grid.toRows)
private def box17503_10_gram985_run0 : Option (Grid 11) := box17503_10_gram985_run0Rows.map Grid.ofRows
private theorem box17503_10_gram985_run0_eq : (box17503_10_gram984_left.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251215095a851a887a3718387a1a381a941)) = box17503_10_gram985_run0 := by decide +kernel

private def box17503_10_gram985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram985_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251))).map Grid.toRows)
private def box17503_10_gram985_run8 : Option (Grid 11) := box17503_10_gram985_run8Rows.map Grid.ofRows
private theorem box17503_10_gram985_run8_eq : (box17503_10_gram985_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251)) = box17503_10_gram985_run8 := by decide +kernel

private def box17503_10_gram985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram985_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130))).map Grid.toRows)
private def box17503_10_gram985_run16 : Option (Grid 11) := box17503_10_gram985_run16Rows.map Grid.ofRows
private theorem box17503_10_gram985_run16_eq : (box17503_10_gram985_run8.bind (run row17503Orientation.signs 8 0x321032a921a99276a28597a1a25172512130)) = box17503_10_gram985_run16 := by decide +kernel

private def box17503_10_gram985_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram985_run16.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram985_run24 : Option (Grid 11) := box17503_10_gram985_run24Rows.map Grid.ofRows
private theorem box17503_10_gram985_run24_eq : (box17503_10_gram985_run16.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram985_run24 := by decide +kernel

private theorem box17503_10_gram985_run : box17503_10_gram984_left.bind (run row17503Orientation.signs 25 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251215095a851a887a3718387a1a381a941) = box17503_10_gram985_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251215095a851a887a3718387a1a381a941 box17503_10_gram985_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251 box17503_10_gram985_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x321032a921a99276a28597a1a25172512130 box17503_10_gram985_run16_eq (box17503_10_gram985_run24_eq)))

def box17503_10_gram985 : Tree 11 := .close 25 0x321032a921a99276a28597a1a25172512130321032a882a58295718375a192a1a251215095a851a887a3718387a1a381a941
private theorem box17503_10_gram985_checked : box17503_10_gram985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram984_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram985_run (by decide +kernel)

private def box17503_10_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram984_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a851a850a891a4718387a1a381a081a941))).map Grid.toRows)
private def box17503_10_gram986_run0 : Option (Grid 11) := box17503_10_gram986_run0Rows.map Grid.ofRows
private theorem box17503_10_gram986_run0_eq : (box17503_10_gram984_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a851a850a891a4718387a1a381a081a941)) = box17503_10_gram986_run0 := by decide +kernel

private def box17503_10_gram986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram986_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a8))).map Grid.toRows)
private def box17503_10_gram986_run8 : Option (Grid 11) := box17503_10_gram986_run8Rows.map Grid.ofRows
private theorem box17503_10_gram986_run8_eq : (box17503_10_gram986_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a8)) = box17503_10_gram986_run8 := by decide +kernel

private def box17503_10_gram986_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram986_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381))).map Grid.toRows)
private def box17503_10_gram986_run16 : Option (Grid 11) := box17503_10_gram986_run16Rows.map Grid.ofRows
private theorem box17503_10_gram986_run16_eq : (box17503_10_gram986_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a251725121303295619497a175a192a19381)) = box17503_10_gram986_run16 := by decide +kernel

private def box17503_10_gram986_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram986_run16.bind (run row17503Orientation.signs 7 0x321032a99276217661526571a251))).map Grid.toRows)
private def box17503_10_gram986_run24 : Option (Grid 11) := box17503_10_gram986_run24Rows.map Grid.ofRows
private theorem box17503_10_gram986_run24_eq : (box17503_10_gram986_run16.bind (run row17503Orientation.signs 7 0x321032a99276217661526571a251)) = box17503_10_gram986_run24 := by decide +kernel

private theorem box17503_10_gram986_run : box17503_10_gram984_right.bind (run row17503Orientation.signs 31 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a851a850a891a4718387a1a381a081a941) = box17503_10_gram986_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a851a850a891a4718387a1a381a081a941 box17503_10_gram986_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a8 box17503_10_gram986_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a99276217661526571a251725121303295619497a175a192a19381 box17503_10_gram986_run16_eq (box17503_10_gram986_run24_eq)))

def box17503_10_gram986 : Tree 11 := .close 31 0x321032a99276217661526571a251725121303295619497a175a192a19381a251a941215064a995a853a891a861a851a850a891a4718387a1a381a081a941
private theorem box17503_10_gram986_checked : box17503_10_gram986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram984_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram986_run (by decide +kernel)

def box17503_10_gram984 : Tree 11 := .split 5 0x503153a891a851a8a381 1 10 (130056968752688) box17503_10_gram985 box17503_10_gram986
private theorem box17503_10_gram984_checked : box17503_10_gram984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram982_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram984_run box17503_10_gram984_left_eq box17503_10_gram984_right_eq box17503_10_gram985_checked box17503_10_gram986_checked

def box17503_10_gram982 : Tree 11 := .split 14 0x64a95198954354a1938143819081a94153a891a851a884a1a3818031 8 10 (-105006321151376) box17503_10_gram983 box17503_10_gram984
private theorem box17503_10_gram982_checked : box17503_10_gram982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram978_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram982_run box17503_10_gram982_left_eq box17503_10_gram982_right_eq box17503_10_gram983_checked box17503_10_gram984_checked

def box17503_10_gram978 : Tree 11 := .split 1 0xa941 1 8 (162490318342379) box17503_10_gram979 box17503_10_gram982
private theorem box17503_10_gram978_checked : box17503_10_gram978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram977_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram978_run box17503_10_gram978_left_eq box17503_10_gram978_right_eq box17503_10_gram979_checked box17503_10_gram982_checked

private def box17503_10_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram977_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a193814381a941503153a891a851a891a451a4a381))).map Grid.toRows)
private def box17503_10_gram987_run0 : Option (Grid 11) := box17503_10_gram987_run0Rows.map Grid.ofRows
private theorem box17503_10_gram987_run0_eq : (box17503_10_gram977_right.bind (run row17503Orientation.signs 8 0x619464a995a8954354a193814381a941503153a891a851a891a451a4a381)) = box17503_10_gram987_run0 := by decide +kernel

private def box17503_10_gram987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram987_run0.bind (run row17503Orientation.signs 7 0x619464a995a8954354a193814381))).map Grid.toRows)
private def box17503_10_gram987_run8 : Option (Grid 11) := box17503_10_gram987_run8Rows.map Grid.ofRows
private theorem box17503_10_gram987_run8_eq : (box17503_10_gram987_run0.bind (run row17503Orientation.signs 7 0x619464a995a8954354a193814381)) = box17503_10_gram987_run8 := by decide +kernel

private theorem box17503_10_gram987_run : box17503_10_gram977_right.bind (run row17503Orientation.signs 15 0x619464a995a8954354a193814381a941503153a891a851a891a451a4a381) = box17503_10_gram987_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x619464a995a8954354a193814381a941503153a891a851a891a451a4a381 box17503_10_gram987_run0_eq (box17503_10_gram987_run8_eq)

private def box17503_10_gram987_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram987_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram987_left : Option (Grid 11) := box17503_10_gram987_leftRows.map Grid.ofRows
private theorem box17503_10_gram987_left_eq : splitChild? row17503Orientation.signs box17503_10_gram987_run8 0 0 1 8 (162490318342379) false = box17503_10_gram987_left := by decide +kernel

private def box17503_10_gram987_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram987_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram987_right : Option (Grid 11) := box17503_10_gram987_rightRows.map Grid.ofRows
private theorem box17503_10_gram987_right_eq : splitChild? row17503Orientation.signs box17503_10_gram987_run8 0 0 1 8 (162490318342379) true = box17503_10_gram987_right := by decide +kernel

private def box17503_10_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram987_left.bind (run row17503Orientation.signs 7 0x61a85198718387a1a08190818031))).map Grid.toRows)
private def box17503_10_gram988_run0 : Option (Grid 11) := box17503_10_gram988_run0Rows.map Grid.ofRows
private theorem box17503_10_gram988_run0_eq : (box17503_10_gram987_left.bind (run row17503Orientation.signs 7 0x61a85198718387a1a08190818031)) = box17503_10_gram988_run0 := by decide +kernel

private theorem box17503_10_gram988_run : box17503_10_gram987_left.bind (run row17503Orientation.signs 7 0x61a85198718387a1a08190818031) = box17503_10_gram988_run0 :=
  box17503_10_gram988_run0_eq

private def box17503_10_gram988_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram988_run0 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram988_left : Option (Grid 11) := box17503_10_gram988_leftRows.map Grid.ofRows
private theorem box17503_10_gram988_left_eq : splitChild? row17503Orientation.signs box17503_10_gram988_run0 0 0 1 10 (142582292553344) false = box17503_10_gram988_left := by decide +kernel

private def box17503_10_gram988_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram988_run0 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram988_right : Option (Grid 11) := box17503_10_gram988_rightRows.map Grid.ofRows
private theorem box17503_10_gram988_right_eq : splitChild? row17503Orientation.signs box17503_10_gram988_run0 0 0 1 10 (142582292553344) true = box17503_10_gram988_right := by decide +kernel

private def box17503_10_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram988_left.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a851a850a887a575a184a1a381a941a031))).map Grid.toRows)
private def box17503_10_gram989_run0 : Option (Grid 11) := box17503_10_gram989_run0Rows.map Grid.ofRows
private theorem box17503_10_gram989_run0_eq : (box17503_10_gram988_left.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a851a850a887a575a184a1a381a941a031)) = box17503_10_gram989_run0 := by decide +kernel

private def box17503_10_gram989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram989_run0.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a8))).map Grid.toRows)
private def box17503_10_gram989_run8 : Option (Grid 11) := box17503_10_gram989_run8Rows.map Grid.ofRows
private theorem box17503_10_gram989_run8_eq : (box17503_10_gram989_run0.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a8)) = box17503_10_gram989_run8 := by decide +kernel

private def box17503_10_gram989_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram989_run8.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043))).map Grid.toRows)
private def box17503_10_gram989_run16 : Option (Grid 11) := box17503_10_gram989_run16Rows.map Grid.ofRows
private theorem box17503_10_gram989_run16_eq : (box17503_10_gram989_run8.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043)) = box17503_10_gram989_run16 := by decide +kernel

private def box17503_10_gram989_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram989_run16.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a197816571))).map Grid.toRows)
private def box17503_10_gram989_run24 : Option (Grid 11) := box17503_10_gram989_run24Rows.map Grid.ofRows
private theorem box17503_10_gram989_run24_eq : (box17503_10_gram989_run16.bind (run row17503Orientation.signs 8 0x421040962176907661946152605297a170a197816571)) = box17503_10_gram989_run24 := by decide +kernel

private def box17503_10_gram989_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram989_run24.bind (run row17503Orientation.signs 3 0x421040962176))).map Grid.toRows)
private def box17503_10_gram989_run32 : Option (Grid 11) := box17503_10_gram989_run32Rows.map Grid.ofRows
private theorem box17503_10_gram989_run32_eq : (box17503_10_gram989_run24.bind (run row17503Orientation.signs 3 0x421040962176)) = box17503_10_gram989_run32 := by decide +kernel

private theorem box17503_10_gram989_run : box17503_10_gram988_left.bind (run row17503Orientation.signs 35 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a851a850a887a575a184a1a381a941a031) = box17503_10_gram989_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a851a850a887a575a184a1a381a941a031 box17503_10_gram989_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a8 box17503_10_gram989_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043 box17503_10_gram989_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x421040962176907661946152605297a170a197816571 box17503_10_gram989_run24_eq (box17503_10_gram989_run32_eq))))

def box17503_10_gram989 : Tree 11 := .close 35 0x421040962176907661946152605297a170a19781657172514251648021506120619471835043605254a1438140818671657164a953a851a850a887a575a184a1a381a941a031
private theorem box17503_10_gram989_checked : box17503_10_gram989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram988_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram989_run (by decide +kernel)

private def box17503_10_gram990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram988_right.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4718387a175a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_10_gram990_run0 : Option (Grid 11) := box17503_10_gram990_run0Rows.map Grid.ofRows
private theorem box17503_10_gram990_run0_eq : (box17503_10_gram988_right.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4718387a175a184a140a1a081a941a031)) = box17503_10_gram990_run0 := by decide +kernel

private def box17503_10_gram990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram990_run0.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4))).map Grid.toRows)
private def box17503_10_gram990_run8 : Option (Grid 11) := box17503_10_gram990_run8Rows.map Grid.ofRows
private theorem box17503_10_gram990_run8_eq : (box17503_10_gram990_run0.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4)) = box17503_10_gram990_run8 := by decide +kernel

private def box17503_10_gram990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram990_run8.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a2512150))).map Grid.toRows)
private def box17503_10_gram990_run16 : Option (Grid 11) := box17503_10_gram990_run16Rows.map Grid.ofRows
private theorem box17503_10_gram990_run16_eq : (box17503_10_gram990_run8.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052605275a192a1908186716571a2512150)) = box17503_10_gram990_run16 := by decide +kernel

private def box17503_10_gram990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram990_run16.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052))).map Grid.toRows)
private def box17503_10_gram990_run24 : Option (Grid 11) := box17503_10_gram990_run24Rows.map Grid.ofRows
private theorem box17503_10_gram990_run24_eq : (box17503_10_gram990_run16.bind (run row17503Orientation.signs 8 0x806460528491657186906480612061949052)) = box17503_10_gram990_run24 := by decide +kernel

private def box17503_10_gram990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram990_run24.bind (run row17503Orientation.signs 1 0x8064))).map Grid.toRows)
private def box17503_10_gram990_run32 : Option (Grid 11) := box17503_10_gram990_run32Rows.map Grid.ofRows
private theorem box17503_10_gram990_run32_eq : (box17503_10_gram990_run24.bind (run row17503Orientation.signs 1 0x8064)) = box17503_10_gram990_run32 := by decide +kernel

private theorem box17503_10_gram990_run : box17503_10_gram988_right.bind (run row17503Orientation.signs 33 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4718387a175a184a140a1a081a941a031) = box17503_10_gram990_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4718387a175a184a140a1a081a941a031 box17503_10_gram990_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4 box17503_10_gram990_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x806460528491657186906480612061949052605275a192a1908186716571a2512150 box17503_10_gram990_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x806460528491657186906480612061949052 box17503_10_gram990_run24_eq (box17503_10_gram990_run32_eq))))

def box17503_10_gram990 : Tree 11 := .close 33 0x806460528491657186906480612061949052605275a192a1908186716571a251215064a995a891a861a851a850a8519891a4718387a175a184a140a1a081a941a031
private theorem box17503_10_gram990_checked : box17503_10_gram990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram988_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram990_run (by decide +kernel)

def box17503_10_gram988 : Tree 11 := .split 7 0x61a85198718387a1a08190818031 1 10 (142582292553344) box17503_10_gram989 box17503_10_gram990
private theorem box17503_10_gram988_checked : box17503_10_gram988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram987_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram988_run box17503_10_gram988_left_eq box17503_10_gram988_right_eq box17503_10_gram989_checked box17503_10_gram990_checked

private def box17503_10_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram987_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a891a861a851a85198718387a1a981a381))).map Grid.toRows)
private def box17503_10_gram991_run0 : Option (Grid 11) := box17503_10_gram991_run0Rows.map Grid.ofRows
private theorem box17503_10_gram991_run0_eq : (box17503_10_gram987_right.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a891a861a851a85198718387a1a981a381)) = box17503_10_gram991_run0 := by decide +kernel

private def box17503_10_gram991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram991_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a8))).map Grid.toRows)
private def box17503_10_gram991_run8 : Option (Grid 11) := box17503_10_gram991_run8Rows.map Grid.ofRows
private theorem box17503_10_gram991_run8_eq : (box17503_10_gram991_run0.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a8)) = box17503_10_gram991_run8 := by decide +kernel

private def box17503_10_gram991_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram991_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a8519832956194))).map Grid.toRows)
private def box17503_10_gram991_run16 : Option (Grid 11) := box17503_10_gram991_run16Rows.map Grid.ofRows
private theorem box17503_10_gram991_run16_eq : (box17503_10_gram991_run8.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571a2515031213064a995a8519832956194)) = box17503_10_gram991_run16 := by decide +kernel

private def box17503_10_gram991_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram991_run16.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571))).map Grid.toRows)
private def box17503_10_gram991_run24 : Option (Grid 11) := box17503_10_gram991_run24Rows.map Grid.ofRows
private theorem box17503_10_gram991_run24_eq : (box17503_10_gram991_run16.bind (run row17503Orientation.signs 8 0x7261725121306120321032a951986194605275a16571)) = box17503_10_gram991_run24 := by decide +kernel

private def box17503_10_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram991_run24.bind (run row17503Orientation.signs 3 0x726172512130))).map Grid.toRows)
private def box17503_10_gram991_run32 : Option (Grid 11) := box17503_10_gram991_run32Rows.map Grid.ofRows
private theorem box17503_10_gram991_run32_eq : (box17503_10_gram991_run24.bind (run row17503Orientation.signs 3 0x726172512130)) = box17503_10_gram991_run32 := by decide +kernel

private theorem box17503_10_gram991_run : box17503_10_gram987_right.bind (run row17503Orientation.signs 35 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a891a861a851a85198718387a1a981a381) = box17503_10_gram991_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a891a861a851a85198718387a1a981a381 box17503_10_gram991_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a8 box17503_10_gram991_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x7261725121306120321032a951986194605275a16571a2515031213064a995a8519832956194 box17503_10_gram991_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x7261725121306120321032a951986194605275a16571 box17503_10_gram991_run24_eq (box17503_10_gram991_run32_eq))))

def box17503_10_gram991 : Tree 11 := .close 35 0x7261725121306120321032a951986194605275a16571a2515031213064a995a851983295619492a375a19381a251a94164a995a853a891a861a851a85198718387a1a981a381
private theorem box17503_10_gram991_checked : box17503_10_gram991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram987_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram991_run (by decide +kernel)

def box17503_10_gram987 : Tree 11 := .split 15 0x619464a995a8954354a193814381a941503153a891a851a891a451a4a381 1 8 (162490318342379) box17503_10_gram988 box17503_10_gram991
private theorem box17503_10_gram987_checked : box17503_10_gram987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram977_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram987_run box17503_10_gram987_left_eq box17503_10_gram987_right_eq box17503_10_gram988_checked box17503_10_gram991_checked

def box17503_10_gram977 : Tree 11 := .split 3 0x903175a891a8 1 10 (136319630653016) box17503_10_gram978 box17503_10_gram987
private theorem box17503_10_gram977_checked : box17503_10_gram977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram969_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram977_run box17503_10_gram977_left_eq box17503_10_gram977_right_eq box17503_10_gram978_checked box17503_10_gram987_checked

def box17503_10_gram969 : Tree 11 := .split 2 0x93818031 8 10 (-111268983051704) box17503_10_gram970 box17503_10_gram977
theorem box17503_10_gram969_checked : box17503_10_gram969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram968_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram969_run box17503_10_gram969_left_eq box17503_10_gram969_right_eq box17503_10_gram970_checked box17503_10_gram977_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
