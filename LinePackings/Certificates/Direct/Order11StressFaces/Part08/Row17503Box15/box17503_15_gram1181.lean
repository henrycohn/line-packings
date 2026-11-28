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
private def box17503_15_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1165_right.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_15_gram1181_run0 : Option (Grid 11) := box17503_15_gram1181_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1181_run0_eq : (box17503_15_gram1165_right.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram1181_run0 := by decide +kernel

private theorem box17503_15_gram1181_run : box17503_15_gram1165_right.bind (run row17503Orientation.signs 1 0x9381) = box17503_15_gram1181_run0 :=
  box17503_15_gram1181_run0_eq

private def box17503_15_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1181_run0 0 0 1 10 (139702372770378) false).map Grid.toRows)
private def box17503_15_gram1181_left : Option (Grid 11) := box17503_15_gram1181_leftRows.map Grid.ofRows
private theorem box17503_15_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1181_run0 0 0 1 10 (139702372770378) false = box17503_15_gram1181_left := by decide +kernel

private def box17503_15_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1181_run0 0 0 1 10 (139702372770378) true).map Grid.toRows)
private def box17503_15_gram1181_right : Option (Grid 11) := box17503_15_gram1181_rightRows.map Grid.ofRows
private theorem box17503_15_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1181_run0 0 0 1 10 (139702372770378) true = box17503_15_gram1181_right := by decide +kernel

private theorem box17503_15_gram1182_run : box17503_15_gram1181_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1181_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1181_left

private def box17503_15_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1181_left 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1182_left : Option (Grid 11) := box17503_15_gram1182_leftRows.map Grid.ofRows
private theorem box17503_15_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1181_left 0 0 8 10 (-115145091884018) false = box17503_15_gram1182_left := by decide +kernel

private def box17503_15_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1181_left 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1182_right : Option (Grid 11) := box17503_15_gram1182_rightRows.map Grid.ofRows
private theorem box17503_15_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1181_left 0 0 8 10 (-115145091884018) true = box17503_15_gram1182_right := by decide +kernel

private def box17503_15_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1182_left.bind (run row17503Orientation.signs 5 0x903191a882a5718387a1))).map Grid.toRows)
private def box17503_15_gram1183_run0 : Option (Grid 11) := box17503_15_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1183_run0_eq : (box17503_15_gram1182_left.bind (run row17503Orientation.signs 5 0x903191a882a5718387a1)) = box17503_15_gram1183_run0 := by decide +kernel

private theorem box17503_15_gram1183_run : box17503_15_gram1182_left.bind (run row17503Orientation.signs 5 0x903191a882a5718387a1) = box17503_15_gram1183_run0 :=
  box17503_15_gram1183_run0_eq

private def box17503_15_gram1183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1183_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1183_left : Option (Grid 11) := box17503_15_gram1183_leftRows.map Grid.ofRows
private theorem box17503_15_gram1183_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1183_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1183_left := by decide +kernel

private def box17503_15_gram1183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1183_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1183_right : Option (Grid 11) := box17503_15_gram1183_rightRows.map Grid.ofRows
private theorem box17503_15_gram1183_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1183_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1183_right := by decide +kernel

private def box17503_15_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1183_left.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a081a251a03151a8a3818031))).map Grid.toRows)
private def box17503_15_gram1184_run0 : Option (Grid 11) := box17503_15_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1184_run0_eq : (box17503_15_gram1183_left.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a081a251a03151a8a3818031)) = box17503_15_gram1184_run0 := by decide +kernel

private def box17503_15_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1184_run0.bind (run row17503Orientation.signs 3 0xa28582a042a0))).map Grid.toRows)
private def box17503_15_gram1184_run8 : Option (Grid 11) := box17503_15_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1184_run8_eq : (box17503_15_gram1184_run0.bind (run row17503Orientation.signs 3 0xa28582a042a0)) = box17503_15_gram1184_run8 := by decide +kernel

private theorem box17503_15_gram1184_run : box17503_15_gram1183_left.bind (run row17503Orientation.signs 11 0xa28582a042a0a28582a0a081a251a03151a8a3818031) = box17503_15_gram1184_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa28582a042a0a28582a0a081a251a03151a8a3818031 box17503_15_gram1184_run0_eq (box17503_15_gram1184_run8_eq)

private def box17503_15_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1184_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1184_left : Option (Grid 11) := box17503_15_gram1184_leftRows.map Grid.ofRows
private theorem box17503_15_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1184_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1184_left := by decide +kernel

private def box17503_15_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1184_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1184_right : Option (Grid 11) := box17503_15_gram1184_rightRows.map Grid.ofRows
private theorem box17503_15_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1184_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1184_right := by decide +kernel

private def box17503_15_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1184_left.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a1438182a021a053a850a884a140a1a081a941))).map Grid.toRows)
private def box17503_15_gram1185_run0 : Option (Grid 11) := box17503_15_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1185_run0_eq : (box17503_15_gram1184_left.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a1438182a021a053a850a884a140a1a081a941)) = box17503_15_gram1185_run0 := by decide +kernel

private def box17503_15_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1185_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a14381))).map Grid.toRows)
private def box17503_15_gram1185_run8 : Option (Grid 11) := box17503_15_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1185_run8_eq : (box17503_15_gram1185_run0.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a14381)) = box17503_15_gram1185_run8 := by decide +kernel

private def box17503_15_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1185_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a0))).map Grid.toRows)
private def box17503_15_gram1185_run16 : Option (Grid 11) := box17503_15_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1185_run16_eq : (box17503_15_gram1185_run8.bind (run row17503Orientation.signs 8 0x421040982176619491a290a26152905272a142a121a0)) = box17503_15_gram1185_run16 := by decide +kernel

private def box17503_15_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1185_run16.bind (run row17503Orientation.signs 3 0x421040982176))).map Grid.toRows)
private def box17503_15_gram1185_run24 : Option (Grid 11) := box17503_15_gram1185_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1185_run24_eq : (box17503_15_gram1185_run16.bind (run row17503Orientation.signs 3 0x421040982176)) = box17503_15_gram1185_run24 := by decide +kernel

private theorem box17503_15_gram1185_run : box17503_15_gram1184_left.bind (run row17503Orientation.signs 27 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a1438182a021a053a850a884a140a1a081a941) = box17503_15_gram1185_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a1438182a021a053a850a884a140a1a081a941 box17503_15_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a14381 box17503_15_gram1185_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x421040982176619491a290a26152905272a142a121a0 box17503_15_gram1185_run16_eq (box17503_15_gram1185_run24_eq)))

def box17503_15_gram1185 : Tree 11 := .close 27 0x421040982176619491a290a26152905272a142a121a06480a28595438692605254a192a1438182a021a053a850a884a140a1a081a941
private theorem box17503_15_gram1185_checked : box17503_15_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1185_run (by decide +kernel)

private def box17503_15_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1184_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a851a850a891a4718387a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1186_run0 : Option (Grid 11) := box17503_15_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1186_run0_eq : (box17503_15_gram1184_right.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a851a850a891a4718387a184a140a1a081)) = box17503_15_gram1186_run0 := by decide +kernel

private def box17503_15_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1186_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a8))).map Grid.toRows)
private def box17503_15_gram1186_run8 : Option (Grid 11) := box17503_15_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1186_run8_eq : (box17503_15_gram1186_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a8)) = box17503_15_gram1186_run8 := by decide +kernel

private def box17503_15_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1186_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692))).map Grid.toRows)
private def box17503_15_gram1186_run16 : Option (Grid 11) := box17503_15_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1186_run16_eq : (box17503_15_gram1186_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a5619491729762a27172516480612086a77296a692)) = box17503_15_gram1186_run16 := by decide +kernel

private def box17503_15_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1186_run16.bind (run row17503Orientation.signs 6 0x321032a8217682a561949172))).map Grid.toRows)
private def box17503_15_gram1186_run24 : Option (Grid 11) := box17503_15_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1186_run24_eq : (box17503_15_gram1186_run16.bind (run row17503Orientation.signs 6 0x321032a8217682a561949172)) = box17503_15_gram1186_run24 := by decide +kernel

private theorem box17503_15_gram1186_run : box17503_15_gram1184_right.bind (run row17503Orientation.signs 30 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a851a850a891a4718387a184a140a1a081) = box17503_15_gram1186_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a851a850a891a4718387a184a140a1a081 box17503_15_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a8 box17503_15_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a8217682a5619491729762a27172516480612086a77296a692 box17503_15_gram1186_run16_eq (box17503_15_gram1186_run24_eq)))

def box17503_15_gram1186 : Tree 11 := .close 30 0x321032a8217682a5619491729762a27172516480612086a77296a692605297a175a192a19781a94121a091a851a850a891a4718387a184a140a1a081
private theorem box17503_15_gram1186_checked : box17503_15_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1186_run (by decide +kernel)

def box17503_15_gram1184 : Tree 11 := .split 11 0xa28582a042a0a28582a0a081a251a03151a8a3818031 1 10 (133563052548788) box17503_15_gram1185 box17503_15_gram1186
private theorem box17503_15_gram1184_checked : box17503_15_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1183_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1184_run box17503_15_gram1184_left_eq box17503_15_gram1184_right_eq box17503_15_gram1185_checked box17503_15_gram1186_checked

private def box17503_15_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1183_right.bind (run row17503Orientation.signs 8 0x95a8519895a393814381a94153a891a861a8718387a1a38190818031))).map Grid.toRows)
private def box17503_15_gram1187_run0 : Option (Grid 11) := box17503_15_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1187_run0_eq : (box17503_15_gram1183_right.bind (run row17503Orientation.signs 8 0x95a8519895a393814381a94153a891a861a8718387a1a38190818031)) = box17503_15_gram1187_run0 := by decide +kernel

private def box17503_15_gram1187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1187_run0.bind (run row17503Orientation.signs 6 0x95a8519895a393814381a941))).map Grid.toRows)
private def box17503_15_gram1187_run8 : Option (Grid 11) := box17503_15_gram1187_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1187_run8_eq : (box17503_15_gram1187_run0.bind (run row17503Orientation.signs 6 0x95a8519895a393814381a941)) = box17503_15_gram1187_run8 := by decide +kernel

private theorem box17503_15_gram1187_run : box17503_15_gram1183_right.bind (run row17503Orientation.signs 14 0x95a8519895a393814381a94153a891a861a8718387a1a38190818031) = box17503_15_gram1187_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x95a8519895a393814381a94153a891a861a8718387a1a38190818031 box17503_15_gram1187_run0_eq (box17503_15_gram1187_run8_eq)

private def box17503_15_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1187_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1187_left : Option (Grid 11) := box17503_15_gram1187_leftRows.map Grid.ofRows
private theorem box17503_15_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1187_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1187_left := by decide +kernel

private def box17503_15_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1187_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1187_right : Option (Grid 11) := box17503_15_gram1187_rightRows.map Grid.ofRows
private theorem box17503_15_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1187_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1187_right := by decide +kernel

private def box17503_15_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1187_left.bind (run row17503Orientation.signs 8 0x51202176619464806120605286716571725121a050a8619475a140a1a081a251a03164a951a884a1a381a941))).map Grid.toRows)
private def box17503_15_gram1188_run0 : Option (Grid 11) := box17503_15_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1188_run0_eq : (box17503_15_gram1187_left.bind (run row17503Orientation.signs 8 0x51202176619464806120605286716571725121a050a8619475a140a1a081a251a03164a951a884a1a381a941)) = box17503_15_gram1188_run0 := by decide +kernel

private def box17503_15_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1188_run0.bind (run row17503Orientation.signs 8 0x51202176619464806120605286716571725121a050a8619475a140a1))).map Grid.toRows)
private def box17503_15_gram1188_run8 : Option (Grid 11) := box17503_15_gram1188_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1188_run8_eq : (box17503_15_gram1188_run0.bind (run row17503Orientation.signs 8 0x51202176619464806120605286716571725121a050a8619475a140a1)) = box17503_15_gram1188_run8 := by decide +kernel

private def box17503_15_gram1188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1188_run8.bind (run row17503Orientation.signs 6 0x512021766194648061206052))).map Grid.toRows)
private def box17503_15_gram1188_run16 : Option (Grid 11) := box17503_15_gram1188_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1188_run16_eq : (box17503_15_gram1188_run8.bind (run row17503Orientation.signs 6 0x512021766194648061206052)) = box17503_15_gram1188_run16 := by decide +kernel

private theorem box17503_15_gram1188_run : box17503_15_gram1187_left.bind (run row17503Orientation.signs 22 0x51202176619464806120605286716571725121a050a8619475a140a1a081a251a03164a951a884a1a381a941) = box17503_15_gram1188_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x51202176619464806120605286716571725121a050a8619475a140a1a081a251a03164a951a884a1a381a941 box17503_15_gram1188_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x51202176619464806120605286716571725121a050a8619475a140a1 box17503_15_gram1188_run8_eq (box17503_15_gram1188_run16_eq))

def box17503_15_gram1188 : Tree 11 := .close 22 0x51202176619464806120605286716571725121a050a8619475a140a1a081a251a03164a951a884a1a381a941
private theorem box17503_15_gram1188_checked : box17503_15_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1187_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1188_run (by decide +kernel)

private def box17503_15_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1187_right.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183504387a184a154a140a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram1189_run0 : Option (Grid 11) := box17503_15_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1189_run0_eq : (box17503_15_gram1187_right.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183504387a184a154a140a1a081a941a031)) = box17503_15_gram1189_run0 := by decide +kernel

private def box17503_15_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1189_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183))).map Grid.toRows)
private def box17503_15_gram1189_run8 : Option (Grid 11) := box17503_15_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1189_run8_eq : (box17503_15_gram1189_run0.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183)) = box17503_15_gram1189_run8 := by decide +kernel

private def box17503_15_gram1189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1189_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941))).map Grid.toRows)
private def box17503_15_gram1189_run16 : Option (Grid 11) := box17503_15_gram1189_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1189_run16_eq : (box17503_15_gram1189_run8.bind (run row17503Orientation.signs 8 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941)) = box17503_15_gram1189_run16 := by decide +kernel

private def box17503_15_gram1189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1189_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648021506120519861946052))).map Grid.toRows)
private def box17503_15_gram1189_run24 : Option (Grid 11) := box17503_15_gram1189_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1189_run24_eq : (box17503_15_gram1189_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605286716571648021506120519861946052)) = box17503_15_gram1189_run24 := by decide +kernel

private def box17503_15_gram1189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1189_run24.bind (run row17503Orientation.signs 7 0x8630861063106194608461526052))).map Grid.toRows)
private def box17503_15_gram1189_run32 : Option (Grid 11) := box17503_15_gram1189_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1189_run32_eq : (box17503_15_gram1189_run24.bind (run row17503Orientation.signs 7 0x8630861063106194608461526052)) = box17503_15_gram1189_run32 := by decide +kernel

private theorem box17503_15_gram1189_run : box17503_15_gram1187_right.bind (run row17503Orientation.signs 39 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183504387a184a154a140a1a081a941a031) = box17503_15_gram1189_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183504387a184a154a140a1a081a941a031 box17503_15_gram1189_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183 box17503_15_gram1189_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941 box17503_15_gram1189_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x863086106310619460846152605286716571648021506120519861946052 box17503_15_gram1189_run24_eq (box17503_15_gram1189_run32_eq))))

def box17503_15_gram1189 : Tree 11 := .close 39 0x8630861063106194608461526052867165716480215061205198619460528671657164a961a995a8619475a1a941849064a991a851a850a8519891a47183504387a184a154a140a1a081a941a031
private theorem box17503_15_gram1189_checked : box17503_15_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1187_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1189_run (by decide +kernel)

def box17503_15_gram1187 : Tree 11 := .split 14 0x95a8519895a393814381a94153a891a861a8718387a1a38190818031 1 10 (133563052548788) box17503_15_gram1188 box17503_15_gram1189
private theorem box17503_15_gram1187_checked : box17503_15_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1183_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1187_run box17503_15_gram1187_left_eq box17503_15_gram1187_right_eq box17503_15_gram1188_checked box17503_15_gram1189_checked

def box17503_15_gram1183 : Tree 11 := .split 5 0x903191a882a5718387a1 1 8 (141423225660397) box17503_15_gram1184 box17503_15_gram1187
private theorem box17503_15_gram1183_checked : box17503_15_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1182_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1183_run box17503_15_gram1183_left_eq box17503_15_gram1183_right_eq box17503_15_gram1184_checked box17503_15_gram1187_checked

private def box17503_15_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1182_right.bind (run row17503Orientation.signs 8 0xa041903193814081a25191a851a884a1))).map Grid.toRows)
private def box17503_15_gram1190_run0 : Option (Grid 11) := box17503_15_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1190_run0_eq : (box17503_15_gram1182_right.bind (run row17503Orientation.signs 8 0xa041903193814081a25191a851a884a1)) = box17503_15_gram1190_run0 := by decide +kernel

private theorem box17503_15_gram1190_run : box17503_15_gram1182_right.bind (run row17503Orientation.signs 8 0xa041903193814081a25191a851a884a1) = box17503_15_gram1190_run0 :=
  box17503_15_gram1190_run0_eq

private def box17503_15_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1190_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1190_left : Option (Grid 11) := box17503_15_gram1190_leftRows.map Grid.ofRows
private theorem box17503_15_gram1190_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1190_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1190_left := by decide +kernel

private def box17503_15_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1190_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1190_right : Option (Grid 11) := box17503_15_gram1190_rightRows.map Grid.ofRows
private theorem box17503_15_gram1190_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1190_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1190_right := by decide +kernel

private def box17503_15_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1190_left.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a08190818031))).map Grid.toRows)
private def box17503_15_gram1191_run0 : Option (Grid 11) := box17503_15_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1191_run0_eq : (box17503_15_gram1190_left.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a08190818031)) = box17503_15_gram1191_run0 := by decide +kernel

private def box17503_15_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1191_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a980))).map Grid.toRows)
private def box17503_15_gram1191_run8 : Option (Grid 11) := box17503_15_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1191_run8_eq : (box17503_15_gram1191_run0.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a980)) = box17503_15_gram1191_run8 := by decide +kernel

private def box17503_15_gram1191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1191_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1191_run16 : Option (Grid 11) := box17503_15_gram1191_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1191_run16_eq : (box17503_15_gram1191_run8.bind (run row17503Orientation.signs 8 0x84104098809490a2a9419180a285905292a182a021a0a28582a0)) = box17503_15_gram1191_run16 := by decide +kernel

private def box17503_15_gram1191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1191_run16.bind (run row17503Orientation.signs 5 0x84104098809490a2a941))).map Grid.toRows)
private def box17503_15_gram1191_run24 : Option (Grid 11) := box17503_15_gram1191_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1191_run24_eq : (box17503_15_gram1191_run16.bind (run row17503Orientation.signs 5 0x84104098809490a2a941)) = box17503_15_gram1191_run24 := by decide +kernel

private theorem box17503_15_gram1191_run : box17503_15_gram1190_left.bind (run row17503Orientation.signs 29 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a08190818031) = box17503_15_gram1191_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a08190818031 box17503_15_gram1191_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a980 box17503_15_gram1191_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098809490a2a9419180a285905292a182a021a0a28582a0 box17503_15_gram1191_run16_eq (box17503_15_gram1191_run24_eq)))

def box17503_15_gram1191 : Tree 11 := .close 29 0x84104098809490a2a9419180a285905292a182a021a0a28582a0a285a943954354a14381408182a0a98053a850a884a1a3819381a08190818031
private theorem box17503_15_gram1191_checked : box17503_15_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1190_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1191_run (by decide +kernel)

private def box17503_15_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1190_right.bind (run row17503Orientation.signs 8 0xa285425182a0a285745182a054a19381a25175a891a851a8718387a1a0818031))).map Grid.toRows)
private def box17503_15_gram1192_run0 : Option (Grid 11) := box17503_15_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1192_run0_eq : (box17503_15_gram1190_right.bind (run row17503Orientation.signs 8 0xa285425182a0a285745182a054a19381a25175a891a851a8718387a1a0818031)) = box17503_15_gram1192_run0 := by decide +kernel

private def box17503_15_gram1192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1192_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a285745182a054a19381))).map Grid.toRows)
private def box17503_15_gram1192_run8 : Option (Grid 11) := box17503_15_gram1192_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1192_run8_eq : (box17503_15_gram1192_run0.bind (run row17503Orientation.signs 8 0xa285425182a0a285745182a054a19381)) = box17503_15_gram1192_run8 := by decide +kernel

private theorem box17503_15_gram1192_run : box17503_15_gram1190_right.bind (run row17503Orientation.signs 16 0xa285425182a0a285745182a054a19381a25175a891a851a8718387a1a0818031) = box17503_15_gram1192_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa285425182a0a285745182a054a19381a25175a891a851a8718387a1a0818031 box17503_15_gram1192_run0_eq (box17503_15_gram1192_run8_eq)

private def box17503_15_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1192_run8 0 0 1 10 (133563052548788) false).map Grid.toRows)
private def box17503_15_gram1192_left : Option (Grid 11) := box17503_15_gram1192_leftRows.map Grid.ofRows
private theorem box17503_15_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1192_run8 0 0 1 10 (133563052548788) false = box17503_15_gram1192_left := by decide +kernel

private def box17503_15_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1192_run8 0 0 1 10 (133563052548788) true).map Grid.toRows)
private def box17503_15_gram1192_right : Option (Grid 11) := box17503_15_gram1192_rightRows.map Grid.ofRows
private theorem box17503_15_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1192_run8 0 0 1 10 (133563052548788) true = box17503_15_gram1192_right := by decide +kernel

private def box17503_15_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1192_left.bind (run row17503Orientation.signs 8 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543438182a053a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram1193_run0 : Option (Grid 11) := box17503_15_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1193_run0_eq : (box17503_15_gram1192_left.bind (run row17503Orientation.signs 8 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543438182a053a850a884a1a381a081a941)) = box17503_15_gram1193_run0 := by decide +kernel

private def box17503_15_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1193_run0.bind (run row17503Orientation.signs 8 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543))).map Grid.toRows)
private def box17503_15_gram1193_run8 : Option (Grid 11) := box17503_15_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1193_run8_eq : (box17503_15_gram1193_run0.bind (run row17503Orientation.signs 8 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543)) = box17503_15_gram1193_run8 := by decide +kernel

private def box17503_15_gram1193_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1193_run8.bind (run row17503Orientation.signs 7 0x409890a292a140a1a941a0419180))).map Grid.toRows)
private def box17503_15_gram1193_run16 : Option (Grid 11) := box17503_15_gram1193_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1193_run16_eq : (box17503_15_gram1193_run8.bind (run row17503Orientation.signs 7 0x409890a292a140a1a941a0419180)) = box17503_15_gram1193_run16 := by decide +kernel

private theorem box17503_15_gram1193_run : box17503_15_gram1192_left.bind (run row17503Orientation.signs 23 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543438182a053a850a884a1a381a081a941) = box17503_15_gram1193_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543438182a053a850a884a1a381a081a941 box17503_15_gram1193_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543 box17503_15_gram1193_run8_eq (box17503_15_gram1193_run16_eq))

def box17503_15_gram1193 : Tree 11 := .close 23 0x409890a292a140a1a941a0419180409890a2905292a121a0a285a9439543438182a053a850a884a1a381a081a941
private theorem box17503_15_gram1193_checked : box17503_15_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1192_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1193_run (by decide +kernel)

private def box17503_15_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1192_right.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a851a891a4718387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1194_run0 : Option (Grid 11) := box17503_15_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run0_eq : (box17503_15_gram1192_right.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a851a891a4718387a184a140a1a381a081)) = box17503_15_gram1194_run0 := by decide +kernel

private def box17503_15_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a8))).map Grid.toRows)
private def box17503_15_gram1194_run8 : Option (Grid 11) := box17503_15_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run8_eq : (box17503_15_gram1194_run0.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a8)) = box17503_15_gram1194_run8 := by decide +kernel

private def box17503_15_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a1))).map Grid.toRows)
private def box17503_15_gram1194_run16 : Option (Grid 11) := box17503_15_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run16_eq : (box17503_15_gram1194_run8.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a1)) = box17503_15_gram1194_run16 := by decide +kernel

private def box17503_15_gram1194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a951987296))).map Grid.toRows)
private def box17503_15_gram1194_run24 : Option (Grid 11) := box17503_15_gram1194_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run24_eq : (box17503_15_gram1194_run16.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a951987296)) = box17503_15_gram1194_run24 := by decide +kernel

private def box17503_15_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276))).map Grid.toRows)
private def box17503_15_gram1194_run32 : Option (Grid 11) := box17503_15_gram1194_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run32_eq : (box17503_15_gram1194_run24.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276)) = box17503_15_gram1194_run32 := by decide +kernel

private def box17503_15_gram1194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a972969276))).map Grid.toRows)
private def box17503_15_gram1194_run40 : Option (Grid 11) := box17503_15_gram1194_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run40_eq : (box17503_15_gram1194_run32.bind (run row17503Orientation.signs 8 0x2176619464536592637291729762615292a172513240213032a972969276)) = box17503_15_gram1194_run40 := by decide +kernel

private def box17503_15_gram1194_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1194_run40.bind (run row17503Orientation.signs 7 0x2176619464536592637291729762))).map Grid.toRows)
private def box17503_15_gram1194_run48 : Option (Grid 11) := box17503_15_gram1194_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1194_run48_eq : (box17503_15_gram1194_run40.bind (run row17503Orientation.signs 7 0x2176619464536592637291729762)) = box17503_15_gram1194_run48 := by decide +kernel

private theorem box17503_15_gram1194_run : box17503_15_gram1192_right.bind (run row17503Orientation.signs 55 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a851a891a4718387a184a140a1a381a081) = box17503_15_gram1194_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a851a891a4718387a184a140a1a381a081 box17503_15_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a8 box17503_15_gram1194_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a1 box17503_15_gram1194_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a951987296 box17503_15_gram1194_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276 box17503_15_gram1194_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x2176619464536592637291729762615292a172513240213032a972969276 box17503_15_gram1194_run40_eq (box17503_15_gram1194_run48_eq))))))

def box17503_15_gram1194 : Tree 11 := .close 55 0x2176619464536592637291729762615292a172513240213032a9729692764276a28597a175a174a1824032404276718387a192a142a1725164a95198729687a5a285a943954397a175a174a154a192a193814381a94182a021a053a891a851a891a4718387a184a140a1a381a081
private theorem box17503_15_gram1194_checked : box17503_15_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1192_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1194_run (by decide +kernel)

def box17503_15_gram1192 : Tree 11 := .split 16 0xa285425182a0a285745182a054a19381a25175a891a851a8718387a1a0818031 1 10 (133563052548788) box17503_15_gram1193 box17503_15_gram1194
private theorem box17503_15_gram1192_checked : box17503_15_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1190_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1192_run box17503_15_gram1192_left_eq box17503_15_gram1192_right_eq box17503_15_gram1193_checked box17503_15_gram1194_checked

def box17503_15_gram1190 : Tree 11 := .split 8 0xa041903193814081a25191a851a884a1 1 8 (141423225660397) box17503_15_gram1191 box17503_15_gram1192
private theorem box17503_15_gram1190_checked : box17503_15_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1182_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1190_run box17503_15_gram1190_left_eq box17503_15_gram1190_right_eq box17503_15_gram1191_checked box17503_15_gram1192_checked

def box17503_15_gram1182 : Tree 11 := .split 0 0x0 8 10 (-115145091884018) box17503_15_gram1183 box17503_15_gram1190
private theorem box17503_15_gram1182_checked : box17503_15_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1182_run box17503_15_gram1182_left_eq box17503_15_gram1182_right_eq box17503_15_gram1183_checked box17503_15_gram1190_checked

private def box17503_15_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1181_right.bind (run row17503Orientation.signs 8 0x5043438154a1903153a891a851a891a451a484a140a1a381a081a031))).map Grid.toRows)
private def box17503_15_gram1195_run0 : Option (Grid 11) := box17503_15_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1195_run0_eq : (box17503_15_gram1181_right.bind (run row17503Orientation.signs 8 0x5043438154a1903153a891a851a891a451a484a140a1a381a081a031)) = box17503_15_gram1195_run0 := by decide +kernel

private def box17503_15_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1195_run0.bind (run row17503Orientation.signs 6 0x5043438154a1903153a891a8))).map Grid.toRows)
private def box17503_15_gram1195_run8 : Option (Grid 11) := box17503_15_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1195_run8_eq : (box17503_15_gram1195_run0.bind (run row17503Orientation.signs 6 0x5043438154a1903153a891a8)) = box17503_15_gram1195_run8 := by decide +kernel

private theorem box17503_15_gram1195_run : box17503_15_gram1181_right.bind (run row17503Orientation.signs 14 0x5043438154a1903153a891a851a891a451a484a140a1a381a081a031) = box17503_15_gram1195_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5043438154a1903153a891a851a891a451a484a140a1a381a081a031 box17503_15_gram1195_run0_eq (box17503_15_gram1195_run8_eq)

private def box17503_15_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1195_run8 0 0 8 10 (-115145091884018) false).map Grid.toRows)
private def box17503_15_gram1195_left : Option (Grid 11) := box17503_15_gram1195_leftRows.map Grid.ofRows
private theorem box17503_15_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1195_run8 0 0 8 10 (-115145091884018) false = box17503_15_gram1195_left := by decide +kernel

private def box17503_15_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1195_run8 0 0 8 10 (-115145091884018) true).map Grid.toRows)
private def box17503_15_gram1195_right : Option (Grid 11) := box17503_15_gram1195_rightRows.map Grid.ofRows
private theorem box17503_15_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1195_run8 0 0 8 10 (-115145091884018) true = box17503_15_gram1195_right := by decide +kernel

private def box17503_15_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1195_left.bind (run row17503Orientation.signs 8 0x619464a995a895a39381a371a94191a861a8718387a1))).map Grid.toRows)
private def box17503_15_gram1196_run0 : Option (Grid 11) := box17503_15_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1196_run0_eq : (box17503_15_gram1195_left.bind (run row17503Orientation.signs 8 0x619464a995a895a39381a371a94191a861a8718387a1)) = box17503_15_gram1196_run0 := by decide +kernel

private def box17503_15_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1196_run0.bind (run row17503Orientation.signs 3 0x619464a995a8))).map Grid.toRows)
private def box17503_15_gram1196_run8 : Option (Grid 11) := box17503_15_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1196_run8_eq : (box17503_15_gram1196_run0.bind (run row17503Orientation.signs 3 0x619464a995a8)) = box17503_15_gram1196_run8 := by decide +kernel

private theorem box17503_15_gram1196_run : box17503_15_gram1195_left.bind (run row17503Orientation.signs 11 0x619464a995a895a39381a371a94191a861a8718387a1) = box17503_15_gram1196_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x619464a995a895a39381a371a94191a861a8718387a1 box17503_15_gram1196_run0_eq (box17503_15_gram1196_run8_eq)

private def box17503_15_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1196_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1196_left : Option (Grid 11) := box17503_15_gram1196_leftRows.map Grid.ofRows
private theorem box17503_15_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1196_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1196_left := by decide +kernel

private def box17503_15_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1196_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1196_right : Option (Grid 11) := box17503_15_gram1196_rightRows.map Grid.ofRows
private theorem box17503_15_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1196_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1196_right := by decide +kernel

private def box17503_15_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1196_left.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648086716194648060524081849050a8519884a19381a081908186718031))).map Grid.toRows)
private def box17503_15_gram1197_run0 : Option (Grid 11) := box17503_15_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1197_run0_eq : (box17503_15_gram1196_left.bind (run row17503Orientation.signs 8 0x86716194648086716194648086716194648086716194648086716194648060524081849050a8519884a19381a081908186718031)) = box17503_15_gram1197_run0 := by decide +kernel

private def box17503_15_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1197_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480867161946480605240818490))).map Grid.toRows)
private def box17503_15_gram1197_run8 : Option (Grid 11) := box17503_15_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1197_run8_eq : (box17503_15_gram1197_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480867161946480605240818490)) = box17503_15_gram1197_run8 := by decide +kernel

private def box17503_15_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1197_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671))).map Grid.toRows)
private def box17503_15_gram1197_run16 : Option (Grid 11) := box17503_15_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1197_run16_eq : (box17503_15_gram1197_run8.bind (run row17503Orientation.signs 8 0x8671619464808671619464808671619464808671)) = box17503_15_gram1197_run16 := by decide +kernel

private def box17503_15_gram1197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1197_run16.bind (run row17503Orientation.signs 2 0x86716194))).map Grid.toRows)
private def box17503_15_gram1197_run24 : Option (Grid 11) := box17503_15_gram1197_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1197_run24_eq : (box17503_15_gram1197_run16.bind (run row17503Orientation.signs 2 0x86716194)) = box17503_15_gram1197_run24 := by decide +kernel

private theorem box17503_15_gram1197_run : box17503_15_gram1196_left.bind (run row17503Orientation.signs 26 0x86716194648086716194648086716194648086716194648086716194648060524081849050a8519884a19381a081908186718031) = box17503_15_gram1197_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x86716194648086716194648086716194648086716194648086716194648060524081849050a8519884a19381a081908186718031 box17503_15_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x867161946480867161946480867161946480867161946480867161946480605240818490 box17503_15_gram1197_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x8671619464808671619464808671619464808671 box17503_15_gram1197_run16_eq (box17503_15_gram1197_run24_eq)))

private def box17503_15_gram1197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1197_run24 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1197_left : Option (Grid 11) := box17503_15_gram1197_leftRows.map Grid.ofRows
private theorem box17503_15_gram1197_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1197_run24 0 0 1 10 (145841692991968) false = box17503_15_gram1197_left := by decide +kernel

private def box17503_15_gram1197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1197_run24 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1197_right : Option (Grid 11) := box17503_15_gram1197_rightRows.map Grid.ofRows
private theorem box17503_15_gram1197_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1197_run24 0 0 1 10 (145841692991968) true = box17503_15_gram1197_right := by decide +kernel

private def box17503_15_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1197_left.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084718387a175a184a140a1a081a2516480))).map Grid.toRows)
private def box17503_15_gram1198_run0 : Option (Grid 11) := box17503_15_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1198_run0_eq : (box17503_15_gram1197_left.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084718387a175a184a140a1a081a2516480)) = box17503_15_gram1198_run0 := by decide +kernel

private def box17503_15_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1198_run0.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084))).map Grid.toRows)
private def box17503_15_gram1198_run8 : Option (Grid 11) := box17503_15_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1198_run8_eq : (box17503_15_gram1198_run0.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084)) = box17503_15_gram1198_run8 := by decide +kernel

private def box17503_15_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1198_run8.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a143816571))).map Grid.toRows)
private def box17503_15_gram1198_run16 : Option (Grid 11) := box17503_15_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1198_run16_eq : (box17503_15_gram1198_run8.bind (run row17503Orientation.signs 8 0x86408630643084106310431040966194609440939062605292a143816571)) = box17503_15_gram1198_run16 := by decide +kernel

private def box17503_15_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1198_run16.bind (run row17503Orientation.signs 7 0x8640863064308410631043104096))).map Grid.toRows)
private def box17503_15_gram1198_run24 : Option (Grid 11) := box17503_15_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1198_run24_eq : (box17503_15_gram1198_run16.bind (run row17503Orientation.signs 7 0x8640863064308410631043104096)) = box17503_15_gram1198_run24 := by decide +kernel

private theorem box17503_15_gram1198_run : box17503_15_gram1197_left.bind (run row17503Orientation.signs 31 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084718387a175a184a140a1a081a2516480) = box17503_15_gram1198_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084718387a175a184a140a1a081a2516480 box17503_15_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084 box17503_15_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x86408630643084106310431040966194609440939062605292a143816571 box17503_15_gram1198_run16_eq (box17503_15_gram1198_run24_eq)))

def box17503_15_gram1198 : Tree 11 := .close 31 0x86408630643084106310431040966194609440939062605292a1438165716371a25121a0648051a850a861946084718387a175a184a140a1a081a2516480
private theorem box17503_15_gram1198_checked : box17503_15_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1197_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1198_run (by decide +kernel)

private def box17503_15_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1197_right.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a8519891a4718387a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_15_gram1199_run0 : Option (Grid 11) := box17503_15_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1199_run0_eq : (box17503_15_gram1197_right.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a8519891a4718387a184a140a1a081a941a031)) = box17503_15_gram1199_run0 := by decide +kernel

private def box17503_15_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1199_run0.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a85198))).map Grid.toRows)
private def box17503_15_gram1199_run8 : Option (Grid 11) := box17503_15_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1199_run8_eq : (box17503_15_gram1199_run0.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a85198)) = box17503_15_gram1199_run8 := by decide +kernel

private def box17503_15_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1199_run8.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a4619460846052))).map Grid.toRows)
private def box17503_15_gram1199_run16 : Option (Grid 11) := box17503_15_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1199_run16_eq : (box17503_15_gram1199_run8.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a2516480215061a9519891a4619460846052)) = box17503_15_gram1199_run16 := by decide +kernel

private def box17503_15_gram1199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1199_run16.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a251))).map Grid.toRows)
private def box17503_15_gram1199_run24 : Option (Grid 11) := box17503_15_gram1199_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1199_run24_eq : (box17503_15_gram1199_run16.bind (run row17503Orientation.signs 8 0x943093104310409660949062605292a190816571a251)) = box17503_15_gram1199_run24 := by decide +kernel

private def box17503_15_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1199_run24.bind (run row17503Orientation.signs 3 0x943093104310))).map Grid.toRows)
private def box17503_15_gram1199_run32 : Option (Grid 11) := box17503_15_gram1199_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1199_run32_eq : (box17503_15_gram1199_run24.bind (run row17503Orientation.signs 3 0x943093104310)) = box17503_15_gram1199_run32 := by decide +kernel

private theorem box17503_15_gram1199_run : box17503_15_gram1197_right.bind (run row17503Orientation.signs 35 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a8519891a4718387a184a140a1a081a941a031) = box17503_15_gram1199_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a8519891a4718387a184a140a1a081a941a031 box17503_15_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a85198 box17503_15_gram1199_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x943093104310409660949062605292a190816571a2516480215061a9519891a4619460846052 box17503_15_gram1199_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x943093104310409660949062605292a190816571a251 box17503_15_gram1199_run24_eq (box17503_15_gram1199_run32_eq))))

def box17503_15_gram1199 : Tree 11 := .close 35 0x943093104310409660949062605292a190816571a2516480215061a9519891a461946084605275a18671a941648095a891a850a8519891a4718387a184a140a1a081a941a031
private theorem box17503_15_gram1199_checked : box17503_15_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1197_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1199_run (by decide +kernel)

def box17503_15_gram1197 : Tree 11 := .split 26 0x86716194648086716194648086716194648086716194648086716194648060524081849050a8519884a19381a081908186718031 1 10 (145841692991968) box17503_15_gram1198 box17503_15_gram1199
private theorem box17503_15_gram1197_checked : box17503_15_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1196_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1197_run box17503_15_gram1197_left_eq box17503_15_gram1197_right_eq box17503_15_gram1198_checked box17503_15_gram1199_checked

private def box17503_15_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1196_right.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098718387a184a140a1a981a08190818031))).map Grid.toRows)
private def box17503_15_gram1200_run0 : Option (Grid 11) := box17503_15_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run0_eq : (box17503_15_gram1196_right.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098718387a184a140a1a981a08190818031)) = box17503_15_gram1200_run0 := by decide +kernel

private def box17503_15_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1200_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098))).map Grid.toRows)
private def box17503_15_gram1200_run8 : Option (Grid 11) := box17503_15_gram1200_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run8_eq : (box17503_15_gram1200_run0.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098)) = box17503_15_gram1200_run8 := by decide +kernel

private def box17503_15_gram1200_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1200_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941))).map Grid.toRows)
private def box17503_15_gram1200_run16 : Option (Grid 11) := box17503_15_gram1200_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run16_eq : (box17503_15_gram1200_run8.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941)) = box17503_15_gram1200_run16 := by decide +kernel

private def box17503_15_gram1200_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1200_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a9))).map Grid.toRows)
private def box17503_15_gram1200_run24 : Option (Grid 11) := box17503_15_gram1200_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run24_eq : (box17503_15_gram1200_run16.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a9)) = box17503_15_gram1200_run24 := by decide +kernel

private def box17503_15_gram1200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1200_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062))).map Grid.toRows)
private def box17503_15_gram1200_run32 : Option (Grid 11) := box17503_15_gram1200_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run32_eq : (box17503_15_gram1200_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846152605265718690648021505198619460849062)) = box17503_15_gram1200_run32 := by decide +kernel

private def box17503_15_gram1200_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1200_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608461526052))).map Grid.toRows)
private def box17503_15_gram1200_run40 : Option (Grid 11) := box17503_15_gram1200_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1200_run40_eq : (box17503_15_gram1200_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608461526052)) = box17503_15_gram1200_run40 := by decide +kernel

private theorem box17503_15_gram1200_run : box17503_15_gram1196_right.bind (run row17503Orientation.signs 47 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098718387a184a140a1a981a08190818031) = box17503_15_gram1200_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098718387a184a140a1a981a08190818031 box17503_15_gram1200_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098 box17503_15_gram1200_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941 box17503_15_gram1200_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a9 box17503_15_gram1200_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x863086106310619460846152605265718690648021505198619460849062 box17503_15_gram1200_run32_eq (box17503_15_gram1200_run40_eq)))))

def box17503_15_gram1200 : Tree 11 := .close 47 0x863086106310619460846152605265718690648021505198619460849062605292a186716571a2516480215061a995a8519861946084605275a18671a941849064a995a891a861a850a85198a098718387a184a140a1a981a08190818031
private theorem box17503_15_gram1200_checked : box17503_15_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1196_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1200_run (by decide +kernel)

def box17503_15_gram1196 : Tree 11 := .split 11 0x619464a995a895a39381a371a94191a861a8718387a1 1 8 (141423225660397) box17503_15_gram1197 box17503_15_gram1200
private theorem box17503_15_gram1196_checked : box17503_15_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1196_run box17503_15_gram1196_left_eq box17503_15_gram1196_right_eq box17503_15_gram1197_checked box17503_15_gram1200_checked

private def box17503_15_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1195_right.bind (run row17503Orientation.signs 1 0xa941))).map Grid.toRows)
private def box17503_15_gram1201_run0 : Option (Grid 11) := box17503_15_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1201_run0_eq : (box17503_15_gram1195_right.bind (run row17503Orientation.signs 1 0xa941)) = box17503_15_gram1201_run0 := by decide +kernel

private theorem box17503_15_gram1201_run : box17503_15_gram1195_right.bind (run row17503Orientation.signs 1 0xa941) = box17503_15_gram1201_run0 :=
  box17503_15_gram1201_run0_eq

private def box17503_15_gram1201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1201_run0 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1201_left : Option (Grid 11) := box17503_15_gram1201_leftRows.map Grid.ofRows
private theorem box17503_15_gram1201_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1201_run0 0 0 1 8 (141423225660397) false = box17503_15_gram1201_left := by decide +kernel

private def box17503_15_gram1201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1201_run0 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1201_right : Option (Grid 11) := box17503_15_gram1201_rightRows.map Grid.ofRows
private theorem box17503_15_gram1201_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1201_run0 0 0 1 8 (141423225660397) true = box17503_15_gram1201_right := by decide +kernel

private def box17503_15_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1201_left.bind (run row17503Orientation.signs 8 0xa28582a042a06052a251215051a850a89381a08190818031))).map Grid.toRows)
private def box17503_15_gram1202_run0 : Option (Grid 11) := box17503_15_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1202_run0_eq : (box17503_15_gram1201_left.bind (run row17503Orientation.signs 8 0xa28582a042a06052a251215051a850a89381a08190818031)) = box17503_15_gram1202_run0 := by decide +kernel

private def box17503_15_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1202_run0.bind (run row17503Orientation.signs 4 0xa28582a042a06052))).map Grid.toRows)
private def box17503_15_gram1202_run8 : Option (Grid 11) := box17503_15_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1202_run8_eq : (box17503_15_gram1202_run0.bind (run row17503Orientation.signs 4 0xa28582a042a06052)) = box17503_15_gram1202_run8 := by decide +kernel

private theorem box17503_15_gram1202_run : box17503_15_gram1201_left.bind (run row17503Orientation.signs 12 0xa28582a042a06052a251215051a850a89381a08190818031) = box17503_15_gram1202_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a042a06052a251215051a850a89381a08190818031 box17503_15_gram1202_run0_eq (box17503_15_gram1202_run8_eq)

private def box17503_15_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1202_run8 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1202_left : Option (Grid 11) := box17503_15_gram1202_leftRows.map Grid.ofRows
private theorem box17503_15_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1202_run8 0 0 1 10 (145841692991968) false = box17503_15_gram1202_left := by decide +kernel

private def box17503_15_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1202_run8 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1202_right : Option (Grid 11) := box17503_15_gram1202_rightRows.map Grid.ofRows
private theorem box17503_15_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1202_run8 0 0 1 10 (145841692991968) true = box17503_15_gram1202_right := by decide +kernel

private def box17503_15_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1202_left.bind (run row17503Orientation.signs 8 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943954354a1438182a084a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram1203_run0 : Option (Grid 11) := box17503_15_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1203_run0_eq : (box17503_15_gram1202_left.bind (run row17503Orientation.signs 8 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943954354a1438182a084a140a1a381a081)) = box17503_15_gram1203_run0 := by decide +kernel

private def box17503_15_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1203_run0.bind (run row17503Orientation.signs 8 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943))).map Grid.toRows)
private def box17503_15_gram1203_run8 : Option (Grid 11) := box17503_15_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1203_run8_eq : (box17503_15_gram1203_run0.bind (run row17503Orientation.signs 8 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943)) = box17503_15_gram1203_run8 := by decide +kernel

private def box17503_15_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1203_run8.bind (run row17503Orientation.signs 7 0xa04240a1a041a290a980a9404210))).map Grid.toRows)
private def box17503_15_gram1203_run16 : Option (Grid 11) := box17503_15_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1203_run16_eq : (box17503_15_gram1203_run8.bind (run row17503Orientation.signs 7 0xa04240a1a041a290a980a9404210)) = box17503_15_gram1203_run16 := by decide +kernel

private theorem box17503_15_gram1203_run : box17503_15_gram1202_left.bind (run row17503Orientation.signs 23 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943954354a1438182a084a140a1a381a081) = box17503_15_gram1203_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943954354a1438182a084a140a1a381a081 box17503_15_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943 box17503_15_gram1203_run8_eq (box17503_15_gram1203_run16_eq))

def box17503_15_gram1203 : Tree 11 := .close 23 0xa04240a1a041a290a980a9404210409890a2a092905292a121a0a285a943954354a1438182a084a140a1a381a081
private theorem box17503_15_gram1203_checked : box17503_15_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1203_run (by decide +kernel)

private def box17503_15_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1202_right.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a851a850a886a7718387a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1204_run0 : Option (Grid 11) := box17503_15_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1204_run0_eq : (box17503_15_gram1202_right.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a851a850a886a7718387a184a140a1a081)) = box17503_15_gram1204_run0 := by decide +kernel

private def box17503_15_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1204_run0.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a8))).map Grid.toRows)
private def box17503_15_gram1204_run8 : Option (Grid 11) := box17503_15_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1204_run8_eq : (box17503_15_gram1204_run0.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a8)) = box17503_15_gram1204_run8 := by decide +kernel

private def box17503_15_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1204_run8.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a1))).map Grid.toRows)
private def box17503_15_gram1204_run16 : Option (Grid 11) := box17503_15_gram1204_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1204_run16_eq : (box17503_15_gram1204_run8.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a1)) = box17503_15_gram1204_run16 := by decide +kernel

private def box17503_15_gram1204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1204_run16.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a064806120))).map Grid.toRows)
private def box17503_15_gram1204_run24 : Option (Grid 11) := box17503_15_gram1204_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1204_run24_eq : (box17503_15_gram1204_run16.bind (run row17503Orientation.signs 8 0x6094905260524052504292a142a190816571a94121a064806120)) = box17503_15_gram1204_run24 := by decide +kernel

private def box17503_15_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1204_run24.bind (run row17503Orientation.signs 5 0x60949052605240525042))).map Grid.toRows)
private def box17503_15_gram1204_run32 : Option (Grid 11) := box17503_15_gram1204_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1204_run32_eq : (box17503_15_gram1204_run24.bind (run row17503Orientation.signs 5 0x60949052605240525042)) = box17503_15_gram1204_run32 := by decide +kernel

private theorem box17503_15_gram1204_run : box17503_15_gram1202_right.bind (run row17503Orientation.signs 37 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a851a850a886a7718387a184a140a1a081) = box17503_15_gram1204_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a851a850a886a7718387a184a140a1a081 box17503_15_gram1204_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a8 box17503_15_gram1204_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a1 box17503_15_gram1204_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x6094905260524052504292a142a190816571a94121a064806120 box17503_15_gram1204_run24_eq (box17503_15_gram1204_run32_eq))))

def box17503_15_gram1204 : Tree 11 := .close 37 0x6094905260524052504292a142a190816571a94121a0648061204296a28591a4619471839543605287a175a154a192a1a94182a021a0648091a851a850a886a7718387a184a140a1a081
private theorem box17503_15_gram1204_checked : box17503_15_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1204_run (by decide +kernel)

def box17503_15_gram1202 : Tree 11 := .split 12 0xa28582a042a06052a251215051a850a89381a08190818031 1 10 (145841692991968) box17503_15_gram1203 box17503_15_gram1204
private theorem box17503_15_gram1202_checked : box17503_15_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1201_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1202_run box17503_15_gram1202_left_eq box17503_15_gram1202_right_eq box17503_15_gram1203_checked box17503_15_gram1204_checked

private def box17503_15_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1201_right.bind (run row17503Orientation.signs 8 0x86715198619464a995a895a3605293819081a371a94191a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_15_gram1205_run0 : Option (Grid 11) := box17503_15_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1205_run0_eq : (box17503_15_gram1201_right.bind (run row17503Orientation.signs 8 0x86715198619464a995a895a3605293819081a371a94191a850a8718387a1a0818031)) = box17503_15_gram1205_run0 := by decide +kernel

private def box17503_15_gram1205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1205_run0.bind (run row17503Orientation.signs 8 0x86715198619464a995a895a3605293819081))).map Grid.toRows)
private def box17503_15_gram1205_run8 : Option (Grid 11) := box17503_15_gram1205_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1205_run8_eq : (box17503_15_gram1205_run0.bind (run row17503Orientation.signs 8 0x86715198619464a995a895a3605293819081)) = box17503_15_gram1205_run8 := by decide +kernel

private def box17503_15_gram1205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1205_run8.bind (run row17503Orientation.signs 1 0x8671))).map Grid.toRows)
private def box17503_15_gram1205_run16 : Option (Grid 11) := box17503_15_gram1205_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1205_run16_eq : (box17503_15_gram1205_run8.bind (run row17503Orientation.signs 1 0x8671)) = box17503_15_gram1205_run16 := by decide +kernel

private theorem box17503_15_gram1205_run : box17503_15_gram1201_right.bind (run row17503Orientation.signs 17 0x86715198619464a995a895a3605293819081a371a94191a850a8718387a1a0818031) = box17503_15_gram1205_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x86715198619464a995a895a3605293819081a371a94191a850a8718387a1a0818031 box17503_15_gram1205_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x86715198619464a995a895a3605293819081 box17503_15_gram1205_run8_eq (box17503_15_gram1205_run16_eq))

private def box17503_15_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1205_run16 0 0 1 10 (145841692991968) false).map Grid.toRows)
private def box17503_15_gram1205_left : Option (Grid 11) := box17503_15_gram1205_leftRows.map Grid.ofRows
private theorem box17503_15_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1205_run16 0 0 1 10 (145841692991968) false = box17503_15_gram1205_left := by decide +kernel

private def box17503_15_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1205_run16 0 0 1 10 (145841692991968) true).map Grid.toRows)
private def box17503_15_gram1205_right : Option (Grid 11) := box17503_15_gram1205_rightRows.map Grid.ofRows
private theorem box17503_15_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1205_run16 0 0 1 10 (145841692991968) true = box17503_15_gram1205_right := by decide +kernel

private def box17503_15_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1205_left.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052a2516480215050a875a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram1206_run0 : Option (Grid 11) := box17503_15_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1206_run0_eq : (box17503_15_gram1205_left.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052a2516480215050a875a184a140a1a081)) = box17503_15_gram1206_run0 := by decide +kernel

private def box17503_15_gram1206_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1206_run0.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052))).map Grid.toRows)
private def box17503_15_gram1206_run8 : Option (Grid 11) := box17503_15_gram1206_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1206_run8_eq : (box17503_15_gram1206_run0.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052)) = box17503_15_gram1206_run8 := by decide +kernel

private def box17503_15_gram1206_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1206_run8.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a18671))).map Grid.toRows)
private def box17503_15_gram1206_run16 : Option (Grid 11) := box17503_15_gram1206_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1206_run16_eq : (box17503_15_gram1206_run8.bind (run row17503Orientation.signs 8 0x906260526081657186906120619460849062605292a18671)) = box17503_15_gram1206_run16 := by decide +kernel

private def box17503_15_gram1206_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1206_run16.bind (run row17503Orientation.signs 4 0x9062605260816571))).map Grid.toRows)
private def box17503_15_gram1206_run24 : Option (Grid 11) := box17503_15_gram1206_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1206_run24_eq : (box17503_15_gram1206_run16.bind (run row17503Orientation.signs 4 0x9062605260816571)) = box17503_15_gram1206_run24 := by decide +kernel

private theorem box17503_15_gram1206_run : box17503_15_gram1205_left.bind (run row17503Orientation.signs 28 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052a2516480215050a875a184a140a1a081) = box17503_15_gram1206_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052a2516480215050a875a184a140a1a081 box17503_15_gram1206_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052 box17503_15_gram1206_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x906260526081657186906120619460849062605292a18671 box17503_15_gram1206_run16_eq (box17503_15_gram1206_run24_eq)))

def box17503_15_gram1206 : Tree 11 := .close 28 0x906260526081657186906120619460849062605292a186716571a25121a064806120619460846052a2516480215050a875a184a140a1a081
private theorem box17503_15_gram1206_checked : box17503_15_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1205_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1206_run (by decide +kernel)

private def box17503_15_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1205_right.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8519886a791a487a184a140a1a081a031))).map Grid.toRows)
private def box17503_15_gram1207_run0 : Option (Grid 11) := box17503_15_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1207_run0_eq : (box17503_15_gram1205_right.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8519886a791a487a184a140a1a081a031)) = box17503_15_gram1207_run0 := by decide +kernel

private def box17503_15_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1207_run0.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8))).map Grid.toRows)
private def box17503_15_gram1207_run8 : Option (Grid 11) := box17503_15_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1207_run8_eq : (box17503_15_gram1207_run0.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8)) = box17503_15_gram1207_run8 := by decide +kernel

private def box17503_15_gram1207_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1207_run8.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a186716571648021505198))).map Grid.toRows)
private def box17503_15_gram1207_run16 : Option (Grid 11) := box17503_15_gram1207_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1207_run16_eq : (box17503_15_gram1207_run8.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a25186906120619460849062605292a186716571648021505198)) = box17503_15_gram1207_run16 := by decide +kernel

private def box17503_15_gram1207_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1207_run16.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a2518690612061946084))).map Grid.toRows)
private def box17503_15_gram1207_run24 : Option (Grid 11) := box17503_15_gram1207_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1207_run24_eq : (box17503_15_gram1207_run16.bind (run row17503Orientation.signs 8 0x9062605292a1908160816571a2518690612061946084)) = box17503_15_gram1207_run24 := by decide +kernel

private def box17503_15_gram1207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1207_run24.bind (run row17503Orientation.signs 3 0x9062605292a1))).map Grid.toRows)
private def box17503_15_gram1207_run32 : Option (Grid 11) := box17503_15_gram1207_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1207_run32_eq : (box17503_15_gram1207_run24.bind (run row17503Orientation.signs 3 0x9062605292a1)) = box17503_15_gram1207_run32 := by decide +kernel

private theorem box17503_15_gram1207_run : box17503_15_gram1205_right.bind (run row17503Orientation.signs 35 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8519886a791a487a184a140a1a081a031) = box17503_15_gram1207_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8519886a791a487a184a140a1a081a031 box17503_15_gram1207_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8 box17503_15_gram1207_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x9062605292a1908160816571a25186906120619460849062605292a186716571648021505198 box17503_15_gram1207_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x9062605292a1908160816571a2518690612061946084 box17503_15_gram1207_run24_eq (box17503_15_gram1207_run32_eq))))

def box17503_15_gram1207 : Tree 11 := .close 35 0x9062605292a1908160816571a25186906120619460849062605292a18671657164802150519861946084605275a1648091a861a850a8519886a791a487a184a140a1a081a031
private theorem box17503_15_gram1207_checked : box17503_15_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1205_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1207_run (by decide +kernel)

def box17503_15_gram1205 : Tree 11 := .split 17 0x86715198619464a995a895a3605293819081a371a94191a850a8718387a1a0818031 1 10 (145841692991968) box17503_15_gram1206 box17503_15_gram1207
private theorem box17503_15_gram1205_checked : box17503_15_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1201_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1205_run box17503_15_gram1205_left_eq box17503_15_gram1205_right_eq box17503_15_gram1206_checked box17503_15_gram1207_checked

def box17503_15_gram1201 : Tree 11 := .split 1 0xa941 1 8 (141423225660397) box17503_15_gram1202 box17503_15_gram1205
private theorem box17503_15_gram1201_checked : box17503_15_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1195_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1201_run box17503_15_gram1201_left_eq box17503_15_gram1201_right_eq box17503_15_gram1202_checked box17503_15_gram1205_checked

def box17503_15_gram1195 : Tree 11 := .split 14 0x5043438154a1903153a891a851a891a451a484a140a1a381a081a031 8 10 (-115145091884018) box17503_15_gram1196 box17503_15_gram1201
private theorem box17503_15_gram1195_checked : box17503_15_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1195_run box17503_15_gram1195_left_eq box17503_15_gram1195_right_eq box17503_15_gram1196_checked box17503_15_gram1201_checked

def box17503_15_gram1181 : Tree 11 := .split 1 0x9381 1 10 (139702372770378) box17503_15_gram1182 box17503_15_gram1195
theorem box17503_15_gram1181_checked : box17503_15_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1165_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1181_run box17503_15_gram1181_left_eq box17503_15_gram1181_right_eq box17503_15_gram1182_checked box17503_15_gram1195_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
