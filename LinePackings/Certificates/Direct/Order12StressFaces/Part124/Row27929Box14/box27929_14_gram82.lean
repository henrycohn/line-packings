module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box14.Bounds

/-! # Gram checks for row 27929 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27929_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram0_right.bind (run row27929Orientation.signs 6 0x321021303210213075633271))).map Grid.toRows)
private def box27929_14_gram82_run0 : Option (Grid 12) := box27929_14_gram82_run0Rows.map Grid.ofRows
private theorem box27929_14_gram82_run0_eq : (box27929_14_gram0_right.bind (run row27929Orientation.signs 6 0x321021303210213075633271)) = box27929_14_gram82_run0 := by decide +kernel

private theorem box27929_14_gram82_run : box27929_14_gram0_right.bind (run row27929Orientation.signs 6 0x321021303210213075633271) = box27929_14_gram82_run0 :=
  box27929_14_gram82_run0_eq

private def box27929_14_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram82_run0 0 0 0 7 (113151385063789) false).map Grid.toRows)
private def box27929_14_gram82_left : Option (Grid 12) := box27929_14_gram82_leftRows.map Grid.ofRows
private theorem box27929_14_gram82_left_eq : splitChild? row27929Orientation.signs box27929_14_gram82_run0 0 0 0 7 (113151385063789) false = box27929_14_gram82_left := by decide +kernel

private def box27929_14_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram82_run0 0 0 0 7 (113151385063789) true).map Grid.toRows)
private def box27929_14_gram82_right : Option (Grid 12) := box27929_14_gram82_rightRows.map Grid.ofRows
private theorem box27929_14_gram82_right_eq : splitChild? row27929Orientation.signs box27929_14_gram82_run0 0 0 0 7 (113151385063789) true = box27929_14_gram82_right := by decide +kernel

private def box27929_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram82_left.bind (run row27929Orientation.signs 32 0xb38775b37163703263215321213073203210b38752b33270213073203210b387703232702130732032107032a28150315321327021303210613270325021213032103270213082735263703232707320))).map Grid.toRows)
private def box27929_14_gram83_run0 : Option (Grid 12) := box27929_14_gram83_run0Rows.map Grid.ofRows
private theorem box27929_14_gram83_run0_eq : (box27929_14_gram82_left.bind (run row27929Orientation.signs 32 0xb38775b37163703263215321213073203210b38752b33270213073203210b387703232702130732032107032a28150315321327021303210613270325021213032103270213082735263703232707320)) = box27929_14_gram83_run0 := by decide +kernel

private def box27929_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram83_run0.bind (run row27929Orientation.signs 8 0xb38775b3716370326321532121307320))).map Grid.toRows)
private def box27929_14_gram83_run32 : Option (Grid 12) := box27929_14_gram83_run32Rows.map Grid.ofRows
private theorem box27929_14_gram83_run32_eq : (box27929_14_gram83_run0.bind (run row27929Orientation.signs 8 0xb38775b3716370326321532121307320)) = box27929_14_gram83_run32 := by decide +kernel

private theorem box27929_14_gram83_run : box27929_14_gram82_left.bind (run row27929Orientation.signs 40 0xb38775b37163703263215321213073203210b38752b33270213073203210b387703232702130732032107032a28150315321327021303210613270325021213032103270213082735263703232707320) = box27929_14_gram83_run32 :=
  run_from_eq row27929Orientation.signs 32 8 0xb38775b37163703263215321213073203210b38752b33270213073203210b387703232702130732032107032a28150315321327021303210613270325021213032103270213082735263703232707320 box27929_14_gram83_run0_eq (box27929_14_gram83_run32_eq)

private def box27929_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram83_run32 0 0 0 7 (96617656015372) false).map Grid.toRows)
private def box27929_14_gram83_left : Option (Grid 12) := box27929_14_gram83_leftRows.map Grid.ofRows
private theorem box27929_14_gram83_left_eq : splitChild? row27929Orientation.signs box27929_14_gram83_run32 0 0 0 7 (96617656015372) false = box27929_14_gram83_left := by decide +kernel

private def box27929_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram83_run32 0 0 0 7 (96617656015372) true).map Grid.toRows)
private def box27929_14_gram83_right : Option (Grid 12) := box27929_14_gram83_rightRows.map Grid.ofRows
private theorem box27929_14_gram83_right_eq : splitChild? row27929Orientation.signs box27929_14_gram83_run32 0 0 0 7 (96617656015372) true = box27929_14_gram83_right := by decide +kernel

private def box27929_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram83_left.bind (run row27929Orientation.signs 11 0x107575b3716353715071632132707130732075103210))).map Grid.toRows)
private def box27929_14_gram84_run0 : Option (Grid 12) := box27929_14_gram84_run0Rows.map Grid.ofRows
private theorem box27929_14_gram84_run0_eq : (box27929_14_gram83_left.bind (run row27929Orientation.signs 11 0x107575b3716353715071632132707130732075103210)) = box27929_14_gram84_run0 := by decide +kernel

private theorem box27929_14_gram84_run : box27929_14_gram83_left.bind (run row27929Orientation.signs 11 0x107575b3716353715071632132707130732075103210) = box27929_14_gram84_run0 :=
  box27929_14_gram84_run0_eq

def box27929_14_gram84 : Tree 12 := .close 11 0x107575b3716353715071632132707130732075103210
private theorem box27929_14_gram84_checked : box27929_14_gram84.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram84_run (by decide +kernel)

private def box27929_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram83_right.bind (run row27929Orientation.signs 32 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b3829381939783827380737392916261325321918021303210b387b28752b38293819397839283827390738073739291629180213073203210b28782939783928382738073532121307320751032103270713021303210))).map Grid.toRows)
private def box27929_14_gram85_run0 : Option (Grid 12) := box27929_14_gram85_run0Rows.map Grid.ofRows
private theorem box27929_14_gram85_run0_eq : (box27929_14_gram83_right.bind (run row27929Orientation.signs 32 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b3829381939783827380737392916261325321918021303210b387b28752b38293819397839283827390738073739291629180213073203210b28782939783928382738073532121307320751032103270713021303210)) = box27929_14_gram85_run0 := by decide +kernel

private def box27929_14_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram85_run0.bind (run row27929Orientation.signs 32 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b382938193978382738073739291626132532191802130))).map Grid.toRows)
private def box27929_14_gram85_run32 : Option (Grid 12) := box27929_14_gram85_run32Rows.map Grid.ofRows
private theorem box27929_14_gram85_run32_eq : (box27929_14_gram85_run0.bind (run row27929Orientation.signs 32 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b382938193978382738073739291626132532191802130)) = box27929_14_gram85_run32 := by decide +kernel

private def box27929_14_gram85_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram85_run32.bind (run row27929Orientation.signs 18 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a29695766175))).map Grid.toRows)
private def box27929_14_gram85_run64 : Option (Grid 12) := box27929_14_gram85_run64Rows.map Grid.ofRows
private theorem box27929_14_gram85_run64_eq : (box27929_14_gram85_run32.bind (run row27929Orientation.signs 18 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a29695766175)) = box27929_14_gram85_run64 := by decide +kernel

private theorem box27929_14_gram85_run : box27929_14_gram83_right.bind (run row27929Orientation.signs 82 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b3829381939783827380737392916261325321918021303210b387b28752b38293819397839283827390738073739291629180213073203210b28782939783928382738073532121307320751032103270713021303210) = box27929_14_gram85_run64 :=
  run_from_eq row27929Orientation.signs 32 50 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b3829381939783827380737392916261325321918021303210b387b28752b38293819397839283827390738073739291629180213073203210b28782939783928382738073532121307320751032103270713021303210 box27929_14_gram85_run0_eq (run_from_eq row27929Orientation.signs 32 18 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b382938193978382738073739291626132532191802130 box27929_14_gram85_run32_eq (box27929_14_gram85_run64_eq))

def box27929_14_gram85 : Tree 12 := .close 82 0x517075b8509885b771a475b380737392a1625321213085103297b387a796a2969576617575b352b38193978392838273907380737392507180517621532191802130321085b7b387b28775b352b3829381939783827380737392916261325321918021303210b387b28752b38293819397839283827390738073739291629180213073203210b28782939783928382738073532121307320751032103270713021303210
private theorem box27929_14_gram85_checked : box27929_14_gram85.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram85_run (by decide +kernel)

def box27929_14_gram83 : Tree 12 := .split 40 0xb38775b37163703263215321213073203210b38752b33270213073203210b387703232702130732032107032a28150315321327021303210613270325021213032103270213082735263703232707320 0 7 (96617656015372) box27929_14_gram84 box27929_14_gram85
private theorem box27929_14_gram83_checked : box27929_14_gram83.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram82_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram83_run box27929_14_gram83_left_eq box27929_14_gram83_right_eq box27929_14_gram84_checked box27929_14_gram85_checked

private theorem box27929_14_gram86_run : box27929_14_gram82_right.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram82_right :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram82_right

private def box27929_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram82_right 0 0 3 7 (158158644238506) false).map Grid.toRows)
private def box27929_14_gram86_left : Option (Grid 12) := box27929_14_gram86_leftRows.map Grid.ofRows
private theorem box27929_14_gram86_left_eq : splitChild? row27929Orientation.signs box27929_14_gram82_right 0 0 3 7 (158158644238506) false = box27929_14_gram86_left := by decide +kernel

private def box27929_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram82_right 0 0 3 7 (158158644238506) true).map Grid.toRows)
private def box27929_14_gram86_right : Option (Grid 12) := box27929_14_gram86_rightRows.map Grid.ofRows
private theorem box27929_14_gram86_right_eq : splitChild? row27929Orientation.signs box27929_14_gram82_right 0 0 3 7 (158158644238506) true = box27929_14_gram86_right := by decide +kernel

private def box27929_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram86_left.bind (run row27929Orientation.signs 7 0x75b37092916221303297b3879783))).map Grid.toRows)
private def box27929_14_gram87_run0 : Option (Grid 12) := box27929_14_gram87_run0Rows.map Grid.ofRows
private theorem box27929_14_gram87_run0_eq : (box27929_14_gram86_left.bind (run row27929Orientation.signs 7 0x75b37092916221303297b3879783)) = box27929_14_gram87_run0 := by decide +kernel

private theorem box27929_14_gram87_run : box27929_14_gram86_left.bind (run row27929Orientation.signs 7 0x75b37092916221303297b3879783) = box27929_14_gram87_run0 :=
  box27929_14_gram87_run0_eq

private def box27929_14_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram87_run0 0 0 0 7 (133155937587809) false).map Grid.toRows)
private def box27929_14_gram87_left : Option (Grid 12) := box27929_14_gram87_leftRows.map Grid.ofRows
private theorem box27929_14_gram87_left_eq : splitChild? row27929Orientation.signs box27929_14_gram87_run0 0 0 0 7 (133155937587809) false = box27929_14_gram87_left := by decide +kernel

private def box27929_14_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram87_run0 0 0 0 7 (133155937587809) true).map Grid.toRows)
private def box27929_14_gram87_right : Option (Grid 12) := box27929_14_gram87_rightRows.map Grid.ofRows
private theorem box27929_14_gram87_right_eq : splitChild? row27929Orientation.signs box27929_14_gram87_run0 0 0 0 7 (133155937587809) true = box27929_14_gram87_right := by decide +kernel

private theorem box27929_14_gram88_run : box27929_14_gram87_left.bind (run row27929Orientation.signs 0 0x0) = box27929_14_gram87_left :=
  run_from_zero row27929Orientation.signs 0 box27929_14_gram87_left

private def box27929_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram87_left 0 0 3 7 (139942507425835) false).map Grid.toRows)
private def box27929_14_gram88_left : Option (Grid 12) := box27929_14_gram88_leftRows.map Grid.ofRows
private theorem box27929_14_gram88_left_eq : splitChild? row27929Orientation.signs box27929_14_gram87_left 0 0 3 7 (139942507425835) false = box27929_14_gram88_left := by decide +kernel

private def box27929_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_14_gram87_left 0 0 3 7 (139942507425835) true).map Grid.toRows)
private def box27929_14_gram88_right : Option (Grid 12) := box27929_14_gram88_rightRows.map Grid.ofRows
private theorem box27929_14_gram88_right_eq : splitChild? row27929Orientation.signs box27929_14_gram87_left 0 0 3 7 (139942507425835) true = box27929_14_gram88_right := by decide +kernel

private def box27929_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram88_left.bind (run row27929Orientation.signs 9 0x109391729072916221303297978332707130))).map Grid.toRows)
private def box27929_14_gram89_run0 : Option (Grid 12) := box27929_14_gram89_run0Rows.map Grid.ofRows
private theorem box27929_14_gram89_run0_eq : (box27929_14_gram88_left.bind (run row27929Orientation.signs 9 0x109391729072916221303297978332707130)) = box27929_14_gram89_run0 := by decide +kernel

private theorem box27929_14_gram89_run : box27929_14_gram88_left.bind (run row27929Orientation.signs 9 0x109391729072916221303297978332707130) = box27929_14_gram89_run0 :=
  box27929_14_gram89_run0_eq

def box27929_14_gram89 : Tree 12 := .close 9 0x109391729072916221303297978332707130
private theorem box27929_14_gram89_checked : box27929_14_gram89.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram88_left = true :=
  Tree.checkToFrom_close_eq box27929_14_gram89_run (by decide +kernel)

private def box27929_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram88_right.bind (run row27929Orientation.signs 14 0x43b5b475b37575b354b35463b453b471547163715371437175317130))).map Grid.toRows)
private def box27929_14_gram90_run0 : Option (Grid 12) := box27929_14_gram90_run0Rows.map Grid.ofRows
private theorem box27929_14_gram90_run0_eq : (box27929_14_gram88_right.bind (run row27929Orientation.signs 14 0x43b5b475b37575b354b35463b453b471547163715371437175317130)) = box27929_14_gram90_run0 := by decide +kernel

private theorem box27929_14_gram90_run : box27929_14_gram88_right.bind (run row27929Orientation.signs 14 0x43b5b475b37575b354b35463b453b471547163715371437175317130) = box27929_14_gram90_run0 :=
  box27929_14_gram90_run0_eq

def box27929_14_gram90 : Tree 12 := .close 14 0x43b5b475b37575b354b35463b453b471547163715371437175317130
private theorem box27929_14_gram90_checked : box27929_14_gram90.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram90_run (by decide +kernel)

def box27929_14_gram88 : Tree 12 := .split 0 0x0 3 7 (139942507425835) box27929_14_gram89 box27929_14_gram90
private theorem box27929_14_gram88_checked : box27929_14_gram88.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram87_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram88_run box27929_14_gram88_left_eq box27929_14_gram88_right_eq box27929_14_gram89_checked box27929_14_gram90_checked

private def box27929_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram87_right.bind (run row27929Orientation.signs 6 0x109391739072913232707310))).map Grid.toRows)
private def box27929_14_gram91_run0 : Option (Grid 12) := box27929_14_gram91_run0Rows.map Grid.ofRows
private theorem box27929_14_gram91_run0_eq : (box27929_14_gram87_right.bind (run row27929Orientation.signs 6 0x109391739072913232707310)) = box27929_14_gram91_run0 := by decide +kernel

private theorem box27929_14_gram91_run : box27929_14_gram87_right.bind (run row27929Orientation.signs 6 0x109391739072913232707310) = box27929_14_gram91_run0 :=
  box27929_14_gram91_run0_eq

def box27929_14_gram91 : Tree 12 := .close 6 0x109391739072913232707310
private theorem box27929_14_gram91_checked : box27929_14_gram91.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram87_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram91_run (by decide +kernel)

def box27929_14_gram87 : Tree 12 := .split 7 0x75b37092916221303297b3879783 0 7 (133155937587809) box27929_14_gram88 box27929_14_gram91
private theorem box27929_14_gram87_checked : box27929_14_gram87.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram86_left = true :=
  Tree.checkToFrom_split_eq box27929_14_gram87_run box27929_14_gram87_left_eq box27929_14_gram87_right_eq box27929_14_gram88_checked box27929_14_gram91_checked

private def box27929_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_14_gram86_right.bind (run row27929Orientation.signs 1 0x7631))).map Grid.toRows)
private def box27929_14_gram92_run0 : Option (Grid 12) := box27929_14_gram92_run0Rows.map Grid.ofRows
private theorem box27929_14_gram92_run0_eq : (box27929_14_gram86_right.bind (run row27929Orientation.signs 1 0x7631)) = box27929_14_gram92_run0 := by decide +kernel

private theorem box27929_14_gram92_run : box27929_14_gram86_right.bind (run row27929Orientation.signs 1 0x7631) = box27929_14_gram92_run0 :=
  box27929_14_gram92_run0_eq

def box27929_14_gram92 : Tree 12 := .close 1 0x7631
private theorem box27929_14_gram92_checked : box27929_14_gram92.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box27929_14_gram92_run (by decide +kernel)

def box27929_14_gram86 : Tree 12 := .split 0 0x0 3 7 (158158644238506) box27929_14_gram87 box27929_14_gram92
private theorem box27929_14_gram86_checked : box27929_14_gram86.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram82_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram86_run box27929_14_gram86_left_eq box27929_14_gram86_right_eq box27929_14_gram87_checked box27929_14_gram92_checked

def box27929_14_gram82 : Tree 12 := .split 6 0x321021303210213075633271 0 7 (113151385063789) box27929_14_gram83 box27929_14_gram86
theorem box27929_14_gram82_checked : box27929_14_gram82.checkToFrom row27929Orientation.signs (fun _ => false) box27929_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27929_14_gram82_run box27929_14_gram82_left_eq box27929_14_gram82_right_eq box27929_14_gram83_checked box27929_14_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
