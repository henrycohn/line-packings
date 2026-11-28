module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box01.Bounds

/-! # Gram checks for row 5674 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_1_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram1_right.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_1_gram37_run0 : Option (Grid 12) := box5674_1_gram37_run0Rows.map Grid.ofRows
private theorem box5674_1_gram37_run0_eq : (box5674_1_gram1_right.bind (run row5674Orientation.signs 1 0x8194)) = box5674_1_gram37_run0 := by decide +kernel

private theorem box5674_1_gram37_run : box5674_1_gram1_right.bind (run row5674Orientation.signs 1 0x8194) = box5674_1_gram37_run0 :=
  box5674_1_gram37_run0_eq

private def box5674_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram37_run0 0 0 3 9 (-100705256340304) false).map Grid.toRows)
private def box5674_1_gram37_left : Option (Grid 12) := box5674_1_gram37_leftRows.map Grid.ofRows
private theorem box5674_1_gram37_left_eq : splitChild? row5674Orientation.signs box5674_1_gram37_run0 0 0 3 9 (-100705256340304) false = box5674_1_gram37_left := by decide +kernel

private def box5674_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram37_run0 0 0 3 9 (-100705256340304) true).map Grid.toRows)
private def box5674_1_gram37_right : Option (Grid 12) := box5674_1_gram37_rightRows.map Grid.ofRows
private theorem box5674_1_gram37_right_eq : splitChild? row5674Orientation.signs box5674_1_gram37_run0 0 0 3 9 (-100705256340304) true = box5674_1_gram37_right := by decide +kernel

private def box5674_1_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram37_left.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296932121303210329693212130321032969132932121303210329693212130321032969132932121304210329693219132))).map Grid.toRows)
private def box5674_1_gram38_run0 : Option (Grid 12) := box5674_1_gram38_run0Rows.map Grid.ofRows
private theorem box5674_1_gram38_run0_eq : (box5674_1_gram37_left.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296932121303210329693212130321032969132932121303210329693212130321032969132932121304210329693219132)) = box5674_1_gram38_run0 := by decide +kernel

private def box5674_1_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run0.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b932913293212130321032969321213032103296932121303210329691329321213032103296932121303210))).map Grid.toRows)
private def box5674_1_gram38_run8 : Option (Grid 12) := box5674_1_gram38_run8Rows.map Grid.ofRows
private theorem box5674_1_gram38_run8_eq : (box5674_1_gram38_run0.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b932913293212130321032969321213032103296932121303210329691329321213032103296932121303210)) = box5674_1_gram38_run8 := by decide +kernel

private def box5674_1_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run8.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b9329132932121303210329693212130321032969321213032103296))).map Grid.toRows)
private def box5674_1_gram38_run16 : Option (Grid 12) := box5674_1_gram38_run16Rows.map Grid.ofRows
private theorem box5674_1_gram38_run16_eq : (box5674_1_gram38_run8.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b9329132932121303210329693212130321032969321213032103296)) = box5674_1_gram38_run16 := by decide +kernel

private def box5674_1_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run16.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296))).map Grid.toRows)
private def box5674_1_gram38_run24 : Option (Grid 12) := box5674_1_gram38_run24Rows.map Grid.ofRows
private theorem box5674_1_gram38_run24_eq : (box5674_1_gram38_run16.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296)) = box5674_1_gram38_run24 := by decide +kernel

private def box5674_1_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run24.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296))).map Grid.toRows)
private def box5674_1_gram38_run32 : Option (Grid 12) := box5674_1_gram38_run32Rows.map Grid.ofRows
private theorem box5674_1_gram38_run32_eq : (box5674_1_gram38_run24.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296)) = box5674_1_gram38_run32 := by decide +kernel

private def box5674_1_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run32.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032))).map Grid.toRows)
private def box5674_1_gram38_run40 : Option (Grid 12) := box5674_1_gram38_run40Rows.map Grid.ofRows
private theorem box5674_1_gram38_run40_eq : (box5674_1_gram38_run32.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032)) = box5674_1_gram38_run40 := by decide +kernel

private def box5674_1_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run40.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430))).map Grid.toRows)
private def box5674_1_gram38_run48 : Option (Grid 12) := box5674_1_gram38_run48Rows.map Grid.ofRows
private theorem box5674_1_gram38_run48_eq : (box5674_1_gram38_run40.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430)) = box5674_1_gram38_run48 := by decide +kernel

private def box5674_1_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run48.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b932))).map Grid.toRows)
private def box5674_1_gram38_run56 : Option (Grid 12) := box5674_1_gram38_run56Rows.map Grid.ofRows
private theorem box5674_1_gram38_run56_eq : (box5674_1_gram38_run48.bind (run row5674Orientation.signs 8 0xb49632968294b194906380436492b162b932)) = box5674_1_gram38_run56 := by decide +kernel

private def box5674_1_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_run56.bind (run row5674Orientation.signs 1 0xb496))).map Grid.toRows)
private def box5674_1_gram38_run64 : Option (Grid 12) := box5674_1_gram38_run64Rows.map Grid.ofRows
private theorem box5674_1_gram38_run64_eq : (box5674_1_gram38_run56.bind (run row5674Orientation.signs 1 0xb496)) = box5674_1_gram38_run64 := by decide +kernel

private theorem box5674_1_gram38_run : box5674_1_gram37_left.bind (run row5674Orientation.signs 65 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296932121303210329693212130321032969132932121303210329693212130321032969132932121304210329693219132) = box5674_1_gram38_run64 :=
  run_from_eq row5674Orientation.signs 8 57 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296932121303210329693212130321032969132932121303210329693212130321032969132932121304210329693219132 box5674_1_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 49 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b932913293212130321032969321213032103296932121303210329691329321213032103296932121303210 box5674_1_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 41 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b9329132932121303210329693212130321032969321213032103296 box5674_1_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 33 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296 box5674_1_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 25 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296 box5674_1_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 17 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032 box5674_1_gram38_run40_eq (run_from_eq row5674Orientation.signs 8 9 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430 box5674_1_gram38_run48_eq (run_from_eq row5674Orientation.signs 8 1 0xb49632968294b194906380436492b162b932 box5674_1_gram38_run56_eq (box5674_1_gram38_run64_eq))))))))

private def box5674_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram38_run64 0 0 7 9 (-157065249771695) false).map Grid.toRows)
private def box5674_1_gram38_left : Option (Grid 12) := box5674_1_gram38_leftRows.map Grid.ofRows
private theorem box5674_1_gram38_left_eq : splitChild? row5674Orientation.signs box5674_1_gram38_run64 0 0 7 9 (-157065249771695) false = box5674_1_gram38_left := by decide +kernel

private def box5674_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram38_run64 0 0 7 9 (-157065249771695) true).map Grid.toRows)
private def box5674_1_gram38_right : Option (Grid 12) := box5674_1_gram38_rightRows.map Grid.ofRows
private theorem box5674_1_gram38_right_eq : splitChild? row5674Orientation.signs box5674_1_gram38_run64 0 0 7 9 (-157065249771695) true = box5674_1_gram38_right := by decide +kernel

private def box5674_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_left.bind (run row5674Orientation.signs 8 0x321021b6b18481929132b2918291987021303210))).map Grid.toRows)
private def box5674_1_gram39_run0 : Option (Grid 12) := box5674_1_gram39_run0Rows.map Grid.ofRows
private theorem box5674_1_gram39_run0_eq : (box5674_1_gram38_left.bind (run row5674Orientation.signs 8 0x321021b6b18481929132b2918291987021303210)) = box5674_1_gram39_run0 := by decide +kernel

private def box5674_1_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram39_run0.bind (run row5674Orientation.signs 2 0x321021b6))).map Grid.toRows)
private def box5674_1_gram39_run8 : Option (Grid 12) := box5674_1_gram39_run8Rows.map Grid.ofRows
private theorem box5674_1_gram39_run8_eq : (box5674_1_gram39_run0.bind (run row5674Orientation.signs 2 0x321021b6)) = box5674_1_gram39_run8 := by decide +kernel

private theorem box5674_1_gram39_run : box5674_1_gram38_left.bind (run row5674Orientation.signs 10 0x321021b6b18481929132b2918291987021303210) = box5674_1_gram39_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x321021b6b18481929132b2918291987021303210 box5674_1_gram39_run0_eq (box5674_1_gram39_run8_eq)

def box5674_1_gram39 : Tree 12 := .close 10 0x321021b6b18481929132b2918291987021303210
private theorem box5674_1_gram39_checked : box5674_1_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram38_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram39_run (by decide +kernel)

private def box5674_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram38_right.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210a397b3963296b9329132932121303210))).map Grid.toRows)
private def box5674_1_gram40_run0 : Option (Grid 12) := box5674_1_gram40_run0Rows.map Grid.ofRows
private theorem box5674_1_gram40_run0_eq : (box5674_1_gram38_right.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210a397b3963296b9329132932121303210)) = box5674_1_gram40_run0 := by decide +kernel

private def box5674_1_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run0.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210))).map Grid.toRows)
private def box5674_1_gram40_run8 : Option (Grid 12) := box5674_1_gram40_run8Rows.map Grid.ofRows
private theorem box5674_1_gram40_run8_eq : (box5674_1_gram40_run0.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210)) = box5674_1_gram40_run8 := by decide +kernel

private def box5674_1_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run8.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3))).map Grid.toRows)
private def box5674_1_gram40_run16 : Option (Grid 12) := box5674_1_gram40_run16Rows.map Grid.ofRows
private theorem box5674_1_gram40_run16_eq : (box5674_1_gram40_run8.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3)) = box5674_1_gram40_run16 := by decide +kernel

private def box5674_1_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run16.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194))).map Grid.toRows)
private def box5674_1_gram40_run24 : Option (Grid 12) := box5674_1_gram40_run24Rows.map Grid.ofRows
private theorem box5674_1_gram40_run24_eq : (box5674_1_gram40_run16.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194)) = box5674_1_gram40_run24 := by decide +kernel

private def box5674_1_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run24.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b9329132932121303210329691329321213032103296))).map Grid.toRows)
private def box5674_1_gram40_run32 : Option (Grid 12) := box5674_1_gram40_run32Rows.map Grid.ofRows
private theorem box5674_1_gram40_run32_eq : (box5674_1_gram40_run24.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b9329132932121303210329691329321213032103296)) = box5674_1_gram40_run32 := by decide +kernel

private def box5674_1_gram40_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run32.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321))).map Grid.toRows)
private def box5674_1_gram40_run40 : Option (Grid 12) := box5674_1_gram40_run40Rows.map Grid.ofRows
private theorem box5674_1_gram40_run40_eq : (box5674_1_gram40_run32.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321)) = box5674_1_gram40_run40 := by decide +kernel

private def box5674_1_gram40_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run40.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291))).map Grid.toRows)
private def box5674_1_gram40_run48 : Option (Grid 12) := box5674_1_gram40_run48Rows.map Grid.ofRows
private theorem box5674_1_gram40_run48_eq : (box5674_1_gram40_run40.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291)) = box5674_1_gram40_run48 := by decide +kernel

private def box5674_1_gram40_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run48.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a397))).map Grid.toRows)
private def box5674_1_gram40_run56 : Option (Grid 12) := box5674_1_gram40_run56Rows.map Grid.ofRows
private theorem box5674_1_gram40_run56_eq : (box5674_1_gram40_run48.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a397)) = box5674_1_gram40_run56 := by decide +kernel

private def box5674_1_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run56.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296))).map Grid.toRows)
private def box5674_1_gram40_run64 : Option (Grid 12) := box5674_1_gram40_run64Rows.map Grid.ofRows
private theorem box5674_1_gram40_run64_eq : (box5674_1_gram40_run56.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296)) = box5674_1_gram40_run64 := by decide +kernel

private def box5674_1_gram40_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run64.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b291))).map Grid.toRows)
private def box5674_1_gram40_run72 : Option (Grid 12) := box5674_1_gram40_run72Rows.map Grid.ofRows
private theorem box5674_1_gram40_run72_eq : (box5674_1_gram40_run64.bind (run row5674Orientation.signs 8 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b291)) = box5674_1_gram40_run72 := by decide +kernel

private def box5674_1_gram40_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_run72.bind (run row5674Orientation.signs 6 0xb4963296a295b194a2b3ba93))).map Grid.toRows)
private def box5674_1_gram40_run80 : Option (Grid 12) := box5674_1_gram40_run80Rows.map Grid.ofRows
private theorem box5674_1_gram40_run80_eq : (box5674_1_gram40_run72.bind (run row5674Orientation.signs 6 0xb4963296a295b194a2b3ba93)) = box5674_1_gram40_run80 := by decide +kernel

private theorem box5674_1_gram40_run : box5674_1_gram38_right.bind (run row5674Orientation.signs 86 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210a397b3963296b9329132932121303210) = box5674_1_gram40_run80 :=
  run_from_eq row5674Orientation.signs 8 78 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210a397b3963296b9329132932121303210 box5674_1_gram40_run0_eq (run_from_eq row5674Orientation.signs 8 70 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210 box5674_1_gram40_run8_eq (run_from_eq row5674Orientation.signs 8 62 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3 box5674_1_gram40_run16_eq (run_from_eq row5674Orientation.signs 8 54 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194 box5674_1_gram40_run24_eq (run_from_eq row5674Orientation.signs 8 46 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b9329132932121303210329691329321213032103296 box5674_1_gram40_run32_eq (run_from_eq row5674Orientation.signs 8 38 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321 box5674_1_gram40_run40_eq (run_from_eq row5674Orientation.signs 8 30 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291 box5674_1_gram40_run48_eq (run_from_eq row5674Orientation.signs 8 22 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a397 box5674_1_gram40_run56_eq (run_from_eq row5674Orientation.signs 8 14 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296 box5674_1_gram40_run64_eq (run_from_eq row5674Orientation.signs 8 6 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b291 box5674_1_gram40_run72_eq (box5674_1_gram40_run80_eq))))))))))

private def box5674_1_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram40_run80 0 0 7 9 (-133334497181353) false).map Grid.toRows)
private def box5674_1_gram40_left : Option (Grid 12) := box5674_1_gram40_leftRows.map Grid.ofRows
private theorem box5674_1_gram40_left_eq : splitChild? row5674Orientation.signs box5674_1_gram40_run80 0 0 7 9 (-133334497181353) false = box5674_1_gram40_left := by decide +kernel

private def box5674_1_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_1_gram40_run80 0 0 7 9 (-133334497181353) true).map Grid.toRows)
private def box5674_1_gram40_right : Option (Grid 12) := box5674_1_gram40_rightRows.map Grid.ofRows
private theorem box5674_1_gram40_right_eq : splitChild? row5674Orientation.signs box5674_1_gram40_run80 0 0 7 9 (-133334497181353) true = box5674_1_gram40_right := by decide +kernel

private def box5674_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_left.bind (run row5674Orientation.signs 8 0xb194b162b261b941b231b1848192b162829198702130))).map Grid.toRows)
private def box5674_1_gram41_run0 : Option (Grid 12) := box5674_1_gram41_run0Rows.map Grid.ofRows
private theorem box5674_1_gram41_run0_eq : (box5674_1_gram40_left.bind (run row5674Orientation.signs 8 0xb194b162b261b941b231b1848192b162829198702130)) = box5674_1_gram41_run0 := by decide +kernel

private def box5674_1_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram41_run0.bind (run row5674Orientation.signs 3 0xb194b162b261))).map Grid.toRows)
private def box5674_1_gram41_run8 : Option (Grid 12) := box5674_1_gram41_run8Rows.map Grid.ofRows
private theorem box5674_1_gram41_run8_eq : (box5674_1_gram41_run0.bind (run row5674Orientation.signs 3 0xb194b162b261)) = box5674_1_gram41_run8 := by decide +kernel

private theorem box5674_1_gram41_run : box5674_1_gram40_left.bind (run row5674Orientation.signs 11 0xb194b162b261b941b231b1848192b162829198702130) = box5674_1_gram41_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb194b162b261b941b231b1848192b162829198702130 box5674_1_gram41_run0_eq (box5674_1_gram41_run8_eq)

def box5674_1_gram41 : Tree 12 := .close 11 0xb194b162b261b941b231b1848192b162829198702130
private theorem box5674_1_gram41_checked : box5674_1_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram40_left = true :=
  Tree.checkToFrom_close_eq box5674_1_gram41_run (by decide +kernel)

private def box5674_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram40_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194769395a2b9329132b291932121303210))).map Grid.toRows)
private def box5674_1_gram42_run0 : Option (Grid 12) := box5674_1_gram42_run0Rows.map Grid.ofRows
private theorem box5674_1_gram42_run0_eq : (box5674_1_gram40_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194769395a2b9329132b291932121303210)) = box5674_1_gram42_run0 := by decide +kernel

private def box5674_1_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram42_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194))).map Grid.toRows)
private def box5674_1_gram42_run8 : Option (Grid 12) := box5674_1_gram42_run8Rows.map Grid.ofRows
private theorem box5674_1_gram42_run8_eq : (box5674_1_gram42_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194)) = box5674_1_gram42_run8 := by decide +kernel

private def box5674_1_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram42_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291))).map Grid.toRows)
private def box5674_1_gram42_run16 : Option (Grid 12) := box5674_1_gram42_run16Rows.map Grid.ofRows
private theorem box5674_1_gram42_run16_eq : (box5674_1_gram42_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291)) = box5674_1_gram42_run16 := by decide +kernel

private def box5674_1_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram42_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194))).map Grid.toRows)
private def box5674_1_gram42_run24 : Option (Grid 12) := box5674_1_gram42_run24Rows.map Grid.ofRows
private theorem box5674_1_gram42_run24_eq : (box5674_1_gram42_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b921213032103296b194)) = box5674_1_gram42_run24 := by decide +kernel

private theorem box5674_1_gram42_run : box5674_1_gram40_right.bind (run row5674Orientation.signs 32 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194769395a2b9329132b291932121303210) = box5674_1_gram42_run24 :=
  run_from_eq row5674Orientation.signs 8 24 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194769395a2b9329132b291932121303210 box5674_1_gram42_run0_eq (run_from_eq row5674Orientation.signs 8 16 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194 box5674_1_gram42_run8_eq (run_from_eq row5674Orientation.signs 8 8 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291 box5674_1_gram42_run16_eq (box5674_1_gram42_run24_eq)))

def box5674_1_gram42 : Tree 12 := .close 32 0x21b6b194b941b921213032103296b194b2a3ba93a29391737163b162b932b291932121303210a397b3963296a295b194769395a2b9329132b291932121303210
private theorem box5674_1_gram42_checked : box5674_1_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram40_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram42_run (by decide +kernel)

def box5674_1_gram40 : Tree 12 := .split 86 0xb4963296a295b194a2b3ba939063804395a264928192b9329132b29142919321987021303210a397b3963296a295a2b39132b291932121303210a3973296b194ba9395a2b93291324391b291932121303210b3963296b93291329321213032103296913293212130321032969132932121303210a3973296a295b194b932913293212130321095b63296a2b3ba93a293b9329132b291932121303210a397b3963296b9329132932121303210 7 9 (-133334497181353) box5674_1_gram41 box5674_1_gram42
private theorem box5674_1_gram40_checked : box5674_1_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram38_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram40_run box5674_1_gram40_left_eq box5674_1_gram40_right_eq box5674_1_gram41_checked box5674_1_gram42_checked

def box5674_1_gram38 : Tree 12 := .split 65 0xb49632968294b194906380436492b162b9329132429180419321213032104290b430213032103296b2939063b06291326032439140919031932121303210b3963296b2939063b93291329321213032103296932121303210329693212130321032969132932121303210329693212130321032969132932121304210329693219132 7 9 (-157065249771695) box5674_1_gram39 box5674_1_gram40
private theorem box5674_1_gram38_checked : box5674_1_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box5674_1_gram38_run box5674_1_gram38_left_eq box5674_1_gram38_right_eq box5674_1_gram39_checked box5674_1_gram40_checked

private def box5674_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram37_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296))).map Grid.toRows)
private def box5674_1_gram43_run0 : Option (Grid 12) := box5674_1_gram43_run0Rows.map Grid.ofRows
private theorem box5674_1_gram43_run0_eq : (box5674_1_gram37_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296)) = box5674_1_gram43_run0 := by decide +kernel

private def box5674_1_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram43_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293))).map Grid.toRows)
private def box5674_1_gram43_run8 : Option (Grid 12) := box5674_1_gram43_run8Rows.map Grid.ofRows
private theorem box5674_1_gram43_run8_eq : (box5674_1_gram43_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293)) = box5674_1_gram43_run8 := by decide +kernel

private def box5674_1_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram43_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932))).map Grid.toRows)
private def box5674_1_gram43_run16 : Option (Grid 12) := box5674_1_gram43_run16Rows.map Grid.ofRows
private theorem box5674_1_gram43_run16_eq : (box5674_1_gram43_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932)) = box5674_1_gram43_run16 := by decide +kernel

private def box5674_1_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram43_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130))).map Grid.toRows)
private def box5674_1_gram43_run24 : Option (Grid 12) := box5674_1_gram43_run24Rows.map Grid.ofRows
private theorem box5674_1_gram43_run24_eq : (box5674_1_gram43_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130)) = box5674_1_gram43_run24 := by decide +kernel

private def box5674_1_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_1_gram43_run24.bind (run row5674Orientation.signs 2 0xb1848192))).map Grid.toRows)
private def box5674_1_gram43_run32 : Option (Grid 12) := box5674_1_gram43_run32Rows.map Grid.ofRows
private theorem box5674_1_gram43_run32_eq : (box5674_1_gram43_run24.bind (run row5674Orientation.signs 2 0xb1848192)) = box5674_1_gram43_run32 := by decide +kernel

private theorem box5674_1_gram43_run : box5674_1_gram37_right.bind (run row5674Orientation.signs 34 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296) = box5674_1_gram43_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296 box5674_1_gram43_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b293 box5674_1_gram43_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b932 box5674_1_gram43_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb1848192b16291626132829182414290b4702130 box5674_1_gram43_run24_eq (box5674_1_gram43_run32_eq))))

def box5674_1_gram43 : Tree 12 := .close 34 0xb1848192b16291626132829182414290b47021303210b793b29398739162b0629062b9326132903260324091926121303210b29390639362916290326032902121303296
private theorem box5674_1_gram43_checked : box5674_1_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box5674_1_gram43_run (by decide +kernel)

def box5674_1_gram37 : Tree 12 := .split 1 0x8194 3 9 (-100705256340304) box5674_1_gram38 box5674_1_gram43
theorem box5674_1_gram37_checked : box5674_1_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_1_gram37_run box5674_1_gram37_left_eq box5674_1_gram37_right_eq box5674_1_gram38_checked box5674_1_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
