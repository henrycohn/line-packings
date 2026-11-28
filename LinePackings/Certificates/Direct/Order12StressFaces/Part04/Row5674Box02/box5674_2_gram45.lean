module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box02.Bounds

/-! # Gram checks for row 5674 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram1_right.bind (run row5674Orientation.signs 1 0x8194))).map Grid.toRows)
private def box5674_2_gram45_run0 : Option (Grid 12) := box5674_2_gram45_run0Rows.map Grid.ofRows
private theorem box5674_2_gram45_run0_eq : (box5674_2_gram1_right.bind (run row5674Orientation.signs 1 0x8194)) = box5674_2_gram45_run0 := by decide +kernel

private theorem box5674_2_gram45_run : box5674_2_gram1_right.bind (run row5674Orientation.signs 1 0x8194) = box5674_2_gram45_run0 :=
  box5674_2_gram45_run0_eq

private def box5674_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram45_run0 0 0 3 9 (-100889467144074) false).map Grid.toRows)
private def box5674_2_gram45_left : Option (Grid 12) := box5674_2_gram45_leftRows.map Grid.ofRows
private theorem box5674_2_gram45_left_eq : splitChild? row5674Orientation.signs box5674_2_gram45_run0 0 0 3 9 (-100889467144074) false = box5674_2_gram45_left := by decide +kernel

private def box5674_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram45_run0 0 0 3 9 (-100889467144074) true).map Grid.toRows)
private def box5674_2_gram45_right : Option (Grid 12) := box5674_2_gram45_rightRows.map Grid.ofRows
private theorem box5674_2_gram45_right_eq : splitChild? row5674Orientation.signs box5674_2_gram45_run0 0 0 3 9 (-100889467144074) true = box5674_2_gram45_right := by decide +kernel

private def box5674_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram45_left.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130321032969063913293212130321032969132932121303210329693212130321032969132932121304210329693219132))).map Grid.toRows)
private def box5674_2_gram46_run0 : Option (Grid 12) := box5674_2_gram46_run0Rows.map Grid.ofRows
private theorem box5674_2_gram46_run0_eq : (box5674_2_gram45_left.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130321032969063913293212130321032969132932121303210329693212130321032969132932121304210329693219132)) = box5674_2_gram46_run0 := by decide +kernel

private def box5674_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run0.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b2939063913240919031932121303210329690639132932121303210329691329321213032103296932121303210))).map Grid.toRows)
private def box5674_2_gram46_run8 : Option (Grid 12) := box5674_2_gram46_run8Rows.map Grid.ofRows
private theorem box5674_2_gram46_run8_eq : (box5674_2_gram46_run0.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b2939063913240919031932121303210329690639132932121303210329691329321213032103296932121303210)) = box5674_2_gram46_run8 := by decide +kernel

private def box5674_2_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run8.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b29390639132409190319321213032103296906391329321213032103296))).map Grid.toRows)
private def box5674_2_gram46_run16 : Option (Grid 12) := box5674_2_gram46_run16Rows.map Grid.ofRows
private theorem box5674_2_gram46_run16_eq : (box5674_2_gram46_run8.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b29390639132409190319321213032103296906391329321213032103296)) = box5674_2_gram46_run16 := by decide +kernel

private def box5674_2_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run16.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130))).map Grid.toRows)
private def box5674_2_gram46_run24 : Option (Grid 12) := box5674_2_gram46_run24Rows.map Grid.ofRows
private theorem box5674_2_gram46_run24_eq : (box5674_2_gram46_run16.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130)) = box5674_2_gram46_run24 := by decide +kernel

private def box5674_2_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run24.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b9329132932121303210329693212130321032966492913242918041932121303210329691329321429021303210))).map Grid.toRows)
private def box5674_2_gram46_run32 : Option (Grid 12) := box5674_2_gram46_run32Rows.map Grid.ofRows
private theorem box5674_2_gram46_run32_eq : (box5674_2_gram46_run24.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b9329132932121303210329693212130321032966492913242918041932121303210329691329321429021303210)) = box5674_2_gram46_run32 := by decide +kernel

private def box5674_2_gram46_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run32.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321))).map Grid.toRows)
private def box5674_2_gram46_run40 : Option (Grid 12) := box5674_2_gram46_run40Rows.map Grid.ofRows
private theorem box5674_2_gram46_run40_eq : (box5674_2_gram46_run32.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321)) = box5674_2_gram46_run40 := by decide +kernel

private def box5674_2_gram46_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run40.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b932913293212130321032969321))).map Grid.toRows)
private def box5674_2_gram46_run48 : Option (Grid 12) := box5674_2_gram46_run48Rows.map Grid.ofRows
private theorem box5674_2_gram46_run48_eq : (box5674_2_gram46_run40.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b4963296b932913293212130321032969321)) = box5674_2_gram46_run48 := by decide +kernel

private def box5674_2_gram46_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run48.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b496))).map Grid.toRows)
private def box5674_2_gram46_run56 : Option (Grid 12) := box5674_2_gram46_run56Rows.map Grid.ofRows
private theorem box5674_2_gram46_run56_eq : (box5674_2_gram46_run48.bind (run row5674Orientation.signs 8 0x32968294b1949063b1629132932121303210b496)) = box5674_2_gram46_run56 := by decide +kernel

private def box5674_2_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_run56.bind (run row5674Orientation.signs 2 0x32968294))).map Grid.toRows)
private def box5674_2_gram46_run64 : Option (Grid 12) := box5674_2_gram46_run64Rows.map Grid.ofRows
private theorem box5674_2_gram46_run64_eq : (box5674_2_gram46_run56.bind (run row5674Orientation.signs 2 0x32968294)) = box5674_2_gram46_run64 := by decide +kernel

private theorem box5674_2_gram46_run : box5674_2_gram45_left.bind (run row5674Orientation.signs 66 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130321032969063913293212130321032969132932121303210329693212130321032969132932121304210329693219132) = box5674_2_gram46_run64 :=
  run_from_eq row5674Orientation.signs 8 58 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130321032969063913293212130321032969132932121303210329693212130321032969132932121304210329693219132 box5674_2_gram46_run0_eq (run_from_eq row5674Orientation.signs 8 50 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b2939063913240919031932121303210329690639132932121303210329691329321213032103296932121303210 box5674_2_gram46_run8_eq (run_from_eq row5674Orientation.signs 8 42 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b29390639132409190319321213032103296906391329321213032103296 box5674_2_gram46_run16_eq (run_from_eq row5674Orientation.signs 8 34 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130 box5674_2_gram46_run24_eq (run_from_eq row5674Orientation.signs 8 26 0x32968294b1949063b1629132932121303210b4963296b9329132932121303210329693212130321032966492913242918041932121303210329691329321429021303210 box5674_2_gram46_run32_eq (run_from_eq row5674Orientation.signs 8 18 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321 box5674_2_gram46_run40_eq (run_from_eq row5674Orientation.signs 8 10 0x32968294b1949063b1629132932121303210b4963296b932913293212130321032969321 box5674_2_gram46_run48_eq (run_from_eq row5674Orientation.signs 8 2 0x32968294b1949063b1629132932121303210b496 box5674_2_gram46_run56_eq (box5674_2_gram46_run64_eq))))))))

private def box5674_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram46_run64 0 0 7 9 (-157610525625456) false).map Grid.toRows)
private def box5674_2_gram46_left : Option (Grid 12) := box5674_2_gram46_leftRows.map Grid.ofRows
private theorem box5674_2_gram46_left_eq : splitChild? row5674Orientation.signs box5674_2_gram46_run64 0 0 7 9 (-157610525625456) false = box5674_2_gram46_left := by decide +kernel

private def box5674_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_2_gram46_run64 0 0 7 9 (-157610525625456) true).map Grid.toRows)
private def box5674_2_gram46_right : Option (Grid 12) := box5674_2_gram46_rightRows.map Grid.ofRows
private theorem box5674_2_gram46_right_eq : splitChild? row5674Orientation.signs box5674_2_gram46_run64 0 0 7 9 (-157610525625456) true = box5674_2_gram46_right := by decide +kernel

private def box5674_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_left.bind (run row5674Orientation.signs 8 0x321021b6b18481929132b291829198702130))).map Grid.toRows)
private def box5674_2_gram47_run0 : Option (Grid 12) := box5674_2_gram47_run0Rows.map Grid.ofRows
private theorem box5674_2_gram47_run0_eq : (box5674_2_gram46_left.bind (run row5674Orientation.signs 8 0x321021b6b18481929132b291829198702130)) = box5674_2_gram47_run0 := by decide +kernel

private def box5674_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram47_run0.bind (run row5674Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5674_2_gram47_run8 : Option (Grid 12) := box5674_2_gram47_run8Rows.map Grid.ofRows
private theorem box5674_2_gram47_run8_eq : (box5674_2_gram47_run0.bind (run row5674Orientation.signs 1 0x3210)) = box5674_2_gram47_run8 := by decide +kernel

private theorem box5674_2_gram47_run : box5674_2_gram46_left.bind (run row5674Orientation.signs 9 0x321021b6b18481929132b291829198702130) = box5674_2_gram47_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x321021b6b18481929132b291829198702130 box5674_2_gram47_run0_eq (box5674_2_gram47_run8_eq)

def box5674_2_gram47 : Tree 12 := .close 9 0x321021b6b18481929132b291829198702130
private theorem box5674_2_gram47_checked : box5674_2_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box5674_2_gram47_run (by decide +kernel)

private def box5674_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram46_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296b194b9329132b291932121303210))).map Grid.toRows)
private def box5674_2_gram48_run0 : Option (Grid 12) := box5674_2_gram48_run0Rows.map Grid.ofRows
private theorem box5674_2_gram48_run0_eq : (box5674_2_gram46_right.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296b194b9329132b291932121303210)) = box5674_2_gram48_run0 := by decide +kernel

private def box5674_2_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram48_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b291932121303210))).map Grid.toRows)
private def box5674_2_gram48_run8 : Option (Grid 12) := box5674_2_gram48_run8Rows.map Grid.ofRows
private theorem box5674_2_gram48_run8_eq : (box5674_2_gram48_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b291932121303210)) = box5674_2_gram48_run8 := by decide +kernel

private def box5674_2_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram48_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b2914291932121303210))).map Grid.toRows)
private def box5674_2_gram48_run16 : Option (Grid 12) := box5674_2_gram48_run16Rows.map Grid.ofRows
private theorem box5674_2_gram48_run16_eq : (box5674_2_gram48_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492b162b9329132b2914291932121303210)) = box5674_2_gram48_run16 := by decide +kernel

private def box5674_2_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram48_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492))).map Grid.toRows)
private def box5674_2_gram48_run24 : Option (Grid 12) := box5674_2_gram48_run24Rows.map Grid.ofRows
private theorem box5674_2_gram48_run24_eq : (box5674_2_gram48_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b9212130b4963296b1946492)) = box5674_2_gram48_run24 := by decide +kernel

private def box5674_2_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram48_run24.bind (run row5674Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box5674_2_gram48_run32 : Option (Grid 12) := box5674_2_gram48_run32Rows.map Grid.ofRows
private theorem box5674_2_gram48_run32_eq : (box5674_2_gram48_run24.bind (run row5674Orientation.signs 1 0x21b6)) = box5674_2_gram48_run32 := by decide +kernel

private theorem box5674_2_gram48_run : box5674_2_gram46_right.bind (run row5674Orientation.signs 33 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296b194b9329132b291932121303210) = box5674_2_gram48_run32 :=
  run_from_eq row5674Orientation.signs 8 25 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296b194b9329132b291932121303210 box5674_2_gram48_run0_eq (run_from_eq row5674Orientation.signs 8 17 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b291932121303210 box5674_2_gram48_run8_eq (run_from_eq row5674Orientation.signs 8 9 0x21b6b194b941b9212130b4963296b1946492b162b9329132b2914291932121303210 box5674_2_gram48_run16_eq (run_from_eq row5674Orientation.signs 8 1 0x21b6b194b941b9212130b4963296b1946492 box5674_2_gram48_run24_eq (box5674_2_gram48_run32_eq))))

def box5674_2_gram48 : Tree 12 := .close 33 0x21b6b194b941b9212130b4963296b1946492b162b9329132b29142919321213032103296b194b9329132b2919321213032103296b194b9329132b291932121303210
private theorem box5674_2_gram48_checked : box5674_2_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram48_run (by decide +kernel)

def box5674_2_gram46 : Tree 12 := .split 66 0x32968294b1949063b1629132932121303210b4963296b93291329321213032103296932121303210329664929132429180419321213032103296913293214290213032103296b293906391324091903193212130321032969063913293212130321032969132932121303210329693212130321032969132932121304210329693219132 7 9 (-157610525625456) box5674_2_gram47 box5674_2_gram48
private theorem box5674_2_gram46_checked : box5674_2_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_2_gram46_run box5674_2_gram46_left_eq box5674_2_gram46_right_eq box5674_2_gram47_checked box5674_2_gram48_checked

private def box5674_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram45_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362916290326032902121303296b293))).map Grid.toRows)
private def box5674_2_gram49_run0 : Option (Grid 12) := box5674_2_gram49_run0Rows.map Grid.ofRows
private theorem box5674_2_gram49_run0_eq : (box5674_2_gram45_right.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362916290326032902121303296b293)) = box5674_2_gram49_run0 := by decide +kernel

private def box5674_2_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram49_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b93261326032409192612130321098739063))).map Grid.toRows)
private def box5674_2_gram49_run8 : Option (Grid 12) := box5674_2_gram49_run8Rows.map Grid.ofRows
private theorem box5674_2_gram49_run8_eq : (box5674_2_gram49_run0.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b93261326032409192612130321098739063)) = box5674_2_gram49_run8 := by decide +kernel

private def box5674_2_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram49_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932))).map Grid.toRows)
private def box5674_2_gram49_run16 : Option (Grid 12) := box5674_2_gram49_run16Rows.map Grid.ofRows
private theorem box5674_2_gram49_run16_eq : (box5674_2_gram49_run8.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932)) = box5674_2_gram49_run16 := by decide +kernel

private def box5674_2_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram49_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130))).map Grid.toRows)
private def box5674_2_gram49_run24 : Option (Grid 12) := box5674_2_gram49_run24Rows.map Grid.ofRows
private theorem box5674_2_gram49_run24_eq : (box5674_2_gram49_run16.bind (run row5674Orientation.signs 8 0xb1848192b16291626132829182414290b4702130)) = box5674_2_gram49_run24 := by decide +kernel

private def box5674_2_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_2_gram49_run24.bind (run row5674Orientation.signs 2 0xb1848192))).map Grid.toRows)
private def box5674_2_gram49_run32 : Option (Grid 12) := box5674_2_gram49_run32Rows.map Grid.ofRows
private theorem box5674_2_gram49_run32_eq : (box5674_2_gram49_run24.bind (run row5674Orientation.signs 2 0xb1848192)) = box5674_2_gram49_run32 := by decide +kernel

private theorem box5674_2_gram49_run : box5674_2_gram45_right.bind (run row5674Orientation.signs 34 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362916290326032902121303296b293) = box5674_2_gram49_run32 :=
  run_from_eq row5674Orientation.signs 8 26 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362916290326032902121303296b293 box5674_2_gram49_run0_eq (run_from_eq row5674Orientation.signs 8 18 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b93261326032409192612130321098739063 box5674_2_gram49_run8_eq (run_from_eq row5674Orientation.signs 8 10 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932 box5674_2_gram49_run16_eq (run_from_eq row5674Orientation.signs 8 2 0xb1848192b16291626132829182414290b4702130 box5674_2_gram49_run24_eq (box5674_2_gram49_run32_eq))))

def box5674_2_gram49 : Tree 12 := .close 34 0xb1848192b16291626132829182414290b47021303210b793b29393629162b0629062b932613260324091926121303210987390639362916290326032902121303296b293
private theorem box5674_2_gram49_checked : box5674_2_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_2_gram49_run (by decide +kernel)

def box5674_2_gram45 : Tree 12 := .split 1 0x8194 3 9 (-100889467144074) box5674_2_gram46 box5674_2_gram49
theorem box5674_2_gram45_checked : box5674_2_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box5674_2_gram45_run box5674_2_gram45_left_eq box5674_2_gram45_right_eq box5674_2_gram46_checked box5674_2_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
