module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2387_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram2417_run0 : Option (Grid 11) := box17503_14_gram2417_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2417_run0_eq : (box17503_14_gram2387_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram2417_run0 := by decide +kernel

private theorem box17503_14_gram2417_run : box17503_14_gram2387_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_14_gram2417_run0 :=
  box17503_14_gram2417_run0_eq

private def box17503_14_gram2417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2417_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram2417_left : Option (Grid 11) := box17503_14_gram2417_leftRows.map Grid.ofRows
private theorem box17503_14_gram2417_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2417_run0 0 0 1 8 (128795131357800) false = box17503_14_gram2417_left := by decide +kernel

private def box17503_14_gram2417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2417_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram2417_right : Option (Grid 11) := box17503_14_gram2417_rightRows.map Grid.ofRows
private theorem box17503_14_gram2417_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2417_run0 0 0 1 8 (128795131357800) true = box17503_14_gram2417_right := by decide +kernel

private def box17503_14_gram2418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2417_left.bind (run row17503Orientation.signs 8 0x9381918443814081904184a040a1a0818031))).map Grid.toRows)
private def box17503_14_gram2418_run0 : Option (Grid 11) := box17503_14_gram2418_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2418_run0_eq : (box17503_14_gram2417_left.bind (run row17503Orientation.signs 8 0x9381918443814081904184a040a1a0818031)) = box17503_14_gram2418_run0 := by decide +kernel

private def box17503_14_gram2418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2418_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_14_gram2418_run8 : Option (Grid 11) := box17503_14_gram2418_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2418_run8_eq : (box17503_14_gram2418_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_14_gram2418_run8 := by decide +kernel

private theorem box17503_14_gram2418_run : box17503_14_gram2417_left.bind (run row17503Orientation.signs 9 0x9381918443814081904184a040a1a0818031) = box17503_14_gram2418_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9381918443814081904184a040a1a0818031 box17503_14_gram2418_run0_eq (box17503_14_gram2418_run8_eq)

private def box17503_14_gram2418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2418_run8 0 0 1 10 (188337404563329) false).map Grid.toRows)
private def box17503_14_gram2418_left : Option (Grid 11) := box17503_14_gram2418_leftRows.map Grid.ofRows
private theorem box17503_14_gram2418_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2418_run8 0 0 1 10 (188337404563329) false = box17503_14_gram2418_left := by decide +kernel

private def box17503_14_gram2418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2418_run8 0 0 1 10 (188337404563329) true).map Grid.toRows)
private def box17503_14_gram2418_right : Option (Grid 11) := box17503_14_gram2418_rightRows.map Grid.ofRows
private theorem box17503_14_gram2418_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2418_run8 0 0 1 10 (188337404563329) true = box17503_14_gram2418_right := by decide +kernel

private def box17503_14_gram2419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2418_left.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104031431040314310a94140319184438184a0a310431050a840a1a081))).map Grid.toRows)
private def box17503_14_gram2419_run0 : Option (Grid 11) := box17503_14_gram2419_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2419_run0_eq : (box17503_14_gram2418_left.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104031431040314310a94140319184438184a0a310431050a840a1a081)) = box17503_14_gram2419_run0 := by decide +kernel

private def box17503_14_gram2419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2419_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104031431040314310a9414031))).map Grid.toRows)
private def box17503_14_gram2419_run8 : Option (Grid 11) := box17503_14_gram2419_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2419_run8_eq : (box17503_14_gram2419_run0.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310403143104031431040314310a9414031)) = box17503_14_gram2419_run8 := by decide +kernel

private def box17503_14_gram2419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2419_run8.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310))).map Grid.toRows)
private def box17503_14_gram2419_run16 : Option (Grid 11) := box17503_14_gram2419_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2419_run16_eq : (box17503_14_gram2419_run8.bind (run row17503Orientation.signs 8 0x40314310403143104031431040314310)) = box17503_14_gram2419_run16 := by decide +kernel

private theorem box17503_14_gram2419_run : box17503_14_gram2418_left.bind (run row17503Orientation.signs 24 0x40314310403143104031431040314310403143104031431040314310a94140319184438184a0a310431050a840a1a081) = box17503_14_gram2419_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x40314310403143104031431040314310403143104031431040314310a94140319184438184a0a310431050a840a1a081 box17503_14_gram2419_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x40314310403143104031431040314310403143104031431040314310a9414031 box17503_14_gram2419_run8_eq (box17503_14_gram2419_run16_eq))

private def box17503_14_gram2419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2419_run16 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2419_left : Option (Grid 11) := box17503_14_gram2419_leftRows.map Grid.ofRows
private theorem box17503_14_gram2419_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2419_run16 0 0 8 10 (-15741129565987) false = box17503_14_gram2419_left := by decide +kernel

private def box17503_14_gram2419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2419_run16 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2419_right : Option (Grid 11) := box17503_14_gram2419_rightRows.map Grid.ofRows
private theorem box17503_14_gram2419_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2419_run16 0 0 8 10 (-15741129565987) true = box17503_14_gram2419_right := by decide +kernel

private def box17503_14_gram2420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2419_left.bind (run row17503Orientation.signs 8 0x8041403184a08490431040989052923132a021a09580a25095a893a890a850a850a49184a94384314310))).map Grid.toRows)
private def box17503_14_gram2420_run0 : Option (Grid 11) := box17503_14_gram2420_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2420_run0_eq : (box17503_14_gram2419_left.bind (run row17503Orientation.signs 8 0x8041403184a08490431040989052923132a021a09580a25095a893a890a850a850a49184a94384314310)) = box17503_14_gram2420_run0 := by decide +kernel

private def box17503_14_gram2420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2420_run0.bind (run row17503Orientation.signs 8 0x8041403184a08490431040989052923132a021a09580a25095a8))).map Grid.toRows)
private def box17503_14_gram2420_run8 : Option (Grid 11) := box17503_14_gram2420_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2420_run8_eq : (box17503_14_gram2420_run0.bind (run row17503Orientation.signs 8 0x8041403184a08490431040989052923132a021a09580a25095a8)) = box17503_14_gram2420_run8 := by decide +kernel

private def box17503_14_gram2420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2420_run8.bind (run row17503Orientation.signs 5 0x8041403184a084904310))).map Grid.toRows)
private def box17503_14_gram2420_run16 : Option (Grid 11) := box17503_14_gram2420_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2420_run16_eq : (box17503_14_gram2420_run8.bind (run row17503Orientation.signs 5 0x8041403184a084904310)) = box17503_14_gram2420_run16 := by decide +kernel

private theorem box17503_14_gram2420_run : box17503_14_gram2419_left.bind (run row17503Orientation.signs 21 0x8041403184a08490431040989052923132a021a09580a25095a893a890a850a850a49184a94384314310) = box17503_14_gram2420_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8041403184a08490431040989052923132a021a09580a25095a893a890a850a850a49184a94384314310 box17503_14_gram2420_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8041403184a08490431040989052923132a021a09580a25095a8 box17503_14_gram2420_run8_eq (box17503_14_gram2420_run16_eq))

def box17503_14_gram2420 : Tree 11 := .close 21 0x8041403184a08490431040989052923132a021a09580a25095a893a890a850a850a49184a94384314310
private theorem box17503_14_gram2420_checked : box17503_14_gram2420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2419_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2420_run (by decide +kernel)

private def box17503_14_gram2421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2419_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0a25093a850a8a28550a4a943a08154a0))).map Grid.toRows)
private def box17503_14_gram2421_run0 : Option (Grid 11) := box17503_14_gram2421_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2421_run0_eq : (box17503_14_gram2419_right.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0a25093a850a8a28550a4a943a08154a0)) = box17503_14_gram2421_run0 := by decide +kernel

private def box17503_14_gram2421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2421_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0))).map Grid.toRows)
private def box17503_14_gram2421_run8 : Option (Grid 11) := box17503_14_gram2421_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2421_run8_eq : (box17503_14_gram2421_run0.bind (run row17503Orientation.signs 8 0x9062603292312130321090a8219332a0)) = box17503_14_gram2421_run8 := by decide +kernel

private theorem box17503_14_gram2421_run : box17503_14_gram2419_right.bind (run row17503Orientation.signs 16 0x9062603292312130321090a8219332a0a25093a850a8a28550a4a943a08154a0) = box17503_14_gram2421_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x9062603292312130321090a8219332a0a25093a850a8a28550a4a943a08154a0 box17503_14_gram2421_run0_eq (box17503_14_gram2421_run8_eq)

def box17503_14_gram2421 : Tree 11 := .close 16 0x9062603292312130321090a8219332a0a25093a850a8a28550a4a943a08154a0
private theorem box17503_14_gram2421_checked : box17503_14_gram2421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2419_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2421_run (by decide +kernel)

def box17503_14_gram2419 : Tree 11 := .split 24 0x40314310403143104031431040314310403143104031431040314310a94140319184438184a0a310431050a840a1a081 8 10 (-15741129565987) box17503_14_gram2420 box17503_14_gram2421
private theorem box17503_14_gram2419_checked : box17503_14_gram2419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2418_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2419_run box17503_14_gram2419_left_eq box17503_14_gram2419_right_eq box17503_14_gram2420_checked box17503_14_gram2421_checked

private def box17503_14_gram2422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2418_right.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a850a471a340a1a271a941a341a0414310))).map Grid.toRows)
private def box17503_14_gram2422_run0 : Option (Grid 11) := box17503_14_gram2422_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run0_eq : (box17503_14_gram2418_right.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a850a471a340a1a271a941a341a0414310)) = box17503_14_gram2422_run0 := by decide +kernel

private def box17503_14_gram2422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2422_run0.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a8))).map Grid.toRows)
private def box17503_14_gram2422_run8 : Option (Grid 11) := box17503_14_gram2422_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run8_eq : (box17503_14_gram2422_run0.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a8)) = box17503_14_gram2422_run8 := by decide +kernel

private def box17503_14_gram2422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2422_run8.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3))).map Grid.toRows)
private def box17503_14_gram2422_run16 : Option (Grid 11) := box17503_14_gram2422_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run16_eq : (box17503_14_gram2422_run8.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3)) = box17503_14_gram2422_run16 := by decide +kernel

private def box17503_14_gram2422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2422_run16.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4))).map Grid.toRows)
private def box17503_14_gram2422_run24 : Option (Grid 11) := box17503_14_gram2422_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run24_eq : (box17503_14_gram2422_run16.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4)) = box17503_14_gram2422_run24 := by decide +kernel

private def box17503_14_gram2422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2422_run24.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130))).map Grid.toRows)
private def box17503_14_gram2422_run32 : Option (Grid 11) := box17503_14_gram2422_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run32_eq : (box17503_14_gram2422_run24.bind (run row17503Orientation.signs 8 0x814084308410431040989062603292312130)) = box17503_14_gram2422_run32 := by decide +kernel

private def box17503_14_gram2422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2422_run32.bind (run row17503Orientation.signs 1 0x8140))).map Grid.toRows)
private def box17503_14_gram2422_run40 : Option (Grid 11) := box17503_14_gram2422_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2422_run40_eq : (box17503_14_gram2422_run32.bind (run row17503Orientation.signs 1 0x8140)) = box17503_14_gram2422_run40 := by decide +kernel

private theorem box17503_14_gram2422_run : box17503_14_gram2418_right.bind (run row17503Orientation.signs 41 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a850a471a340a1a271a941a341a0414310) = box17503_14_gram2422_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a850a471a340a1a271a941a341a0414310 box17503_14_gram2422_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a8 box17503_14_gram2422_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3 box17503_14_gram2422_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4 box17503_14_gram2422_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x814084308410431040989062603292312130 box17503_14_gram2422_run32_eq (box17503_14_gram2422_run40_eq)))))

def box17503_14_gram2422 : Tree 11 := .close 41 0x814084308410431040989062603292312130321021a551a4a29354a032a0213050a4a293a27154a032a0213093a891a871a3a9434381a27184a032a0a310431050a850a471a340a1a271a941a341a0414310
private theorem box17503_14_gram2422_checked : box17503_14_gram2422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2418_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2422_run (by decide +kernel)

def box17503_14_gram2418 : Tree 11 := .split 9 0x9381918443814081904184a040a1a0818031 1 10 (188337404563329) box17503_14_gram2419 box17503_14_gram2422
private theorem box17503_14_gram2418_checked : box17503_14_gram2418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2417_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2418_run box17503_14_gram2418_left_eq box17503_14_gram2418_right_eq box17503_14_gram2419_checked box17503_14_gram2422_checked

private def box17503_14_gram2423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2417_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram2423_run0 : Option (Grid 11) := box17503_14_gram2423_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2423_run0_eq : (box17503_14_gram2417_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram2423_run0 := by decide +kernel

private theorem box17503_14_gram2423_run : box17503_14_gram2417_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram2423_run0 :=
  box17503_14_gram2423_run0_eq

private def box17503_14_gram2423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2423_run0 0 0 8 10 (-15741129565987) false).map Grid.toRows)
private def box17503_14_gram2423_left : Option (Grid 11) := box17503_14_gram2423_leftRows.map Grid.ofRows
private theorem box17503_14_gram2423_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2423_run0 0 0 8 10 (-15741129565987) false = box17503_14_gram2423_left := by decide +kernel

private def box17503_14_gram2423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2423_run0 0 0 8 10 (-15741129565987) true).map Grid.toRows)
private def box17503_14_gram2423_right : Option (Grid 11) := box17503_14_gram2423_rightRows.map Grid.ofRows
private theorem box17503_14_gram2423_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2423_run0 0 0 8 10 (-15741129565987) true = box17503_14_gram2423_right := by decide +kernel

private def box17503_14_gram2424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2423_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a495a851a8a285))).map Grid.toRows)
private def box17503_14_gram2424_run0 : Option (Grid 11) := box17503_14_gram2424_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2424_run0_eq : (box17503_14_gram2423_left.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a151a495a851a8a285)) = box17503_14_gram2424_run0 := by decide +kernel

private def box17503_14_gram2424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2424_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_14_gram2424_run8 : Option (Grid 11) := box17503_14_gram2424_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2424_run8_eq : (box17503_14_gram2424_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_14_gram2424_run8 := by decide +kernel

private theorem box17503_14_gram2424_run : box17503_14_gram2423_left.bind (run row17503Orientation.signs 10 0x51a454a151a454a151a454a151a495a851a8a285) = box17503_14_gram2424_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a151a454a151a495a851a8a285 box17503_14_gram2424_run0_eq (box17503_14_gram2424_run8_eq)

private def box17503_14_gram2424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2424_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2424_left : Option (Grid 11) := box17503_14_gram2424_leftRows.map Grid.ofRows
private theorem box17503_14_gram2424_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2424_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2424_left := by decide +kernel

private def box17503_14_gram2424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2424_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2424_right : Option (Grid 11) := box17503_14_gram2424_rightRows.map Grid.ofRows
private theorem box17503_14_gram2424_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2424_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2424_right := by decide +kernel

private def box17503_14_gram2425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2424_left.bind (run row17503Orientation.signs 8 0x51a89184a183a083908384a193818031))).map Grid.toRows)
private def box17503_14_gram2425_run0 : Option (Grid 11) := box17503_14_gram2425_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2425_run0_eq : (box17503_14_gram2424_left.bind (run row17503Orientation.signs 8 0x51a89184a183a083908384a193818031)) = box17503_14_gram2425_run0 := by decide +kernel

private theorem box17503_14_gram2425_run : box17503_14_gram2424_left.bind (run row17503Orientation.signs 8 0x51a89184a183a083908384a193818031) = box17503_14_gram2425_run0 :=
  box17503_14_gram2425_run0_eq

private def box17503_14_gram2425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2425_run0 0 0 1 10 (187297695898677) false).map Grid.toRows)
private def box17503_14_gram2425_left : Option (Grid 11) := box17503_14_gram2425_leftRows.map Grid.ofRows
private theorem box17503_14_gram2425_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2425_run0 0 0 1 10 (187297695898677) false = box17503_14_gram2425_left := by decide +kernel

private def box17503_14_gram2425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2425_run0 0 0 1 10 (187297695898677) true).map Grid.toRows)
private def box17503_14_gram2425_right : Option (Grid 11) := box17503_14_gram2425_rightRows.map Grid.ofRows
private theorem box17503_14_gram2425_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2425_run0 0 0 1 10 (187297695898677) true = box17503_14_gram2425_right := by decide +kernel

private def box17503_14_gram2426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2425_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a250431050a850a4918484a154a140a1a381a081))).map Grid.toRows)
private def box17503_14_gram2426_run0 : Option (Grid 11) := box17503_14_gram2426_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2426_run0_eq : (box17503_14_gram2425_left.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a250431050a850a4918484a154a140a1a381a081)) = box17503_14_gram2426_run0 := by decide +kernel

private def box17503_14_gram2426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2426_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a2504310))).map Grid.toRows)
private def box17503_14_gram2426_run8 : Option (Grid 11) := box17503_14_gram2426_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2426_run8_eq : (box17503_14_gram2426_run0.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a2504310)) = box17503_14_gram2426_run8 := by decide +kernel

private def box17503_14_gram2426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2426_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8))).map Grid.toRows)
private def box17503_14_gram2426_run16 : Option (Grid 11) := box17503_14_gram2426_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2426_run16_eq : (box17503_14_gram2426_run8.bind (run row17503Orientation.signs 8 0x43104098905292a8a28592a382a032a0958090a8)) = box17503_14_gram2426_run16 := by decide +kernel

private def box17503_14_gram2426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2426_run16.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_14_gram2426_run24 : Option (Grid 11) := box17503_14_gram2426_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2426_run24_eq : (box17503_14_gram2426_run16.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_14_gram2426_run24 := by decide +kernel

private theorem box17503_14_gram2426_run : box17503_14_gram2425_left.bind (run row17503Orientation.signs 26 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a250431050a850a4918484a154a140a1a381a081) = box17503_14_gram2426_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a250431050a850a4918484a154a140a1a381a081 box17503_14_gram2426_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a2504310 box17503_14_gram2426_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x43104098905292a8a28592a382a032a0958090a8 box17503_14_gram2426_run16_eq (box17503_14_gram2426_run24_eq)))

def box17503_14_gram2426 : Tree 11 := .close 26 0x43104098905292a8a28592a382a032a0958090a8a285a943a9819381438182a0a250431050a850a4918484a154a140a1a381a081
private theorem box17503_14_gram2426_checked : box17503_14_gram2426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2425_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2426_run (by decide +kernel)

private def box17503_14_gram2427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2425_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a850a850a484a154a140a1a981a381a041))).map Grid.toRows)
private def box17503_14_gram2427_run0 : Option (Grid 11) := box17503_14_gram2427_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2427_run0_eq : (box17503_14_gram2425_right.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a850a850a484a154a140a1a981a381a041)) = box17503_14_gram2427_run0 := by decide +kernel

private def box17503_14_gram2427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2427_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a8))).map Grid.toRows)
private def box17503_14_gram2427_run8 : Option (Grid 11) := box17503_14_gram2427_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2427_run8_eq : (box17503_14_gram2427_run0.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a8)) = box17503_14_gram2427_run8 := by decide +kernel

private def box17503_14_gram2427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2427_run8.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8))).map Grid.toRows)
private def box17503_14_gram2427_run16 : Option (Grid 11) := box17503_14_gram2427_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2427_run16_eq : (box17503_14_gram2427_run8.bind (run row17503Orientation.signs 8 0x40988094905292a8a285928595a382a093a8)) = box17503_14_gram2427_run16 := by decide +kernel

private def box17503_14_gram2427_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2427_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_14_gram2427_run24 : Option (Grid 11) := box17503_14_gram2427_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2427_run24_eq : (box17503_14_gram2427_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_14_gram2427_run24 := by decide +kernel

private theorem box17503_14_gram2427_run : box17503_14_gram2425_right.bind (run row17503Orientation.signs 25 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a850a850a484a154a140a1a981a381a041) = box17503_14_gram2427_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a850a850a484a154a140a1a981a381a041 box17503_14_gram2427_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a8 box17503_14_gram2427_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094905292a8a285928595a382a093a8 box17503_14_gram2427_run16_eq (box17503_14_gram2427_run24_eq)))

def box17503_14_gram2427 : Tree 11 := .close 25 0x40988094905292a8a285928595a382a093a8a285a943438182a0a250431093a853a850a850a484a154a140a1a981a381a041
private theorem box17503_14_gram2427_checked : box17503_14_gram2427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2425_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2427_run (by decide +kernel)

def box17503_14_gram2425 : Tree 11 := .split 8 0x51a89184a183a083908384a193818031 1 10 (187297695898677) box17503_14_gram2426 box17503_14_gram2427
private theorem box17503_14_gram2425_checked : box17503_14_gram2425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2424_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2425_run box17503_14_gram2425_left_eq box17503_14_gram2425_right_eq box17503_14_gram2426_checked box17503_14_gram2427_checked

private def box17503_14_gram2428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2424_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1a1835183904153a8a083a38140818031))).map Grid.toRows)
private def box17503_14_gram2428_run0 : Option (Grid 11) := box17503_14_gram2428_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2428_run0_eq : (box17503_14_gram2424_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a151a454a1a1835183904153a8a083a38140818031)) = box17503_14_gram2428_run0 := by decide +kernel

private def box17503_14_gram2428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2428_run0.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a454a1))).map Grid.toRows)
private def box17503_14_gram2428_run8 : Option (Grid 11) := box17503_14_gram2428_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2428_run8_eq : (box17503_14_gram2428_run0.bind (run row17503Orientation.signs 6 0x51a454a151a454a151a454a1)) = box17503_14_gram2428_run8 := by decide +kernel

private theorem box17503_14_gram2428_run : box17503_14_gram2424_right.bind (run row17503Orientation.signs 14 0x51a454a151a454a151a454a1a1835183904153a8a083a38140818031) = box17503_14_gram2428_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x51a454a151a454a151a454a1a1835183904153a8a083a38140818031 box17503_14_gram2428_run0_eq (box17503_14_gram2428_run8_eq)

private def box17503_14_gram2428_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2428_run8 0 0 1 10 (186983128640920) false).map Grid.toRows)
private def box17503_14_gram2428_left : Option (Grid 11) := box17503_14_gram2428_leftRows.map Grid.ofRows
private theorem box17503_14_gram2428_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2428_run8 0 0 1 10 (186983128640920) false = box17503_14_gram2428_left := by decide +kernel

private def box17503_14_gram2428_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2428_run8 0 0 1 10 (186983128640920) true).map Grid.toRows)
private def box17503_14_gram2428_right : Option (Grid 11) := box17503_14_gram2428_rightRows.map Grid.ofRows
private theorem box17503_14_gram2428_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2428_run8 0 0 1 10 (186983128640920) true = box17503_14_gram2428_right := by decide +kernel

private def box17503_14_gram2429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2428_left.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a851a4918484a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_14_gram2429_run0 : Option (Grid 11) := box17503_14_gram2429_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run0_eq : (box17503_14_gram2428_left.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a851a4918484a154a140a1a381a081a251)) = box17503_14_gram2429_run0 := by decide +kernel

private def box17503_14_gram2429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2429_run0.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a8))).map Grid.toRows)
private def box17503_14_gram2429_run8 : Option (Grid 11) := box17503_14_gram2429_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run8_eq : (box17503_14_gram2429_run0.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a8)) = box17503_14_gram2429_run8 := by decide +kernel

private def box17503_14_gram2429_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2429_run8.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8))).map Grid.toRows)
private def box17503_14_gram2429_run16 : Option (Grid 11) := box17503_14_gram2429_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run16_eq : (box17503_14_gram2429_run8.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8)) = box17503_14_gram2429_run16 := by decide +kernel

private def box17503_14_gram2429_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2429_run16.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a8))).map Grid.toRows)
private def box17503_14_gram2429_run24 : Option (Grid 11) := box17503_14_gram2429_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run24_eq : (box17503_14_gram2429_run16.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a8)) = box17503_14_gram2429_run24 := by decide +kernel

private def box17503_14_gram2429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2429_run24.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a39543))).map Grid.toRows)
private def box17503_14_gram2429_run32 : Option (Grid 11) := box17503_14_gram2429_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run32_eq : (box17503_14_gram2429_run24.bind (run row17503Orientation.signs 8 0xa84084104098905295419180913092a8a285905282a092a8a28592a39543)) = box17503_14_gram2429_run32 := by decide +kernel

private def box17503_14_gram2429_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2429_run32.bind (run row17503Orientation.signs 7 0xa840841040989052954191809130))).map Grid.toRows)
private def box17503_14_gram2429_run40 : Option (Grid 11) := box17503_14_gram2429_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2429_run40_eq : (box17503_14_gram2429_run32.bind (run row17503Orientation.signs 7 0xa840841040989052954191809130)) = box17503_14_gram2429_run40 := by decide +kernel

private theorem box17503_14_gram2429_run : box17503_14_gram2428_left.bind (run row17503Orientation.signs 47 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a851a4918484a154a140a1a381a081a251) = box17503_14_gram2429_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a851a4918484a154a140a1a381a081a251 box17503_14_gram2429_run0_eq (run_from_eq row17503Orientation.signs 8 31 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a8 box17503_14_gram2429_run8_eq (run_from_eq row17503Orientation.signs 8 23 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8 box17503_14_gram2429_run16_eq (run_from_eq row17503Orientation.signs 8 15 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a8 box17503_14_gram2429_run24_eq (run_from_eq row17503Orientation.signs 8 7 0xa84084104098905295419180913092a8a285905282a092a8a28592a39543 box17503_14_gram2429_run32_eq (box17503_14_gram2429_run40_eq)))))

def box17503_14_gram2429 : Tree 11 := .close 47 0xa84084104098905295419180913092a8a285905282a092a8a28592a3954354a182a032a0a28551a454a182a093a890a8a28551a4a94354a182a093a850a8a285a98193814381508182a053a851a851a4918484a154a140a1a381a081a251
private theorem box17503_14_gram2429_checked : box17503_14_gram2429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2428_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2429_run (by decide +kernel)

private def box17503_14_gram2430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2428_right.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3a183718387a184a154a1a381a271a041))).map Grid.toRows)
private def box17503_14_gram2430_run0 : Option (Grid 11) := box17503_14_gram2430_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run0_eq : (box17503_14_gram2428_right.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3a183718387a184a154a1a381a271a041)) = box17503_14_gram2430_run0 := by decide +kernel

private def box17503_14_gram2430_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3))).map Grid.toRows)
private def box17503_14_gram2430_run8 : Option (Grid 11) := box17503_14_gram2430_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run8_eq : (box17503_14_gram2430_run0.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3)) = box17503_14_gram2430_run8 := by decide +kernel

private def box17503_14_gram2430_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a0))).map Grid.toRows)
private def box17503_14_gram2430_run16 : Option (Grid 11) := box17503_14_gram2430_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run16_eq : (box17503_14_gram2430_run8.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a0)) = box17503_14_gram2430_run16 := by decide +kernel

private def box17503_14_gram2430_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run16.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a943))).map Grid.toRows)
private def box17503_14_gram2430_run24 : Option (Grid 11) := box17503_14_gram2430_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run24_eq : (box17503_14_gram2430_run16.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a943)) = box17503_14_gram2430_run24 := by decide +kernel

private def box17503_14_gram2430_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run24.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8))).map Grid.toRows)
private def box17503_14_gram2430_run32 : Option (Grid 11) := box17503_14_gram2430_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run32_eq : (box17503_14_gram2430_run24.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8)) = box17503_14_gram2430_run32 := by decide +kernel

private def box17503_14_gram2430_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run32.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271))).map Grid.toRows)
private def box17503_14_gram2430_run40 : Option (Grid 11) := box17503_14_gram2430_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run40_eq : (box17503_14_gram2430_run32.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271)) = box17503_14_gram2430_run40 := by decide +kernel

private def box17503_14_gram2430_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run40.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a4))).map Grid.toRows)
private def box17503_14_gram2430_run48 : Option (Grid 11) := box17503_14_gram2430_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run48_eq : (box17503_14_gram2430_run40.bind (run row17503Orientation.signs 8 0x905250a19541a041918091a890a84098928551a4)) = box17503_14_gram2430_run48 := by decide +kernel

private def box17503_14_gram2430_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2430_run48.bind (run row17503Orientation.signs 2 0x905250a1))).map Grid.toRows)
private def box17503_14_gram2430_run56 : Option (Grid 11) := box17503_14_gram2430_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2430_run56_eq : (box17503_14_gram2430_run48.bind (run row17503Orientation.signs 2 0x905250a1)) = box17503_14_gram2430_run56 := by decide +kernel

private theorem box17503_14_gram2430_run : box17503_14_gram2428_right.bind (run row17503Orientation.signs 58 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3a183718387a184a154a1a381a271a041) = box17503_14_gram2430_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3a183718387a184a154a1a381a271a041 box17503_14_gram2430_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3 box17503_14_gram2430_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a0 box17503_14_gram2430_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a943 box17503_14_gram2430_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8 box17503_14_gram2430_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271 box17503_14_gram2430_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x905250a19541a041918091a890a84098928551a4 box17503_14_gram2430_run48_eq (box17503_14_gram2430_run56_eq)))))))

def box17503_14_gram2430 : Tree 11 := .close 58 0x905250a19541a041918091a890a84098928551a495a3a183a943905284a154a1a3719271725182a0217097a893a853a851a850a8a28591a451a495a3a18371837083a94354a1938143815081a3717251a94182a075a853a891a851a870a851a4918487a3a183718387a184a154a1a381a271a041
private theorem box17503_14_gram2430_checked : box17503_14_gram2430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2428_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2430_run (by decide +kernel)

def box17503_14_gram2428 : Tree 11 := .split 14 0x51a454a151a454a151a454a1a1835183904153a8a083a38140818031 1 10 (186983128640920) box17503_14_gram2429 box17503_14_gram2430
private theorem box17503_14_gram2428_checked : box17503_14_gram2428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2424_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2428_run box17503_14_gram2428_left_eq box17503_14_gram2428_right_eq box17503_14_gram2429_checked box17503_14_gram2430_checked

def box17503_14_gram2424 : Tree 11 := .split 10 0x51a454a151a454a151a454a151a495a851a8a285 1 8 (140773561118213) box17503_14_gram2425 box17503_14_gram2428
private theorem box17503_14_gram2424_checked : box17503_14_gram2424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2423_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2424_run box17503_14_gram2424_left_eq box17503_14_gram2424_right_eq box17503_14_gram2425_checked box17503_14_gram2428_checked

private def box17503_14_gram2431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2423_right.bind (run row17503Orientation.signs 8 0x51a454a1904153a851a495a851a887a5a285))).map Grid.toRows)
private def box17503_14_gram2431_run0 : Option (Grid 11) := box17503_14_gram2431_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2431_run0_eq : (box17503_14_gram2423_right.bind (run row17503Orientation.signs 8 0x51a454a1904153a851a495a851a887a5a285)) = box17503_14_gram2431_run0 := by decide +kernel

private def box17503_14_gram2431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2431_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_14_gram2431_run8 : Option (Grid 11) := box17503_14_gram2431_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2431_run8_eq : (box17503_14_gram2431_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_14_gram2431_run8 := by decide +kernel

private theorem box17503_14_gram2431_run : box17503_14_gram2423_right.bind (run row17503Orientation.signs 9 0x51a454a1904153a851a495a851a887a5a285) = box17503_14_gram2431_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a1904153a851a495a851a887a5a285 box17503_14_gram2431_run0_eq (box17503_14_gram2431_run8_eq)

private def box17503_14_gram2431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2431_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram2431_left : Option (Grid 11) := box17503_14_gram2431_leftRows.map Grid.ofRows
private theorem box17503_14_gram2431_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2431_run8 0 0 1 8 (140773561118213) false = box17503_14_gram2431_left := by decide +kernel

private def box17503_14_gram2431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2431_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram2431_right : Option (Grid 11) := box17503_14_gram2431_rightRows.map Grid.ofRows
private theorem box17503_14_gram2431_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2431_run8 0 0 1 8 (140773561118213) true = box17503_14_gram2431_right := by decide +kernel

private def box17503_14_gram2432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2431_left.bind (run row17503Orientation.signs 8 0x403151a450a4a98193814381408184a054a0a380431050a850a49184a081408184a0a1835183a08340818031))).map Grid.toRows)
private def box17503_14_gram2432_run0 : Option (Grid 11) := box17503_14_gram2432_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2432_run0_eq : (box17503_14_gram2431_left.bind (run row17503Orientation.signs 8 0x403151a450a4a98193814381408184a054a0a380431050a850a49184a081408184a0a1835183a08340818031)) = box17503_14_gram2432_run0 := by decide +kernel

private def box17503_14_gram2432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2432_run0.bind (run row17503Orientation.signs 8 0x403151a450a4a98193814381408184a054a0a380431050a850a49184))).map Grid.toRows)
private def box17503_14_gram2432_run8 : Option (Grid 11) := box17503_14_gram2432_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2432_run8_eq : (box17503_14_gram2432_run0.bind (run row17503Orientation.signs 8 0x403151a450a4a98193814381408184a054a0a380431050a850a49184)) = box17503_14_gram2432_run8 := by decide +kernel

private def box17503_14_gram2432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2432_run8.bind (run row17503Orientation.signs 6 0x403151a450a4a98193814381))).map Grid.toRows)
private def box17503_14_gram2432_run16 : Option (Grid 11) := box17503_14_gram2432_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2432_run16_eq : (box17503_14_gram2432_run8.bind (run row17503Orientation.signs 6 0x403151a450a4a98193814381)) = box17503_14_gram2432_run16 := by decide +kernel

private theorem box17503_14_gram2432_run : box17503_14_gram2431_left.bind (run row17503Orientation.signs 22 0x403151a450a4a98193814381408184a054a0a380431050a850a49184a081408184a0a1835183a08340818031) = box17503_14_gram2432_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x403151a450a4a98193814381408184a054a0a380431050a850a49184a081408184a0a1835183a08340818031 box17503_14_gram2432_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x403151a450a4a98193814381408184a054a0a380431050a850a49184 box17503_14_gram2432_run8_eq (box17503_14_gram2432_run16_eq))

private def box17503_14_gram2432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2432_run16 0 0 1 10 (186810778171168) false).map Grid.toRows)
private def box17503_14_gram2432_left : Option (Grid 11) := box17503_14_gram2432_leftRows.map Grid.ofRows
private theorem box17503_14_gram2432_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2432_run16 0 0 1 10 (186810778171168) false = box17503_14_gram2432_left := by decide +kernel

private def box17503_14_gram2432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2432_run16 0 0 1 10 (186810778171168) true).map Grid.toRows)
private def box17503_14_gram2432_right : Option (Grid 11) := box17503_14_gram2432_rightRows.map Grid.ofRows
private theorem box17503_14_gram2432_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2432_run16 0 0 1 10 (186810778171168) true = box17503_14_gram2432_right := by decide +kernel

private def box17503_14_gram2433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2432_left.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a94384a154a140a1a081a251425154a04310))).map Grid.toRows)
private def box17503_14_gram2433_run0 : Option (Grid 11) := box17503_14_gram2433_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2433_run0_eq : (box17503_14_gram2432_left.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a94384a154a140a1a081a251425154a04310)) = box17503_14_gram2433_run0 := by decide +kernel

private def box17503_14_gram2433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2433_run0.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a943))).map Grid.toRows)
private def box17503_14_gram2433_run8 : Option (Grid 11) := box17503_14_gram2433_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2433_run8_eq : (box17503_14_gram2433_run0.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a943)) = box17503_14_gram2433_run8 := by decide +kernel

private def box17503_14_gram2433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2433_run8.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a0))).map Grid.toRows)
private def box17503_14_gram2433_run16 : Option (Grid 11) := box17503_14_gram2433_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2433_run16_eq : (box17503_14_gram2433_run8.bind (run row17503Orientation.signs 8 0x4098809490626032923140312130321091842193438184a0)) = box17503_14_gram2433_run16 := by decide +kernel

private def box17503_14_gram2433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2433_run16.bind (run row17503Orientation.signs 4 0x4098809490626032))).map Grid.toRows)
private def box17503_14_gram2433_run24 : Option (Grid 11) := box17503_14_gram2433_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2433_run24_eq : (box17503_14_gram2433_run16.bind (run row17503Orientation.signs 4 0x4098809490626032)) = box17503_14_gram2433_run24 := by decide +kernel

private theorem box17503_14_gram2433_run : box17503_14_gram2432_left.bind (run row17503Orientation.signs 28 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a94384a154a140a1a081a251425154a04310) = box17503_14_gram2433_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a94384a154a140a1a081a251425154a04310 box17503_14_gram2433_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a943 box17503_14_gram2433_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4098809490626032923140312130321091842193438184a0 box17503_14_gram2433_run16_eq (box17503_14_gram2433_run24_eq)))

def box17503_14_gram2433 : Tree 11 := .close 28 0x4098809490626032923140312130321091842193438184a032a0a3802130431093a891843254a94384a154a140a1a081a251425154a04310
private theorem box17503_14_gram2433_checked : box17503_14_gram2433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2432_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2433_run (by decide +kernel)

private def box17503_14_gram2434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2432_right.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a47183a94387a154a140a1a381a271a041))).map Grid.toRows)
private def box17503_14_gram2434_run0 : Option (Grid 11) := box17503_14_gram2434_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2434_run0_eq : (box17503_14_gram2432_right.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a47183a94387a154a140a1a381a271a041)) = box17503_14_gram2434_run0 := by decide +kernel

private def box17503_14_gram2434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2434_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a4))).map Grid.toRows)
private def box17503_14_gram2434_run8 : Option (Grid 11) := box17503_14_gram2434_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2434_run8_eq : (box17503_14_gram2434_run0.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a4)) = box17503_14_gram2434_run8 := by decide +kernel

private def box17503_14_gram2434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2434_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293))).map Grid.toRows)
private def box17503_14_gram2434_run16 : Option (Grid 11) := box17503_14_gram2434_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2434_run16_eq : (box17503_14_gram2434_run8.bind (run row17503Orientation.signs 8 0x906292312130321090a821a56054a293)) = box17503_14_gram2434_run16 := by decide +kernel

private theorem box17503_14_gram2434_run : box17503_14_gram2432_right.bind (run row17503Orientation.signs 24 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a47183a94387a154a140a1a381a271a041) = box17503_14_gram2434_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a47183a94387a154a140a1a381a271a041 box17503_14_gram2434_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a4 box17503_14_gram2434_run8_eq (box17503_14_gram2434_run16_eq))

def box17503_14_gram2434 : Tree 11 := .close 24 0x906292312130321090a821a56054a293a94354a1657132a0431075a893a851a47183a94387a154a140a1a381a271a041
private theorem box17503_14_gram2434_checked : box17503_14_gram2434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2432_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2434_run (by decide +kernel)

def box17503_14_gram2432 : Tree 11 := .split 22 0x403151a450a4a98193814381408184a054a0a380431050a850a49184a081408184a0a1835183a08340818031 1 10 (186810778171168) box17503_14_gram2433 box17503_14_gram2434
private theorem box17503_14_gram2432_checked : box17503_14_gram2432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2431_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2432_run box17503_14_gram2432_left_eq box17503_14_gram2432_right_eq box17503_14_gram2433_checked box17503_14_gram2434_checked

private def box17503_14_gram2435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2431_right.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a151a4a15454a1a38193815183a0838031))).map Grid.toRows)
private def box17503_14_gram2435_run0 : Option (Grid 11) := box17503_14_gram2435_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2435_run0_eq : (box17503_14_gram2431_right.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a151a4a15454a1a38193815183a0838031)) = box17503_14_gram2435_run0 := by decide +kernel

private def box17503_14_gram2435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2435_run0.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a1))).map Grid.toRows)
private def box17503_14_gram2435_run8 : Option (Grid 11) := box17503_14_gram2435_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2435_run8_eq : (box17503_14_gram2435_run0.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a1)) = box17503_14_gram2435_run8 := by decide +kernel

private def box17503_14_gram2435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2435_run8.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1))).map Grid.toRows)
private def box17503_14_gram2435_run16 : Option (Grid 11) := box17503_14_gram2435_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2435_run16_eq : (box17503_14_gram2435_run8.bind (run row17503Orientation.signs 8 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1)) = box17503_14_gram2435_run16 := by decide +kernel

private def box17503_14_gram2435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2435_run16.bind (run row17503Orientation.signs 6 0x93a8a943a3814381a25193a8))).map Grid.toRows)
private def box17503_14_gram2435_run24 : Option (Grid 11) := box17503_14_gram2435_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2435_run24_eq : (box17503_14_gram2435_run16.bind (run row17503Orientation.signs 6 0x93a8a943a3814381a25193a8)) = box17503_14_gram2435_run24 := by decide +kernel

private theorem box17503_14_gram2435_run : box17503_14_gram2431_right.bind (run row17503Orientation.signs 30 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a151a4a15454a1a38193815183a0838031) = box17503_14_gram2435_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a151a4a15454a1a38193815183a0838031 box17503_14_gram2435_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a1 box17503_14_gram2435_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1 box17503_14_gram2435_run16_eq (box17503_14_gram2435_run24_eq)))

private def box17503_14_gram2435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2435_run24 0 0 1 10 (185832384216237) false).map Grid.toRows)
private def box17503_14_gram2435_left : Option (Grid 11) := box17503_14_gram2435_leftRows.map Grid.ofRows
private theorem box17503_14_gram2435_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2435_run24 0 0 1 10 (185832384216237) false = box17503_14_gram2435_left := by decide +kernel

private def box17503_14_gram2435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2435_run24 0 0 1 10 (185832384216237) true).map Grid.toRows)
private def box17503_14_gram2435_right : Option (Grid 11) := box17503_14_gram2435_rightRows.map Grid.ofRows
private theorem box17503_14_gram2435_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2435_run24 0 0 1 10 (185832384216237) true = box17503_14_gram2435_right := by decide +kernel

private def box17503_14_gram2436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2435_left.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a891843254a94384a154a1a381a081a2514251))).map Grid.toRows)
private def box17503_14_gram2436_run0 : Option (Grid 11) := box17503_14_gram2436_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2436_run0_eq : (box17503_14_gram2435_left.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a891843254a94384a154a1a381a081a2514251)) = box17503_14_gram2436_run0 := by decide +kernel

private def box17503_14_gram2436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2436_run0.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a89184))).map Grid.toRows)
private def box17503_14_gram2436_run8 : Option (Grid 11) := box17503_14_gram2436_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2436_run8_eq : (box17503_14_gram2436_run0.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a89184)) = box17503_14_gram2436_run8 := by decide +kernel

private def box17503_14_gram2436_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2436_run8.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130))).map Grid.toRows)
private def box17503_14_gram2436_run16 : Option (Grid 11) := box17503_14_gram2436_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2436_run16_eq : (box17503_14_gram2436_run8.bind (run row17503Orientation.signs 8 0x3210329421544293924342512130321042a551a492a3a293219354a12130)) = box17503_14_gram2436_run16 := by decide +kernel

private def box17503_14_gram2436_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2436_run16.bind (run row17503Orientation.signs 7 0x3210329421544293924342512130))).map Grid.toRows)
private def box17503_14_gram2436_run24 : Option (Grid 11) := box17503_14_gram2436_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2436_run24_eq : (box17503_14_gram2436_run16.bind (run row17503Orientation.signs 7 0x3210329421544293924342512130)) = box17503_14_gram2436_run24 := by decide +kernel

private theorem box17503_14_gram2436_run : box17503_14_gram2435_left.bind (run row17503Orientation.signs 31 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a891843254a94384a154a1a381a081a2514251) = box17503_14_gram2436_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a891843254a94384a154a1a381a081a2514251 box17503_14_gram2436_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a89184 box17503_14_gram2436_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x3210329421544293924342512130321042a551a492a3a293219354a12130 box17503_14_gram2436_run16_eq (box17503_14_gram2436_run24_eq)))

def box17503_14_gram2436 : Tree 11 := .close 31 0x3210329421544293924342512130321042a551a492a3a293219354a12130321051a4219332a0213093a851a891843254a94384a154a1a381a081a2514251
private theorem box17503_14_gram2436_checked : box17503_14_gram2436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2435_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2436_run (by decide +kernel)

private def box17503_14_gram2437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2435_right.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183a94387a175a154a140a1a381a04182a0))).map Grid.toRows)
private def box17503_14_gram2437_run0 : Option (Grid 11) := box17503_14_gram2437_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2437_run0_eq : (box17503_14_gram2435_right.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183a94387a175a154a140a1a381a04182a0)) = box17503_14_gram2437_run0 := by decide +kernel

private def box17503_14_gram2437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2437_run0.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183))).map Grid.toRows)
private def box17503_14_gram2437_run8 : Option (Grid 11) := box17503_14_gram2437_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2437_run8_eq : (box17503_14_gram2437_run0.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183)) = box17503_14_gram2437_run8 := by decide +kernel

private def box17503_14_gram2437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2437_run8.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a8))).map Grid.toRows)
private def box17503_14_gram2437_run16 : Option (Grid 11) := box17503_14_gram2437_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2437_run16_eq : (box17503_14_gram2437_run8.bind (run row17503Orientation.signs 8 0x40988094905284a1958150819271725140515031217097a875a8)) = box17503_14_gram2437_run16 := by decide +kernel

private def box17503_14_gram2437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2437_run16.bind (run row17503Orientation.signs 5 0x40988094905284a19581))).map Grid.toRows)
private def box17503_14_gram2437_run24 : Option (Grid 11) := box17503_14_gram2437_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2437_run24_eq : (box17503_14_gram2437_run16.bind (run row17503Orientation.signs 5 0x40988094905284a19581)) = box17503_14_gram2437_run24 := by decide +kernel

private theorem box17503_14_gram2437_run : box17503_14_gram2435_right.bind (run row17503Orientation.signs 29 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183a94387a175a154a140a1a381a04182a0) = box17503_14_gram2437_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183a94387a175a154a140a1a381a04182a0 box17503_14_gram2437_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183 box17503_14_gram2437_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x40988094905284a1958150819271725140515031217097a875a8 box17503_14_gram2437_run16_eq (box17503_14_gram2437_run24_eq)))

def box17503_14_gram2437 : Tree 11 := .close 29 0x40988094905284a1958150819271725140515031217097a875a891a890a870a8728551a450a4a1547183a94387a175a154a140a1a381a04182a0
private theorem box17503_14_gram2437_checked : box17503_14_gram2437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2435_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2437_run (by decide +kernel)

def box17503_14_gram2435 : Tree 11 := .split 30 0x93a8a943a3814381a25193a851a454a1a98151a49184a15484a154a1a15454a151a4a15454a151a4a15454a151a4a15454a1a38193815183a0838031 1 10 (185832384216237) box17503_14_gram2436 box17503_14_gram2437
private theorem box17503_14_gram2435_checked : box17503_14_gram2435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2431_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2435_run box17503_14_gram2435_left_eq box17503_14_gram2435_right_eq box17503_14_gram2436_checked box17503_14_gram2437_checked

def box17503_14_gram2431 : Tree 11 := .split 9 0x51a454a1904153a851a495a851a887a5a285 1 8 (140773561118213) box17503_14_gram2432 box17503_14_gram2435
private theorem box17503_14_gram2431_checked : box17503_14_gram2431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2423_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2431_run box17503_14_gram2431_left_eq box17503_14_gram2431_right_eq box17503_14_gram2432_checked box17503_14_gram2435_checked

def box17503_14_gram2423 : Tree 11 := .split 1 0x91a4 8 10 (-15741129565987) box17503_14_gram2424 box17503_14_gram2431
private theorem box17503_14_gram2423_checked : box17503_14_gram2423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2417_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2423_run box17503_14_gram2423_left_eq box17503_14_gram2423_right_eq box17503_14_gram2424_checked box17503_14_gram2431_checked

def box17503_14_gram2417 : Tree 11 := .split 1 0xa285 1 8 (128795131357800) box17503_14_gram2418 box17503_14_gram2423
theorem box17503_14_gram2417_checked : box17503_14_gram2417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2387_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2417_run box17503_14_gram2417_left_eq box17503_14_gram2417_right_eq box17503_14_gram2418_checked box17503_14_gram2423_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
