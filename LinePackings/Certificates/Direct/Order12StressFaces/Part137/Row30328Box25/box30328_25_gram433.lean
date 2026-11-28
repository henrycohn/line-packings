module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram432_left.bind (run row30328Orientation.signs 2 0xb2a5ba75))).map Grid.toRows)
private def box30328_25_gram433_run0 : Option (Grid 12) := box30328_25_gram433_run0Rows.map Grid.ofRows
private theorem box30328_25_gram433_run0_eq : (box30328_25_gram432_left.bind (run row30328Orientation.signs 2 0xb2a5ba75)) = box30328_25_gram433_run0 := by decide +kernel

private theorem box30328_25_gram433_run : box30328_25_gram432_left.bind (run row30328Orientation.signs 2 0xb2a5ba75) = box30328_25_gram433_run0 :=
  box30328_25_gram433_run0_eq

private def box30328_25_gram433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram433_run0 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram433_left : Option (Grid 12) := box30328_25_gram433_leftRows.map Grid.ofRows
private theorem box30328_25_gram433_left_eq : splitChild? row30328Orientation.signs box30328_25_gram433_run0 0 0 0 5 (174567631382846) false = box30328_25_gram433_left := by decide +kernel

private def box30328_25_gram433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram433_run0 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram433_right : Option (Grid 12) := box30328_25_gram433_rightRows.map Grid.ofRows
private theorem box30328_25_gram433_right_eq : splitChild? row30328Orientation.signs box30328_25_gram433_run0 0 0 0 5 (174567631382846) true = box30328_25_gram433_right := by decide +kernel

private def box30328_25_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram433_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_25_gram434_run0 : Option (Grid 12) := box30328_25_gram434_run0Rows.map Grid.ofRows
private theorem box30328_25_gram434_run0_eq : (box30328_25_gram433_left.bind (run row30328Orientation.signs 32 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150)) = box30328_25_gram434_run0 := by decide +kernel

private def box30328_25_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram434_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052))).map Grid.toRows)
private def box30328_25_gram434_run32 : Option (Grid 12) := box30328_25_gram434_run32Rows.map Grid.ofRows
private theorem box30328_25_gram434_run32_eq : (box30328_25_gram434_run0.bind (run row30328Orientation.signs 32 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052)) = box30328_25_gram434_run32 := by decide +kernel

private def box30328_25_gram434_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram434_run32.bind (run row30328Orientation.signs 25 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5))).map Grid.toRows)
private def box30328_25_gram434_run64 : Option (Grid 12) := box30328_25_gram434_run64Rows.map Grid.ofRows
private theorem box30328_25_gram434_run64_eq : (box30328_25_gram434_run32.bind (run row30328Orientation.signs 25 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5)) = box30328_25_gram434_run64 := by decide +kernel

private theorem box30328_25_gram434_run : box30328_25_gram433_left.bind (run row30328Orientation.signs 89 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150) = box30328_25_gram434_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150 box30328_25_gram434_run0_eq (run_from_eq row30328Orientation.signs 32 25 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052 box30328_25_gram434_run32_eq (box30328_25_gram434_run64_eq))

private def box30328_25_gram434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram434_run64 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram434_left : Option (Grid 12) := box30328_25_gram434_leftRows.map Grid.ofRows
private theorem box30328_25_gram434_left_eq : splitChild? row30328Orientation.signs box30328_25_gram434_run64 0 0 0 7 (83839848594065) false = box30328_25_gram434_left := by decide +kernel

private def box30328_25_gram434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram434_run64 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram434_right : Option (Grid 12) := box30328_25_gram434_rightRows.map Grid.ofRows
private theorem box30328_25_gram434_right_eq : splitChild? row30328Orientation.signs box30328_25_gram434_run64 0 0 0 7 (83839848594065) true = box30328_25_gram434_right := by decide +kernel

private def box30328_25_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram434_left.bind (run row30328Orientation.signs 32 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b680b6a2b5b1a5a175867380738753a0726072b271a051a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a031707120))).map Grid.toRows)
private def box30328_25_gram435_run0 : Option (Grid 12) := box30328_25_gram435_run0Rows.map Grid.ofRows
private theorem box30328_25_gram435_run0_eq : (box30328_25_gram434_left.bind (run row30328Orientation.signs 32 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b680b6a2b5b1a5a175867380738753a0726072b271a051a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a031707120)) = box30328_25_gram435_run0 := by decide +kernel

private def box30328_25_gram435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram435_run0.bind (run row30328Orientation.signs 21 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b6))).map Grid.toRows)
private def box30328_25_gram435_run32 : Option (Grid 12) := box30328_25_gram435_run32Rows.map Grid.ofRows
private theorem box30328_25_gram435_run32_eq : (box30328_25_gram435_run0.bind (run row30328Orientation.signs 21 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b6)) = box30328_25_gram435_run32 := by decide +kernel

private theorem box30328_25_gram435_run : box30328_25_gram434_left.bind (run row30328Orientation.signs 53 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b680b6a2b5b1a5a175867380738753a0726072b271a051a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a031707120) = box30328_25_gram435_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b680b6a2b5b1a5a175867380738753a0726072b271a051a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a031707120 box30328_25_gram435_run0_eq (box30328_25_gram435_run32_eq)

def box30328_25_gram435 : Tree 12 := .close 53 0x63b8b387b38663858675876587638653657287327632653272a06370873076305310321063b831b782b680b6a2b5b1a5a175867380738753a0726072b271a051a1b071b072a0b3706370b3105310a2b5b1a5b275a175a0726072b052b271b071a05171b072a031707120
private theorem box30328_25_gram435_checked : box30328_25_gram435.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram434_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram435_run (by decide +kernel)

private def box30328_25_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram434_right.bind (run row30328Orientation.signs 32 0x827672b57685b2656583865382535382853265326370873063b882b66073867280528732873063b882b680b665a386738073825363b8b3a58673827387536370b3105310321060723170))).map Grid.toRows)
private def box30328_25_gram436_run0 : Option (Grid 12) := box30328_25_gram436_run0Rows.map Grid.ofRows
private theorem box30328_25_gram436_run0_eq : (box30328_25_gram434_right.bind (run row30328Orientation.signs 32 0x827672b57685b2656583865382535382853265326370873063b882b66073867280528732873063b882b680b665a386738073825363b8b3a58673827387536370b3105310321060723170)) = box30328_25_gram436_run0 := by decide +kernel

private def box30328_25_gram436_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram436_run0.bind (run row30328Orientation.signs 5 0x827672b57685b2656583))).map Grid.toRows)
private def box30328_25_gram436_run32 : Option (Grid 12) := box30328_25_gram436_run32Rows.map Grid.ofRows
private theorem box30328_25_gram436_run32_eq : (box30328_25_gram436_run0.bind (run row30328Orientation.signs 5 0x827672b57685b2656583)) = box30328_25_gram436_run32 := by decide +kernel

private theorem box30328_25_gram436_run : box30328_25_gram434_right.bind (run row30328Orientation.signs 37 0x827672b57685b2656583865382535382853265326370873063b882b66073867280528732873063b882b680b665a386738073825363b8b3a58673827387536370b3105310321060723170) = box30328_25_gram436_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x827672b57685b2656583865382535382853265326370873063b882b66073867280528732873063b882b680b665a386738073825363b8b3a58673827387536370b3105310321060723170 box30328_25_gram436_run0_eq (box30328_25_gram436_run32_eq)

def box30328_25_gram436 : Tree 12 := .close 37 0x827672b57685b2656583865382535382853265326370873063b882b66073867280528732873063b882b680b665a386738073825363b8b3a58673827387536370b3105310321060723170
private theorem box30328_25_gram436_checked : box30328_25_gram436.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram434_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram436_run (by decide +kernel)

def box30328_25_gram434 : Tree 12 := .split 89 0xa2b5b1a5a1723172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a032a0a2b5b1a5a372a172a072b052b271b071a05171b072a0a172a072b052b271b071a05171b072a03270a172a072b052b271b071a05171b072a072b571a56372a172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a120b210a0b5b0a5b0522150 0 7 (83839848594065) box30328_25_gram435 box30328_25_gram436
private theorem box30328_25_gram434_checked : box30328_25_gram434.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram433_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram434_run box30328_25_gram434_left_eq box30328_25_gram434_right_eq box30328_25_gram435_checked box30328_25_gram436_checked

private def box30328_25_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram433_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_25_gram437_run0 : Option (Grid 12) := box30328_25_gram437_run0Rows.map Grid.ofRows
private theorem box30328_25_gram437_run0_eq : (box30328_25_gram433_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052b2512150)) = box30328_25_gram437_run0 := by decide +kernel

private def box30328_25_gram437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram437_run0.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a1b0b2a072b5a0b5))).map Grid.toRows)
private def box30328_25_gram437_run32 : Option (Grid 12) := box30328_25_gram437_run32Rows.map Grid.ofRows
private theorem box30328_25_gram437_run32_eq : (box30328_25_gram437_run0.bind (run row30328Orientation.signs 8 0xa0b5b0a5b052a051a1b0b2a072b5a0b5)) = box30328_25_gram437_run32 := by decide +kernel

private theorem box30328_25_gram437_run : box30328_25_gram433_right.bind (run row30328Orientation.signs 40 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052b2512150) = box30328_25_gram437_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052b2512150 box30328_25_gram437_run0_eq (box30328_25_gram437_run32_eq)

private def box30328_25_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram437_run32 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram437_left : Option (Grid 12) := box30328_25_gram437_leftRows.map Grid.ofRows
private theorem box30328_25_gram437_left_eq : splitChild? row30328Orientation.signs box30328_25_gram437_run32 0 0 0 7 (83839848594065) false = box30328_25_gram437_left := by decide +kernel

private def box30328_25_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram437_run32 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram437_right : Option (Grid 12) := box30328_25_gram437_rightRows.map Grid.ofRows
private theorem box30328_25_gram437_right_eq : splitChild? row30328Orientation.signs box30328_25_gram437_run32 0 0 0 7 (83839848594065) true = box30328_25_gram437_right := by decide +kernel

private def box30328_25_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram437_left.bind (run row30328Orientation.signs 32 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b370637031706520b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0))).map Grid.toRows)
private def box30328_25_gram438_run0 : Option (Grid 12) := box30328_25_gram438_run0Rows.map Grid.ofRows
private theorem box30328_25_gram438_run0_eq : (box30328_25_gram437_left.bind (run row30328Orientation.signs 32 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b370637031706520b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0)) = box30328_25_gram438_run0 := by decide +kernel

private def box30328_25_gram438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram438_run0.bind (run row30328Orientation.signs 32 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0))).map Grid.toRows)
private def box30328_25_gram438_run32 : Option (Grid 12) := box30328_25_gram438_run32Rows.map Grid.ofRows
private theorem box30328_25_gram438_run32_eq : (box30328_25_gram438_run0.bind (run row30328Orientation.signs 32 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0)) = box30328_25_gram438_run32 := by decide +kernel

private def box30328_25_gram438_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram438_run32.bind (run row30328Orientation.signs 31 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5))).map Grid.toRows)
private def box30328_25_gram438_run64 : Option (Grid 12) := box30328_25_gram438_run64Rows.map Grid.ofRows
private theorem box30328_25_gram438_run64_eq : (box30328_25_gram438_run32.bind (run row30328Orientation.signs 31 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5)) = box30328_25_gram438_run64 := by decide +kernel

private theorem box30328_25_gram438_run : box30328_25_gram437_left.bind (run row30328Orientation.signs 95 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b370637031706520b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0) = box30328_25_gram438_run64 :=
  run_from_eq row30328Orientation.signs 32 63 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b370637031706520b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0 box30328_25_gram438_run0_eq (run_from_eq row30328Orientation.signs 32 31 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b0 box30328_25_gram438_run32_eq (box30328_25_gram438_run64_eq))

def box30328_25_gram438 : Tree 12 := .close 95 0x708680767685867580736073876360728732653272a06370763063b882b6876560738653825360726532a051a1b072a0b3706370b3105310321063b8a2b5b1a58673827387536572a172a0726072b052b271b071a05171b072a063703170b3105310321063b8a2b5b1a58673a172a0726072b052b271b071a05187b0a1b071b072a0b370637031706520b310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a03270a2b5b1a5a172a072b052b271b071a051a1b071b072a0
private theorem box30328_25_gram438_checked : box30328_25_gram438.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram437_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram438_run (by decide +kernel)

private def box30328_25_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram437_right.bind (run row30328Orientation.signs 13 0x312082a06370327082306520a8b78073a8538753607272a05370))).map Grid.toRows)
private def box30328_25_gram439_run0 : Option (Grid 12) := box30328_25_gram439_run0Rows.map Grid.ofRows
private theorem box30328_25_gram439_run0_eq : (box30328_25_gram437_right.bind (run row30328Orientation.signs 13 0x312082a06370327082306520a8b78073a8538753607272a05370)) = box30328_25_gram439_run0 := by decide +kernel

private theorem box30328_25_gram439_run : box30328_25_gram437_right.bind (run row30328Orientation.signs 13 0x312082a06370327082306520a8b78073a8538753607272a05370) = box30328_25_gram439_run0 :=
  box30328_25_gram439_run0_eq

private def box30328_25_gram439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram439_run0 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram439_left : Option (Grid 12) := box30328_25_gram439_leftRows.map Grid.ofRows
private theorem box30328_25_gram439_left_eq : splitChild? row30328Orientation.signs box30328_25_gram439_run0 0 0 5 7 (-157321016203784) false = box30328_25_gram439_left := by decide +kernel

private def box30328_25_gram439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram439_run0 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram439_right : Option (Grid 12) := box30328_25_gram439_rightRows.map Grid.ofRows
private theorem box30328_25_gram439_right_eq : splitChild? row30328Orientation.signs box30328_25_gram439_run0 0 0 5 7 (-157321016203784) true = box30328_25_gram439_right := by decide +kernel

private def box30328_25_gram440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram439_left.bind (run row30328Orientation.signs 32 0x70535382508285328520531082b680b68073875386538253657260726532637032703170531063b872b5b3a571a5b0a5ba75867387536072b352b052b27153703270317072507150))).map Grid.toRows)
private def box30328_25_gram440_run0 : Option (Grid 12) := box30328_25_gram440_run0Rows.map Grid.ofRows
private theorem box30328_25_gram440_run0_eq : (box30328_25_gram439_left.bind (run row30328Orientation.signs 32 0x70535382508285328520531082b680b68073875386538253657260726532637032703170531063b872b5b3a571a5b0a5ba75867387536072b352b052b27153703270317072507150)) = box30328_25_gram440_run0 := by decide +kernel

private def box30328_25_gram440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram440_run0.bind (run row30328Orientation.signs 4 0x7053538250828532))).map Grid.toRows)
private def box30328_25_gram440_run32 : Option (Grid 12) := box30328_25_gram440_run32Rows.map Grid.ofRows
private theorem box30328_25_gram440_run32_eq : (box30328_25_gram440_run0.bind (run row30328Orientation.signs 4 0x7053538250828532)) = box30328_25_gram440_run32 := by decide +kernel

private theorem box30328_25_gram440_run : box30328_25_gram439_left.bind (run row30328Orientation.signs 36 0x70535382508285328520531082b680b68073875386538253657260726532637032703170531063b872b5b3a571a5b0a5ba75867387536072b352b052b27153703270317072507150) = box30328_25_gram440_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x70535382508285328520531082b680b68073875386538253657260726532637032703170531063b872b5b3a571a5b0a5ba75867387536072b352b052b27153703270317072507150 box30328_25_gram440_run0_eq (box30328_25_gram440_run32_eq)

def box30328_25_gram440 : Tree 12 := .close 36 0x70535382508285328520531082b680b68073875386538253657260726532637032703170531063b872b5b3a571a5b0a5ba75867387536072b352b052b27153703270317072507150
private theorem box30328_25_gram440_checked : box30328_25_gram440.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram439_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram440_run (by decide +kernel)

private def box30328_25_gram441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram439_right.bind (run row30328Orientation.signs 32 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b071b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370))).map Grid.toRows)
private def box30328_25_gram441_run0 : Option (Grid 12) := box30328_25_gram441_run0Rows.map Grid.ofRows
private theorem box30328_25_gram441_run0_eq : (box30328_25_gram439_right.bind (run row30328Orientation.signs 32 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b071b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370)) = box30328_25_gram441_run0 := by decide +kernel

private def box30328_25_gram441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram441_run0.bind (run row30328Orientation.signs 32 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_25_gram441_run32 : Option (Grid 12) := box30328_25_gram441_run32Rows.map Grid.ofRows
private theorem box30328_25_gram441_run32_eq : (box30328_25_gram441_run0.bind (run row30328Orientation.signs 32 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a0)) = box30328_25_gram441_run32 := by decide +kernel

private theorem box30328_25_gram441_run : box30328_25_gram439_right.bind (run row30328Orientation.signs 64 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b071b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370) = box30328_25_gram441_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b071b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370 box30328_25_gram441_run0_eq (box30328_25_gram441_run32_eq)

def box30328_25_gram441 : Tree 12 := .close 64 0x8076768586758765807360738763657260726532637087608730763063b880b6b3a5867380738753b3105310321063b8b1a5b0a586736072b052a051a1b0b2a072a063703170b31063b8a2b5a0b5b1a5b0a58673b3a2a37231726072b052a051a1b071b0b2a072a032707210b3a7a2b572b5a0b5b1a571a5b0a5ba7587535370
private theorem box30328_25_gram441_checked : box30328_25_gram441.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram439_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram441_run (by decide +kernel)

def box30328_25_gram439 : Tree 12 := .split 13 0x312082a06370327082306520a8b78073a8538753607272a05370 5 7 (-157321016203784) box30328_25_gram440 box30328_25_gram441
private theorem box30328_25_gram439_checked : box30328_25_gram439.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram437_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram439_run box30328_25_gram439_left_eq box30328_25_gram439_right_eq box30328_25_gram440_checked box30328_25_gram441_checked

def box30328_25_gram437 : Tree 12 := .split 40 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052b2512150 0 7 (83839848594065) box30328_25_gram438 box30328_25_gram439
private theorem box30328_25_gram437_checked : box30328_25_gram437.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram433_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram437_run box30328_25_gram437_left_eq box30328_25_gram437_right_eq box30328_25_gram438_checked box30328_25_gram439_checked

def box30328_25_gram433 : Tree 12 := .split 2 0xb2a5ba75 0 5 (174567631382846) box30328_25_gram434 box30328_25_gram437
theorem box30328_25_gram433_checked : box30328_25_gram433.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram432_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram433_run box30328_25_gram433_left_eq box30328_25_gram433_right_eq box30328_25_gram434_checked box30328_25_gram437_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
