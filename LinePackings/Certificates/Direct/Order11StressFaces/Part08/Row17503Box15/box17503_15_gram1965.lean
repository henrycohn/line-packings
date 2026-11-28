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
private theorem box17503_15_gram1965_run : box17503_15_gram1964_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1964_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1964_left

private def box17503_15_gram1965_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1964_left 0 0 8 10 (-29194608781758) false).map Grid.toRows)
private def box17503_15_gram1965_left : Option (Grid 11) := box17503_15_gram1965_leftRows.map Grid.ofRows
private theorem box17503_15_gram1965_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1964_left 0 0 8 10 (-29194608781758) false = box17503_15_gram1965_left := by decide +kernel

private def box17503_15_gram1965_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1964_left 0 0 8 10 (-29194608781758) true).map Grid.toRows)
private def box17503_15_gram1965_right : Option (Grid 11) := box17503_15_gram1965_rightRows.map Grid.ofRows
private theorem box17503_15_gram1965_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1964_left 0 0 8 10 (-29194608781758) true = box17503_15_gram1965_right := by decide +kernel

private def box17503_15_gram1966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1965_left.bind (run row17503Orientation.signs 4 0x40a153a884a1a381))).map Grid.toRows)
private def box17503_15_gram1966_run0 : Option (Grid 11) := box17503_15_gram1966_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1966_run0_eq : (box17503_15_gram1965_left.bind (run row17503Orientation.signs 4 0x40a153a884a1a381)) = box17503_15_gram1966_run0 := by decide +kernel

private theorem box17503_15_gram1966_run : box17503_15_gram1965_left.bind (run row17503Orientation.signs 4 0x40a153a884a1a381) = box17503_15_gram1966_run0 :=
  box17503_15_gram1966_run0_eq

private def box17503_15_gram1966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1966_run0 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1966_left : Option (Grid 11) := box17503_15_gram1966_leftRows.map Grid.ofRows
private theorem box17503_15_gram1966_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1966_run0 0 0 1 8 (129488755795221) false = box17503_15_gram1966_left := by decide +kernel

private def box17503_15_gram1966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1966_run0 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1966_right : Option (Grid 11) := box17503_15_gram1966_rightRows.map Grid.ofRows
private theorem box17503_15_gram1966_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1966_run0 0 0 1 8 (129488755795221) true = box17503_15_gram1966_right := by decide +kernel

private def box17503_15_gram1967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1966_left.bind (run row17503Orientation.signs 8 0x213032109084904184a021a0518050a89184518384a1a08140818031))).map Grid.toRows)
private def box17503_15_gram1967_run0 : Option (Grid 11) := box17503_15_gram1967_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1967_run0_eq : (box17503_15_gram1966_left.bind (run row17503Orientation.signs 8 0x213032109084904184a021a0518050a89184518384a1a08140818031)) = box17503_15_gram1967_run0 := by decide +kernel

private def box17503_15_gram1967_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1967_run0.bind (run row17503Orientation.signs 6 0x213032109084904184a021a0))).map Grid.toRows)
private def box17503_15_gram1967_run8 : Option (Grid 11) := box17503_15_gram1967_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1967_run8_eq : (box17503_15_gram1967_run0.bind (run row17503Orientation.signs 6 0x213032109084904184a021a0)) = box17503_15_gram1967_run8 := by decide +kernel

private theorem box17503_15_gram1967_run : box17503_15_gram1966_left.bind (run row17503Orientation.signs 14 0x213032109084904184a021a0518050a89184518384a1a08140818031) = box17503_15_gram1967_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x213032109084904184a021a0518050a89184518384a1a08140818031 box17503_15_gram1967_run0_eq (box17503_15_gram1967_run8_eq)

private def box17503_15_gram1967_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1967_run8 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1967_left : Option (Grid 11) := box17503_15_gram1967_leftRows.map Grid.ofRows
private theorem box17503_15_gram1967_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1967_run8 0 0 1 10 (115145091884018) false = box17503_15_gram1967_left := by decide +kernel

private def box17503_15_gram1967_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1967_run8 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1967_right : Option (Grid 11) := box17503_15_gram1967_rightRows.map Grid.ofRows
private theorem box17503_15_gram1967_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1967_run8 0 0 1 10 (115145091884018) true = box17503_15_gram1967_right := by decide +kernel

private def box17503_15_gram1968_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1967_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381))).map Grid.toRows)
private def box17503_15_gram1968_run0 : Option (Grid 11) := box17503_15_gram1968_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1968_run0_eq : (box17503_15_gram1967_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381)) = box17503_15_gram1968_run0 := by decide +kernel

private theorem box17503_15_gram1968_run : box17503_15_gram1967_left.bind (run row17503Orientation.signs 5 0x87a1873171a887a3a381) = box17503_15_gram1968_run0 :=
  box17503_15_gram1968_run0_eq

def box17503_15_gram1968 : Tree 11 := .close 5 0x87a1873171a887a3a381
private theorem box17503_15_gram1968_checked : box17503_15_gram1968.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1967_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1968_run (by decide +kernel)

private def box17503_15_gram1969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1967_right.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130321051a891a440a1a981a381a04121a0))).map Grid.toRows)
private def box17503_15_gram1969_run0 : Option (Grid 11) := box17503_15_gram1969_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run0_eq : (box17503_15_gram1967_right.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130321051a891a440a1a981a381a04121a0)) = box17503_15_gram1969_run0 := by decide +kernel

private def box17503_15_gram1969_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run0.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130))).map Grid.toRows)
private def box17503_15_gram1969_run8 : Option (Grid 11) := box17503_15_gram1969_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run8_eq : (box17503_15_gram1969_run0.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130)) = box17503_15_gram1969_run8 := by decide +kernel

private def box17503_15_gram1969_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run8.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0))).map Grid.toRows)
private def box17503_15_gram1969_run16 : Option (Grid 11) := box17503_15_gram1969_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run16_eq : (box17503_15_gram1969_run8.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0)) = box17503_15_gram1969_run16 := by decide +kernel

private def box17503_15_gram1969_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run16.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a2859062603293819231))).map Grid.toRows)
private def box17503_15_gram1969_run24 : Option (Grid 11) := box17503_15_gram1969_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run24_eq : (box17503_15_gram1969_run16.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a2859062603293819231)) = box17503_15_gram1969_run24 := by decide +kernel

private def box17503_15_gram1969_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run24.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a49062603290819231))).map Grid.toRows)
private def box17503_15_gram1969_run32 : Option (Grid 11) := box17503_15_gram1969_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run32_eq : (box17503_15_gram1969_run24.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a49062603290819231)) = box17503_15_gram1969_run32 := by decide +kernel

private def box17503_15_gram1969_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run32.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a980))).map Grid.toRows)
private def box17503_15_gram1969_run40 : Option (Grid 11) := box17503_15_gram1969_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run40_eq : (box17503_15_gram1969_run32.bind (run row17503Orientation.signs 8 0x932121309310321091a421939062603293819081923132a0a980)) = box17503_15_gram1969_run40 := by decide +kernel

private def box17503_15_gram1969_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1969_run40.bind (run row17503Orientation.signs 5 0x932121309310321091a4))).map Grid.toRows)
private def box17503_15_gram1969_run48 : Option (Grid 11) := box17503_15_gram1969_run48Rows.map Grid.ofRows
private theorem box17503_15_gram1969_run48_eq : (box17503_15_gram1969_run40.bind (run row17503Orientation.signs 5 0x932121309310321091a4)) = box17503_15_gram1969_run48 := by decide +kernel

private theorem box17503_15_gram1969_run : box17503_15_gram1967_right.bind (run row17503Orientation.signs 53 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130321051a891a440a1a981a381a04121a0) = box17503_15_gram1969_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130321051a891a440a1a981a381a04121a0 box17503_15_gram1969_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130 box17503_15_gram1969_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0 box17503_15_gram1969_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a2859062603293819231 box17503_15_gram1969_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a49062603290819231 box17503_15_gram1969_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x932121309310321091a421939062603293819081923132a0a980 box17503_15_gram1969_run40_eq (box17503_15_gram1969_run48_eq))))))

def box17503_15_gram1969 : Tree 11 := .close 53 0x932121309310321091a421939062603293819081923132a0a98091802130a28591a4906260329081923182a032a0a980a285906260329381923182a032a021303210a285918484a082a0a28582a0a285938182a0a25121a02130321051a891a440a1a981a381a04121a0
private theorem box17503_15_gram1969_checked : box17503_15_gram1969.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1967_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1969_run (by decide +kernel)

def box17503_15_gram1967 : Tree 11 := .split 14 0x213032109084904184a021a0518050a89184518384a1a08140818031 1 10 (115145091884018) box17503_15_gram1968 box17503_15_gram1969
private theorem box17503_15_gram1967_checked : box17503_15_gram1967.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1966_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1967_run box17503_15_gram1967_left_eq box17503_15_gram1967_right_eq box17503_15_gram1968_checked box17503_15_gram1969_checked

private def box17503_15_gram1970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1966_right.bind (run row17503Orientation.signs 6 0x9041918484a0a08140818031))).map Grid.toRows)
private def box17503_15_gram1970_run0 : Option (Grid 11) := box17503_15_gram1970_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1970_run0_eq : (box17503_15_gram1966_right.bind (run row17503Orientation.signs 6 0x9041918484a0a08140818031)) = box17503_15_gram1970_run0 := by decide +kernel

private theorem box17503_15_gram1970_run : box17503_15_gram1966_right.bind (run row17503Orientation.signs 6 0x9041918484a0a08140818031) = box17503_15_gram1970_run0 :=
  box17503_15_gram1970_run0_eq

private def box17503_15_gram1970_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1970_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1970_left : Option (Grid 11) := box17503_15_gram1970_leftRows.map Grid.ofRows
private theorem box17503_15_gram1970_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1970_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1970_left := by decide +kernel

private def box17503_15_gram1970_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1970_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1970_right : Option (Grid 11) := box17503_15_gram1970_rightRows.map Grid.ofRows
private theorem box17503_15_gram1970_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1970_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1970_right := by decide +kernel

private def box17503_15_gram1971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1970_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081))).map Grid.toRows)
private def box17503_15_gram1971_run0 : Option (Grid 11) := box17503_15_gram1971_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1971_run0_eq : (box17503_15_gram1970_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081)) = box17503_15_gram1971_run0 := by decide +kernel

private theorem box17503_15_gram1971_run : box17503_15_gram1970_left.bind (run row17503Orientation.signs 4 0x87a340a1a381a081) = box17503_15_gram1971_run0 :=
  box17503_15_gram1971_run0_eq

private def box17503_15_gram1971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1971_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram1971_left : Option (Grid 11) := box17503_15_gram1971_leftRows.map Grid.ofRows
private theorem box17503_15_gram1971_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1971_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram1971_left := by decide +kernel

private def box17503_15_gram1971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1971_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram1971_right : Option (Grid 11) := box17503_15_gram1971_rightRows.map Grid.ofRows
private theorem box17503_15_gram1971_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1971_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram1971_right := by decide +kernel

private def box17503_15_gram1972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1971_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0a25051a850a8a0879184718387a184a0))).map Grid.toRows)
private def box17503_15_gram1972_run0 : Option (Grid 11) := box17503_15_gram1972_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1972_run0_eq : (box17503_15_gram1971_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0a25051a850a8a0879184718387a184a0)) = box17503_15_gram1972_run0 := by decide +kernel

private def box17503_15_gram1972_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1972_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0))).map Grid.toRows)
private def box17503_15_gram1972_run8 : Option (Grid 11) := box17503_15_gram1972_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1972_run8_eq : (box17503_15_gram1972_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0)) = box17503_15_gram1972_run8 := by decide +kernel

private def box17503_15_gram1972_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1972_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974))).map Grid.toRows)
private def box17503_15_gram1972_run16 : Option (Grid 11) := box17503_15_gram1972_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1972_run16_eq : (box17503_15_gram1972_run8.bind (run row17503Orientation.signs 8 0x93212130321021a99276a28572859184a974)) = box17503_15_gram1972_run16 := by decide +kernel

private def box17503_15_gram1972_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1972_run16.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_15_gram1972_run24 : Option (Grid 11) := box17503_15_gram1972_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1972_run24_eq : (box17503_15_gram1972_run16.bind (run row17503Orientation.signs 1 0x9321)) = box17503_15_gram1972_run24 := by decide +kernel

private theorem box17503_15_gram1972_run : box17503_15_gram1971_left.bind (run row17503Orientation.signs 25 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0a25051a850a8a0879184718387a184a0) = box17503_15_gram1972_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0a25051a850a8a0879184718387a184a0 box17503_15_gram1972_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0 box17503_15_gram1972_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93212130321021a99276a28572859184a974 box17503_15_gram1972_run16_eq (box17503_15_gram1972_run24_eq)))

def box17503_15_gram1972 : Tree 11 := .close 25 0x93212130321021a99276a28572859184a97475a174a1978174819381873184a082a0a25051a850a8a0879184718387a184a0
private theorem box17503_15_gram1972_checked : box17503_15_gram1972.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1971_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1972_run (by decide +kernel)

private def box17503_15_gram1973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1971_right.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a08771837083817387a1918487a384a1a081))).map Grid.toRows)
private def box17503_15_gram1973_run0 : Option (Grid 11) := box17503_15_gram1973_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1973_run0_eq : (box17503_15_gram1971_right.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a08771837083817387a1918487a384a1a081)) = box17503_15_gram1973_run0 := by decide +kernel

private def box17503_15_gram1973_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1973_run0.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a087))).map Grid.toRows)
private def box17503_15_gram1973_run8 : Option (Grid 11) := box17503_15_gram1973_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1973_run8_eq : (box17503_15_gram1973_run0.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a087)) = box17503_15_gram1973_run8 := by decide +kernel

private def box17503_15_gram1973_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1973_run8.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a0))).map Grid.toRows)
private def box17503_15_gram1973_run16 : Option (Grid 11) := box17503_15_gram1973_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1973_run16_eq : (box17503_15_gram1973_run8.bind (run row17503Orientation.signs 8 0x92767285924375a1978193814381873184a082a042a0)) = box17503_15_gram1973_run16 := by decide +kernel

private def box17503_15_gram1973_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1973_run16.bind (run row17503Orientation.signs 3 0x927672859243))).map Grid.toRows)
private def box17503_15_gram1973_run24 : Option (Grid 11) := box17503_15_gram1973_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1973_run24_eq : (box17503_15_gram1973_run16.bind (run row17503Orientation.signs 3 0x927672859243)) = box17503_15_gram1973_run24 := by decide +kernel

private theorem box17503_15_gram1973_run : box17503_15_gram1971_right.bind (run row17503Orientation.signs 27 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a08771837083817387a1918487a384a1a081) = box17503_15_gram1973_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a08771837083817387a1918487a384a1a081 box17503_15_gram1973_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a087 box17503_15_gram1973_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x92767285924375a1978193814381873184a082a042a0 box17503_15_gram1973_run16_eq (box17503_15_gram1973_run24_eq)))

def box17503_15_gram1973 : Tree 11 := .close 27 0x92767285924375a1978193814381873184a082a042a032a0a3803270a250723051a850a8a08771837083817387a1918487a384a1a081
private theorem box17503_15_gram1973_checked : box17503_15_gram1973.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1971_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1973_run (by decide +kernel)

def box17503_15_gram1971 : Tree 11 := .split 4 0x87a340a1a381a081 8 10 (-41473249224938) box17503_15_gram1972 box17503_15_gram1973
private theorem box17503_15_gram1971_checked : box17503_15_gram1971.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1970_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1971_run box17503_15_gram1971_left_eq box17503_15_gram1971_right_eq box17503_15_gram1972_checked box17503_15_gram1973_checked

private def box17503_15_gram1974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1970_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_15_gram1974_run0 : Option (Grid 11) := box17503_15_gram1974_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1974_run0_eq : (box17503_15_gram1970_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_15_gram1974_run0 := by decide +kernel

private theorem box17503_15_gram1974_run : box17503_15_gram1970_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_15_gram1974_run0 :=
  box17503_15_gram1974_run0_eq

private def box17503_15_gram1974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1974_run0 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram1974_left : Option (Grid 11) := box17503_15_gram1974_leftRows.map Grid.ofRows
private theorem box17503_15_gram1974_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1974_run0 0 0 8 10 (-41473249224938) false = box17503_15_gram1974_left := by decide +kernel

private def box17503_15_gram1974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1974_run0 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram1974_right : Option (Grid 11) := box17503_15_gram1974_rightRows.map Grid.ofRows
private theorem box17503_15_gram1974_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1974_run0 0 0 8 10 (-41473249224938) true = box17503_15_gram1974_right := by decide +kernel

private def box17503_15_gram1975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1974_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408182a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_15_gram1975_run0 : Option (Grid 11) := box17503_15_gram1975_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1975_run0_eq : (box17503_15_gram1974_left.bind (run row17503Orientation.signs 8 0xa28584a082a0a285408182a0a28582a0a25151a8)) = box17503_15_gram1975_run0 := by decide +kernel

private def box17503_15_gram1975_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1975_run0.bind (run row17503Orientation.signs 2 0xa28584a0))).map Grid.toRows)
private def box17503_15_gram1975_run8 : Option (Grid 11) := box17503_15_gram1975_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1975_run8_eq : (box17503_15_gram1975_run0.bind (run row17503Orientation.signs 2 0xa28584a0)) = box17503_15_gram1975_run8 := by decide +kernel

private theorem box17503_15_gram1975_run : box17503_15_gram1974_left.bind (run row17503Orientation.signs 10 0xa28584a082a0a285408182a0a28582a0a25151a8) = box17503_15_gram1975_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28584a082a0a285408182a0a28582a0a25151a8 box17503_15_gram1975_run0_eq (box17503_15_gram1975_run8_eq)

private def box17503_15_gram1975_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1975_run8 0 0 1 8 (141423225660397) false).map Grid.toRows)
private def box17503_15_gram1975_left : Option (Grid 11) := box17503_15_gram1975_leftRows.map Grid.ofRows
private theorem box17503_15_gram1975_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1975_run8 0 0 1 8 (141423225660397) false = box17503_15_gram1975_left := by decide +kernel

private def box17503_15_gram1975_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1975_run8 0 0 1 8 (141423225660397) true).map Grid.toRows)
private def box17503_15_gram1975_right : Option (Grid 11) := box17503_15_gram1975_rightRows.map Grid.ofRows
private theorem box17503_15_gram1975_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1975_run8 0 0 1 8 (141423225660397) true = box17503_15_gram1975_right := by decide +kernel

private def box17503_15_gram1976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1975_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a384a1a3819381a08140818731803182a0))).map Grid.toRows)
private def box17503_15_gram1976_run0 : Option (Grid 11) := box17503_15_gram1976_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1976_run0_eq : (box17503_15_gram1975_left.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a384a1a3819381a08140818731803182a0)) = box17503_15_gram1976_run0 := by decide +kernel

private def box17503_15_gram1976_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1976_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a3))).map Grid.toRows)
private def box17503_15_gram1976_run8 : Option (Grid 11) := box17503_15_gram1976_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1976_run8_eq : (box17503_15_gram1976_run0.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a3)) = box17503_15_gram1976_run8 := by decide +kernel

private def box17503_15_gram1976_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1976_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a0))).map Grid.toRows)
private def box17503_15_gram1976_run16 : Option (Grid 11) := box17503_15_gram1976_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1976_run16_eq : (box17503_15_gram1976_run8.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a0)) = box17503_15_gram1976_run16 := by decide +kernel

private def box17503_15_gram1976_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1976_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a1))).map Grid.toRows)
private def box17503_15_gram1976_run24 : Option (Grid 11) := box17503_15_gram1976_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1976_run24_eq : (box17503_15_gram1976_run16.bind (run row17503Orientation.signs 8 0x429882a742a772969276a2857285924387a175a174a1)) = box17503_15_gram1976_run24 := by decide +kernel

private def box17503_15_gram1976_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1976_run24.bind (run row17503Orientation.signs 3 0x429882a742a7))).map Grid.toRows)
private def box17503_15_gram1976_run32 : Option (Grid 11) := box17503_15_gram1976_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1976_run32_eq : (box17503_15_gram1976_run24.bind (run row17503Orientation.signs 3 0x429882a742a7)) = box17503_15_gram1976_run32 := by decide +kernel

private theorem box17503_15_gram1976_run : box17503_15_gram1975_left.bind (run row17503Orientation.signs 35 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a384a1a3819381a08140818731803182a0) = box17503_15_gram1976_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a384a1a3819381a08140818731803182a0 box17503_15_gram1976_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a3 box17503_15_gram1976_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a0 box17503_15_gram1976_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x429882a742a772969276a2857285924387a175a174a1 box17503_15_gram1976_run24_eq (box17503_15_gram1976_run32_eq))))

def box17503_15_gram1976 : Tree 11 := .close 35 0x429882a742a772969276a2857285924387a175a174a197817481938143818731923184a082a042a032a075a871a851a8a285918487a384a1a3819381a08140818731803182a0
private theorem box17503_15_gram1976_checked : box17503_15_gram1976.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1975_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1976_run (by decide +kernel)

private def box17503_15_gram1977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1975_right.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285918487a384a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_15_gram1977_run0 : Option (Grid 11) := box17503_15_gram1977_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1977_run0_eq : (box17503_15_gram1975_right.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285918487a384a1a381a0814081803182a0)) = box17503_15_gram1977_run0 := by decide +kernel

private def box17503_15_gram1977_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1977_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285))).map Grid.toRows)
private def box17503_15_gram1977_run8 : Option (Grid 11) := box17503_15_gram1977_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1977_run8_eq : (box17503_15_gram1977_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285)) = box17503_15_gram1977_run8 := by decide +kernel

private def box17503_15_gram1977_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1977_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1))).map Grid.toRows)
private def box17503_15_gram1977_run16 : Option (Grid 11) := box17503_15_gram1977_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1977_run16_eq : (box17503_15_gram1977_run8.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1)) = box17503_15_gram1977_run16 := by decide +kernel

private def box17503_15_gram1977_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1977_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a0))).map Grid.toRows)
private def box17503_15_gram1977_run24 : Option (Grid 11) := box17503_15_gram1977_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1977_run24_eq : (box17503_15_gram1977_run16.bind (run row17503Orientation.signs 8 0x21a772969276a28521a442939243978182a042a0)) = box17503_15_gram1977_run24 := by decide +kernel

private def box17503_15_gram1977_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1977_run24.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_15_gram1977_run32 : Option (Grid 11) := box17503_15_gram1977_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1977_run32_eq : (box17503_15_gram1977_run24.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_15_gram1977_run32 := by decide +kernel

private theorem box17503_15_gram1977_run : box17503_15_gram1975_right.bind (run row17503Orientation.signs 34 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285918487a384a1a381a0814081803182a0) = box17503_15_gram1977_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285918487a384a1a381a0814081803182a0 box17503_15_gram1977_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285 box17503_15_gram1977_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1 box17503_15_gram1977_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x21a772969276a28521a442939243978182a042a0 box17503_15_gram1977_run24_eq (box17503_15_gram1977_run32_eq))))

def box17503_15_gram1977 : Tree 11 := .close 34 0x21a772969276a28521a442939243978182a042a021a0324072a84298a087a28587a192a1a98193814381408184a082a042a0a285918487a384a1a381a0814081803182a0
private theorem box17503_15_gram1977_checked : box17503_15_gram1977.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1975_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1977_run (by decide +kernel)

def box17503_15_gram1975 : Tree 11 := .split 10 0xa28584a082a0a285408182a0a28582a0a25151a8 1 8 (141423225660397) box17503_15_gram1976 box17503_15_gram1977
private theorem box17503_15_gram1975_checked : box17503_15_gram1975.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1974_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1975_run box17503_15_gram1975_left_eq box17503_15_gram1975_right_eq box17503_15_gram1976_checked box17503_15_gram1977_checked

private def box17503_15_gram1978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1974_right.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a14381a25184a051a887a340a1a381a081))).map Grid.toRows)
private def box17503_15_gram1978_run0 : Option (Grid 11) := box17503_15_gram1978_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1978_run0_eq : (box17503_15_gram1974_right.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a14381a25184a051a887a340a1a381a081)) = box17503_15_gram1978_run0 := by decide +kernel

private def box17503_15_gram1978_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1978_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a1))).map Grid.toRows)
private def box17503_15_gram1978_run8 : Option (Grid 11) := box17503_15_gram1978_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1978_run8_eq : (box17503_15_gram1978_run0.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a1)) = box17503_15_gram1978_run8 := by decide +kernel

private def box17503_15_gram1978_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1978_run8.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781))).map Grid.toRows)
private def box17503_15_gram1978_run16 : Option (Grid 11) := box17503_15_gram1978_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1978_run16_eq : (box17503_15_gram1978_run8.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781)) = box17503_15_gram1978_run16 := by decide +kernel

private def box17503_15_gram1978_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1978_run16.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0))).map Grid.toRows)
private def box17503_15_gram1978_run24 : Option (Grid 11) := box17503_15_gram1978_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1978_run24_eq : (box17503_15_gram1978_run16.bind (run row17503Orientation.signs 8 0x80949052923184a021a0324042989276a2859285728575a182a042a0)) = box17503_15_gram1978_run24 := by decide +kernel

private def box17503_15_gram1978_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1978_run24.bind (run row17503Orientation.signs 6 0x80949052923184a021a03240))).map Grid.toRows)
private def box17503_15_gram1978_run32 : Option (Grid 11) := box17503_15_gram1978_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1978_run32_eq : (box17503_15_gram1978_run24.bind (run row17503Orientation.signs 6 0x80949052923184a021a03240)) = box17503_15_gram1978_run32 := by decide +kernel

private theorem box17503_15_gram1978_run : box17503_15_gram1974_right.bind (run row17503Orientation.signs 38 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a14381a25184a051a887a340a1a381a081) = box17503_15_gram1978_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a14381a25184a051a887a340a1a381a081 box17503_15_gram1978_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a1 box17503_15_gram1978_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781 box17503_15_gram1978_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80949052923184a021a0324042989276a2859285728575a182a042a0 box17503_15_gram1978_run24_eq (box17503_15_gram1978_run32_eq))))

def box17503_15_gram1978 : Tree 11 := .close 38 0x80949052923184a021a0324042989276a2859285728575a182a042a0958075a850a8a2859184908440a19781938184a082a0a08791847183708387a14381a25184a051a887a340a1a381a081
private theorem box17503_15_gram1978_checked : box17503_15_gram1978.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1974_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1978_run (by decide +kernel)

def box17503_15_gram1974 : Tree 11 := .split 2 0x51a4a041 8 10 (-41473249224938) box17503_15_gram1975 box17503_15_gram1978
private theorem box17503_15_gram1974_checked : box17503_15_gram1974.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1970_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1974_run box17503_15_gram1974_left_eq box17503_15_gram1974_right_eq box17503_15_gram1975_checked box17503_15_gram1978_checked

def box17503_15_gram1970 : Tree 11 := .split 6 0x9041918484a0a08140818031 1 10 (115145091884018) box17503_15_gram1971 box17503_15_gram1974
private theorem box17503_15_gram1970_checked : box17503_15_gram1970.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1966_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1970_run box17503_15_gram1970_left_eq box17503_15_gram1970_right_eq box17503_15_gram1971_checked box17503_15_gram1974_checked

def box17503_15_gram1966 : Tree 11 := .split 4 0x40a153a884a1a381 1 8 (129488755795221) box17503_15_gram1967 box17503_15_gram1970
private theorem box17503_15_gram1966_checked : box17503_15_gram1966.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1965_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1966_run box17503_15_gram1966_left_eq box17503_15_gram1966_right_eq box17503_15_gram1967_checked box17503_15_gram1970_checked

private theorem box17503_15_gram1979_run : box17503_15_gram1965_right.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1965_right :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1965_right

private def box17503_15_gram1979_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1965_right 0 0 1 8 (129488755795221) false).map Grid.toRows)
private def box17503_15_gram1979_left : Option (Grid 11) := box17503_15_gram1979_leftRows.map Grid.ofRows
private theorem box17503_15_gram1979_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1965_right 0 0 1 8 (129488755795221) false = box17503_15_gram1979_left := by decide +kernel

private def box17503_15_gram1979_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1965_right 0 0 1 8 (129488755795221) true).map Grid.toRows)
private def box17503_15_gram1979_right : Option (Grid 11) := box17503_15_gram1979_rightRows.map Grid.ofRows
private theorem box17503_15_gram1979_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1965_right 0 0 1 8 (129488755795221) true = box17503_15_gram1979_right := by decide +kernel

private def box17503_15_gram1980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1979_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731))).map Grid.toRows)
private def box17503_15_gram1980_run0 : Option (Grid 11) := box17503_15_gram1980_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1980_run0_eq : (box17503_15_gram1979_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731)) = box17503_15_gram1980_run0 := by decide +kernel

private theorem box17503_15_gram1980_run : box17503_15_gram1979_left.bind (run row17503Orientation.signs 4 0xa87387a1a3818731) = box17503_15_gram1980_run0 :=
  box17503_15_gram1980_run0_eq

def box17503_15_gram1980 : Tree 11 := .close 4 0xa87387a1a3818731
private theorem box17503_15_gram1980_checked : box17503_15_gram1980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1979_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1980_run (by decide +kernel)

private def box17503_15_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1979_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram1981_run0 : Option (Grid 11) := box17503_15_gram1981_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1981_run0_eq : (box17503_15_gram1979_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram1981_run0 := by decide +kernel

private theorem box17503_15_gram1981_run : box17503_15_gram1979_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram1981_run0 :=
  box17503_15_gram1981_run0_eq

private def box17503_15_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1981_run0 0 0 1 10 (115145091884018) false).map Grid.toRows)
private def box17503_15_gram1981_left : Option (Grid 11) := box17503_15_gram1981_leftRows.map Grid.ofRows
private theorem box17503_15_gram1981_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1981_run0 0 0 1 10 (115145091884018) false = box17503_15_gram1981_left := by decide +kernel

private def box17503_15_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1981_run0 0 0 1 10 (115145091884018) true).map Grid.toRows)
private def box17503_15_gram1981_right : Option (Grid 11) := box17503_15_gram1981_rightRows.map Grid.ofRows
private theorem box17503_15_gram1981_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1981_run0 0 0 1 10 (115145091884018) true = box17503_15_gram1981_right := by decide +kernel

private def box17503_15_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1981_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_15_gram1982_run0 : Option (Grid 11) := box17503_15_gram1982_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1982_run0_eq : (box17503_15_gram1981_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_15_gram1982_run0 := by decide +kernel

private theorem box17503_15_gram1982_run : box17503_15_gram1981_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_15_gram1982_run0 :=
  box17503_15_gram1982_run0_eq

def box17503_15_gram1982 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_15_gram1982_checked : box17503_15_gram1982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1981_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1982_run (by decide +kernel)

private def box17503_15_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1981_right.bind (run row17503Orientation.signs 8 0x21303210938121303210918484a021a040a1a041))).map Grid.toRows)
private def box17503_15_gram1983_run0 : Option (Grid 11) := box17503_15_gram1983_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1983_run0_eq : (box17503_15_gram1981_right.bind (run row17503Orientation.signs 8 0x21303210938121303210918484a021a040a1a041)) = box17503_15_gram1983_run0 := by decide +kernel

private def box17503_15_gram1983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1983_run0.bind (run row17503Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17503_15_gram1983_run8 : Option (Grid 11) := box17503_15_gram1983_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1983_run8_eq : (box17503_15_gram1983_run0.bind (run row17503Orientation.signs 2 0x21303210)) = box17503_15_gram1983_run8 := by decide +kernel

private theorem box17503_15_gram1983_run : box17503_15_gram1981_right.bind (run row17503Orientation.signs 10 0x21303210938121303210918484a021a040a1a041) = box17503_15_gram1983_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x21303210938121303210918484a021a040a1a041 box17503_15_gram1983_run0_eq (box17503_15_gram1983_run8_eq)

private def box17503_15_gram1983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1983_run8 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram1983_left : Option (Grid 11) := box17503_15_gram1983_leftRows.map Grid.ofRows
private theorem box17503_15_gram1983_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1983_run8 0 0 8 10 (-16915968338578) false = box17503_15_gram1983_left := by decide +kernel

private def box17503_15_gram1983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1983_run8 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram1983_right : Option (Grid 11) := box17503_15_gram1983_rightRows.map Grid.ofRows
private theorem box17503_15_gram1983_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1983_run8 0 0 8 10 (-16915968338578) true = box17503_15_gram1983_right := by decide +kernel

private def box17503_15_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1983_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a072302130321070a8a087718387a121a0a28587a3a381))).map Grid.toRows)
private def box17503_15_gram1984_run0 : Option (Grid 11) := box17503_15_gram1984_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1984_run0_eq : (box17503_15_gram1983_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a072302130321070a8a087718387a121a0a28587a3a381)) = box17503_15_gram1984_run0 := by decide +kernel

private def box17503_15_gram1984_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1984_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a0723021303210))).map Grid.toRows)
private def box17503_15_gram1984_run8 : Option (Grid 11) := box17503_15_gram1984_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1984_run8_eq : (box17503_15_gram1984_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927691849781923184a0723021303210)) = box17503_15_gram1984_run8 := by decide +kernel

private def box17503_15_gram1984_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1984_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296))).map Grid.toRows)
private def box17503_15_gram1984_run16 : Option (Grid 11) := box17503_15_gram1984_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1984_run16_eq : (box17503_15_gram1984_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296)) = box17503_15_gram1984_run16 := by decide +kernel

private theorem box17503_15_gram1984_run : box17503_15_gram1983_left.bind (run row17503Orientation.signs 21 0x93212130321021977296927691849781923184a072302130321070a8a087718387a121a0a28587a3a381) = box17503_15_gram1984_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93212130321021977296927691849781923184a072302130321070a8a087718387a121a0a28587a3a381 box17503_15_gram1984_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021977296927691849781923184a0723021303210 box17503_15_gram1984_run8_eq (box17503_15_gram1984_run16_eq))

def box17503_15_gram1984 : Tree 11 := .close 21 0x93212130321021977296927691849781923184a072302130321070a8a087718387a121a0a28587a3a381
private theorem box17503_15_gram1984_checked : box17503_15_gram1984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1983_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1984_run (by decide +kernel)

private def box17503_15_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1983_right.bind (run row17503Orientation.signs 8 0x97629781923172302130321072969783918371837083817387a19381923121a0a28591a487a3a981a381a081))).map Grid.toRows)
private def box17503_15_gram1985_run0 : Option (Grid 11) := box17503_15_gram1985_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1985_run0_eq : (box17503_15_gram1983_right.bind (run row17503Orientation.signs 8 0x97629781923172302130321072969783918371837083817387a19381923121a0a28591a487a3a981a381a081)) = box17503_15_gram1985_run0 := by decide +kernel

private def box17503_15_gram1985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1985_run0.bind (run row17503Orientation.signs 8 0x97629781923172302130321072969783918371837083817387a19381))).map Grid.toRows)
private def box17503_15_gram1985_run8 : Option (Grid 11) := box17503_15_gram1985_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1985_run8_eq : (box17503_15_gram1985_run0.bind (run row17503Orientation.signs 8 0x97629781923172302130321072969783918371837083817387a19381)) = box17503_15_gram1985_run8 := by decide +kernel

private def box17503_15_gram1985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1985_run8.bind (run row17503Orientation.signs 6 0x976297819231723021303210))).map Grid.toRows)
private def box17503_15_gram1985_run16 : Option (Grid 11) := box17503_15_gram1985_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1985_run16_eq : (box17503_15_gram1985_run8.bind (run row17503Orientation.signs 6 0x976297819231723021303210)) = box17503_15_gram1985_run16 := by decide +kernel

private theorem box17503_15_gram1985_run : box17503_15_gram1983_right.bind (run row17503Orientation.signs 22 0x97629781923172302130321072969783918371837083817387a19381923121a0a28591a487a3a981a381a081) = box17503_15_gram1985_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x97629781923172302130321072969783918371837083817387a19381923121a0a28591a487a3a981a381a081 box17503_15_gram1985_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x97629781923172302130321072969783918371837083817387a19381 box17503_15_gram1985_run8_eq (box17503_15_gram1985_run16_eq))

def box17503_15_gram1985 : Tree 11 := .close 22 0x97629781923172302130321072969783918371837083817387a19381923121a0a28591a487a3a981a381a081
private theorem box17503_15_gram1985_checked : box17503_15_gram1985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1983_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1985_run (by decide +kernel)

def box17503_15_gram1983 : Tree 11 := .split 10 0x21303210938121303210918484a021a040a1a041 8 10 (-16915968338578) box17503_15_gram1984 box17503_15_gram1985
private theorem box17503_15_gram1983_checked : box17503_15_gram1983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1981_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1983_run box17503_15_gram1983_left_eq box17503_15_gram1983_right_eq box17503_15_gram1984_checked box17503_15_gram1985_checked

def box17503_15_gram1981 : Tree 11 := .split 1 0xa081 1 10 (115145091884018) box17503_15_gram1982 box17503_15_gram1983
private theorem box17503_15_gram1981_checked : box17503_15_gram1981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1979_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1981_run box17503_15_gram1981_left_eq box17503_15_gram1981_right_eq box17503_15_gram1982_checked box17503_15_gram1983_checked

def box17503_15_gram1979 : Tree 11 := .split 0 0x0 1 8 (129488755795221) box17503_15_gram1980 box17503_15_gram1981
private theorem box17503_15_gram1979_checked : box17503_15_gram1979.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1965_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1979_run box17503_15_gram1979_left_eq box17503_15_gram1979_right_eq box17503_15_gram1980_checked box17503_15_gram1981_checked

def box17503_15_gram1965 : Tree 11 := .split 0 0x0 8 10 (-29194608781758) box17503_15_gram1966 box17503_15_gram1979
theorem box17503_15_gram1965_checked : box17503_15_gram1965.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1964_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1965_run box17503_15_gram1965_left_eq box17503_15_gram1965_right_eq box17503_15_gram1966_checked box17503_15_gram1979_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
