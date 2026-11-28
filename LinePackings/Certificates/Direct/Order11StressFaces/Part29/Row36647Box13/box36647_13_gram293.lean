module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram292_left.bind (run row36647Orientation.signs 4 0x9864a49686946194))).map Grid.toRows)
private def box36647_13_gram293_run0 : Option (Grid 11) := box36647_13_gram293_run0Rows.map Grid.ofRows
private theorem box36647_13_gram293_run0_eq : (box36647_13_gram292_left.bind (run row36647Orientation.signs 4 0x9864a49686946194)) = box36647_13_gram293_run0 := by decide +kernel

private theorem box36647_13_gram293_run : box36647_13_gram292_left.bind (run row36647Orientation.signs 4 0x9864a49686946194) = box36647_13_gram293_run0 :=
  box36647_13_gram293_run0_eq

private def box36647_13_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram293_run0 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram293_left : Option (Grid 11) := box36647_13_gram293_leftRows.map Grid.ofRows
private theorem box36647_13_gram293_left_eq : splitChild? row36647Orientation.signs box36647_13_gram293_run0 0 0 5 6 (125969007956762) false = box36647_13_gram293_left := by decide +kernel

private def box36647_13_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram293_run0 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram293_right : Option (Grid 11) := box36647_13_gram293_rightRows.map Grid.ofRows
private theorem box36647_13_gram293_right_eq : splitChild? row36647Orientation.signs box36647_13_gram293_run0 0 0 5 6 (125969007956762) true = box36647_13_gram293_right := by decide +kernel

private def box36647_13_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram293_left.bind (run row36647Orientation.signs 5 0x86a443a821a6a465a265))).map Grid.toRows)
private def box36647_13_gram294_run0 : Option (Grid 11) := box36647_13_gram294_run0Rows.map Grid.ofRows
private theorem box36647_13_gram294_run0_eq : (box36647_13_gram293_left.bind (run row36647Orientation.signs 5 0x86a443a821a6a465a265)) = box36647_13_gram294_run0 := by decide +kernel

private theorem box36647_13_gram294_run : box36647_13_gram293_left.bind (run row36647Orientation.signs 5 0x86a443a821a6a465a265) = box36647_13_gram294_run0 :=
  box36647_13_gram294_run0_eq

private def box36647_13_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram294_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram294_left : Option (Grid 11) := box36647_13_gram294_leftRows.map Grid.ofRows
private theorem box36647_13_gram294_left_eq : splitChild? row36647Orientation.signs box36647_13_gram294_run0 0 0 4 5 (14568752610477) false = box36647_13_gram294_left := by decide +kernel

private def box36647_13_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram294_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram294_right : Option (Grid 11) := box36647_13_gram294_rightRows.map Grid.ofRows
private theorem box36647_13_gram294_right_eq : splitChild? row36647Orientation.signs box36647_13_gram294_run0 0 0 4 5 (14568752610477) true = box36647_13_gram294_right := by decide +kernel

private def box36647_13_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram294_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654915485a660525041))).map Grid.toRows)
private def box36647_13_gram295_run0 : Option (Grid 11) := box36647_13_gram295_run0Rows.map Grid.ofRows
private theorem box36647_13_gram295_run0_eq : (box36647_13_gram294_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a68654915485a660525041)) = box36647_13_gram295_run0 := by decide +kernel

private def box36647_13_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram295_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_13_gram295_run8 : Option (Grid 11) := box36647_13_gram295_run8Rows.map Grid.ofRows
private theorem box36647_13_gram295_run8_eq : (box36647_13_gram295_run0.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_13_gram295_run8 := by decide +kernel

private theorem box36647_13_gram295_run : box36647_13_gram294_left.bind (run row36647Orientation.signs 12 0x85a6865485a6865485a6865485a68654915485a660525041) = box36647_13_gram295_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a6865485a68654915485a660525041 box36647_13_gram295_run0_eq (box36647_13_gram295_run8_eq)

private def box36647_13_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram295_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram295_left : Option (Grid 11) := box36647_13_gram295_leftRows.map Grid.ofRows
private theorem box36647_13_gram295_left_eq : splitChild? row36647Orientation.signs box36647_13_gram295_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram295_left := by decide +kernel

private def box36647_13_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram295_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram295_right : Option (Grid 11) := box36647_13_gram295_rightRows.map Grid.ofRows
private theorem box36647_13_gram295_right_eq : splitChild? row36647Orientation.signs box36647_13_gram295_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram295_right := by decide +kernel

private def box36647_13_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram295_left.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a642a6a465216586946194956486546154))).map Grid.toRows)
private def box36647_13_gram296_run0 : Option (Grid 11) := box36647_13_gram296_run0Rows.map Grid.ofRows
private theorem box36647_13_gram296_run0_eq : (box36647_13_gram295_left.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a642a6a465216586946194956486546154)) = box36647_13_gram296_run0 := by decide +kernel

private def box36647_13_gram296_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram296_run0.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a6))).map Grid.toRows)
private def box36647_13_gram296_run8 : Option (Grid 11) := box36647_13_gram296_run8Rows.map Grid.ofRows
private theorem box36647_13_gram296_run8_eq : (box36647_13_gram296_run0.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a6)) = box36647_13_gram296_run8 := by decide +kernel

private def box36647_13_gram296_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram296_run8.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a680658194))).map Grid.toRows)
private def box36647_13_gram296_run16 : Option (Grid 11) := box36647_13_gram296_run16Rows.map Grid.ofRows
private theorem box36647_13_gram296_run16_eq : (box36647_13_gram296_run8.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a680658194)) = box36647_13_gram296_run16 := by decide +kernel

private def box36647_13_gram296_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram296_run16.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065))).map Grid.toRows)
private def box36647_13_gram296_run24 : Option (Grid 11) := box36647_13_gram296_run24Rows.map Grid.ofRows
private theorem box36647_13_gram296_run24_eq : (box36647_13_gram296_run16.bind (run row36647Orientation.signs 8 0x865465828652823086543254438280618210539785a642a69586a48681658065)) = box36647_13_gram296_run24 := by decide +kernel

private def box36647_13_gram296_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram296_run24.bind (run row36647Orientation.signs 8 0x86546582865282308654325443828061))).map Grid.toRows)
private def box36647_13_gram296_run32 : Option (Grid 11) := box36647_13_gram296_run32Rows.map Grid.ofRows
private theorem box36647_13_gram296_run32_eq : (box36647_13_gram296_run24.bind (run row36647Orientation.signs 8 0x86546582865282308654325443828061)) = box36647_13_gram296_run32 := by decide +kernel

private theorem box36647_13_gram296_run : box36647_13_gram295_left.bind (run row36647Orientation.signs 40 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a642a6a465216586946194956486546154) = box36647_13_gram296_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a642a6a465216586946194956486546154 box36647_13_gram296_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a6 box36647_13_gram296_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a680658194 box36647_13_gram296_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x865465828652823086543254438280618210539785a642a69586a48681658065 box36647_13_gram296_run24_eq (box36647_13_gram296_run32_eq))))

def box36647_13_gram296 : Tree 11 := .close 40 0x865465828652823086543254438280618210539785a642a69586a48681658065865482549382821085a681a68065819498648564865492548254915485a682a642a6a465216586946194956486546154
private theorem box36647_13_gram296_checked : box36647_13_gram296.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram295_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram296_run (by decide +kernel)

private def box36647_13_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram295_right.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a642a64265216561949564856486546154))).map Grid.toRows)
private def box36647_13_gram297_run0 : Option (Grid 11) := box36647_13_gram297_run0Rows.map Grid.ofRows
private theorem box36647_13_gram297_run0_eq : (box36647_13_gram295_right.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a642a64265216561949564856486546154)) = box36647_13_gram297_run0 := by decide +kernel

private def box36647_13_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram297_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a6))).map Grid.toRows)
private def box36647_13_gram297_run8 : Option (Grid 11) := box36647_13_gram297_run8Rows.map Grid.ofRows
private theorem box36647_13_gram297_run8_eq : (box36647_13_gram297_run0.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a6)) = box36647_13_gram297_run8 := by decide +kernel

private def box36647_13_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram297_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065))).map Grid.toRows)
private def box36647_13_gram297_run16 : Option (Grid 11) := box36647_13_gram297_run16Rows.map Grid.ofRows
private theorem box36647_13_gram297_run16_eq : (box36647_13_gram297_run8.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065)) = box36647_13_gram297_run16 := by decide +kernel

private def box36647_13_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram297_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a6938543858165986486545397))).map Grid.toRows)
private def box36647_13_gram297_run24 : Option (Grid 11) := box36647_13_gram297_run24Rows.map Grid.ofRows
private theorem box36647_13_gram297_run24_eq : (box36647_13_gram297_run16.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270539785a6938543858165986486545397)) = box36647_13_gram297_run24 := by decide +kernel

private def box36647_13_gram297_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram297_run24.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270))).map Grid.toRows)
private def box36647_13_gram297_run32 : Option (Grid 11) := box36647_13_gram297_run32Rows.map Grid.ofRows
private theorem box36647_13_gram297_run32_eq : (box36647_13_gram297_run24.bind (run row36647Orientation.signs 8 0xa8628652823085a686548254325480613270)) = box36647_13_gram297_run32 := by decide +kernel

private def box36647_13_gram297_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram297_run32.bind (run row36647Orientation.signs 1 0xa862))).map Grid.toRows)
private def box36647_13_gram297_run40 : Option (Grid 11) := box36647_13_gram297_run40Rows.map Grid.ofRows
private theorem box36647_13_gram297_run40_eq : (box36647_13_gram297_run32.bind (run row36647Orientation.signs 1 0xa862)) = box36647_13_gram297_run40 := by decide +kernel

private theorem box36647_13_gram297_run : box36647_13_gram295_right.bind (run row36647Orientation.signs 41 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a642a64265216561949564856486546154) = box36647_13_gram297_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a642a64265216561949564856486546154 box36647_13_gram297_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a6 box36647_13_gram297_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065 box36647_13_gram297_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa8628652823085a686548254325480613270539785a6938543858165986486545397 box36647_13_gram297_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa8628652823085a686548254325480613270 box36647_13_gram297_run32_eq (box36647_13_gram297_run40_eq)))))

def box36647_13_gram297 : Tree 11 := .close 41 0xa8628652823085a686548254325480613270539785a693854385816598648654539785a686549382821085a682a681658065819498648654925491547054506185a642a64265216561949564856486546154
private theorem box36647_13_gram297_checked : box36647_13_gram297.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram295_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram297_run (by decide +kernel)

def box36647_13_gram295 : Tree 11 := .split 12 0x85a6865485a6865485a6865485a68654915485a660525041 4 6 (-187858038704700) box36647_13_gram296 box36647_13_gram297
private theorem box36647_13_gram295_checked : box36647_13_gram295.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram294_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram295_run box36647_13_gram295_left_eq box36647_13_gram295_right_eq box36647_13_gram296_checked box36647_13_gram297_checked

private def box36647_13_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram294_right.bind (run row36647Orientation.signs 3 0x915495644251))).map Grid.toRows)
private def box36647_13_gram298_run0 : Option (Grid 11) := box36647_13_gram298_run0Rows.map Grid.ofRows
private theorem box36647_13_gram298_run0_eq : (box36647_13_gram294_right.bind (run row36647Orientation.signs 3 0x915495644251)) = box36647_13_gram298_run0 := by decide +kernel

private theorem box36647_13_gram298_run : box36647_13_gram294_right.bind (run row36647Orientation.signs 3 0x915495644251) = box36647_13_gram298_run0 :=
  box36647_13_gram298_run0_eq

private def box36647_13_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram298_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram298_left : Option (Grid 11) := box36647_13_gram298_leftRows.map Grid.ofRows
private theorem box36647_13_gram298_left_eq : splitChild? row36647Orientation.signs box36647_13_gram298_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram298_left := by decide +kernel

private def box36647_13_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram298_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram298_right : Option (Grid 11) := box36647_13_gram298_rightRows.map Grid.ofRows
private theorem box36647_13_gram298_right_eq : splitChild? row36647Orientation.signs box36647_13_gram298_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram298_right := by decide +kernel

private def box36647_13_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram298_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6216581948564865492549154615485a642a6a465869461949564))).map Grid.toRows)
private def box36647_13_gram299_run0 : Option (Grid 11) := box36647_13_gram299_run0Rows.map Grid.ofRows
private theorem box36647_13_gram299_run0_eq : (box36647_13_gram298_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6216581948564865492549154615485a642a6a465869461949564)) = box36647_13_gram299_run0 := by decide +kernel

private def box36647_13_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram299_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a621658194856486549254))).map Grid.toRows)
private def box36647_13_gram299_run8 : Option (Grid 11) := box36647_13_gram299_run8Rows.map Grid.ofRows
private theorem box36647_13_gram299_run8_eq : (box36647_13_gram299_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a621658194856486549254)) = box36647_13_gram299_run8 := by decide +kernel

private def box36647_13_gram299_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram299_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654))).map Grid.toRows)
private def box36647_13_gram299_run16 : Option (Grid 11) := box36647_13_gram299_run16Rows.map Grid.ofRows
private theorem box36647_13_gram299_run16_eq : (box36647_13_gram299_run8.bind (run row36647Orientation.signs 6 0x85a6865485a6865485a68654)) = box36647_13_gram299_run16 := by decide +kernel

private theorem box36647_13_gram299_run : box36647_13_gram298_left.bind (run row36647Orientation.signs 22 0x85a6865485a6865485a6865485a6865485a6216581948564865492549154615485a642a6a465869461949564) = box36647_13_gram299_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x85a6865485a6865485a6865485a6865485a6216581948564865492549154615485a642a6a465869461949564 box36647_13_gram299_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x85a6865485a6865485a6865485a6865485a621658194856486549254 box36647_13_gram299_run8_eq (box36647_13_gram299_run16_eq))

private def box36647_13_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram299_run16 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram299_left : Option (Grid 11) := box36647_13_gram299_leftRows.map Grid.ofRows
private theorem box36647_13_gram299_left_eq : splitChild? row36647Orientation.signs box36647_13_gram299_run16 0 0 5 6 (113591201807175) false = box36647_13_gram299_left := by decide +kernel

private def box36647_13_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram299_run16 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram299_right : Option (Grid 11) := box36647_13_gram299_rightRows.map Grid.ofRows
private theorem box36647_13_gram299_right_eq : splitChild? row36647Orientation.signs box36647_13_gram299_run16 0 0 5 6 (113591201807175) true = box36647_13_gram299_right := by decide +kernel

private def box36647_13_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram299_left.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6a465a265216598649564856486546154))).map Grid.toRows)
private def box36647_13_gram300_run0 : Option (Grid 11) := box36647_13_gram300_run0Rows.map Grid.ofRows
private theorem box36647_13_gram300_run0_eq : (box36647_13_gram299_left.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6a465a265216598649564856486546154)) = box36647_13_gram300_run0 := by decide +kernel

private def box36647_13_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram300_run0.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6))).map Grid.toRows)
private def box36647_13_gram300_run8 : Option (Grid 11) := box36647_13_gram300_run8Rows.map Grid.ofRows
private theorem box36647_13_gram300_run8_eq : (box36647_13_gram300_run0.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6)) = box36647_13_gram300_run8 := by decide +kernel

private def box36647_13_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram300_run8.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a486816580658194))).map Grid.toRows)
private def box36647_13_gram300_run16 : Option (Grid 11) := box36647_13_gram300_run16Rows.map Grid.ofRows
private theorem box36647_13_gram300_run16_eq : (box36647_13_gram300_run8.bind (run row36647Orientation.signs 8 0x823082a68654325443828210539785a682a642a69586a486816580658194)) = box36647_13_gram300_run16 := by decide +kernel

private def box36647_13_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram300_run16.bind (run row36647Orientation.signs 7 0x823082a686543254438282105397))).map Grid.toRows)
private def box36647_13_gram300_run24 : Option (Grid 11) := box36647_13_gram300_run24Rows.map Grid.ofRows
private theorem box36647_13_gram300_run24_eq : (box36647_13_gram300_run16.bind (run row36647Orientation.signs 7 0x823082a686543254438282105397)) = box36647_13_gram300_run24 := by decide +kernel

private theorem box36647_13_gram300_run : box36647_13_gram299_left.bind (run row36647Orientation.signs 31 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6a465a265216598649564856486546154) = box36647_13_gram300_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6a465a265216598649564856486546154 box36647_13_gram300_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6 box36647_13_gram300_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x823082a68654325443828210539785a682a642a69586a486816580658194 box36647_13_gram300_run16_eq (box36647_13_gram300_run24_eq)))

def box36647_13_gram300 : Tree 11 := .close 31 0x823082a68654325443828210539785a682a642a69586a48681658065819486549154938260525061502185a682a6a465a265216598649564856486546154
private theorem box36647_13_gram300_checked : box36647_13_gram300.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram299_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram300_run (by decide +kernel)

private def box36647_13_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram299_right.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265a165816521656154a062615260525061))).map Grid.toRows)
private def box36647_13_gram301_run0 : Option (Grid 11) := box36647_13_gram301_run0Rows.map Grid.ofRows
private theorem box36647_13_gram301_run0_eq : (box36647_13_gram299_right.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265a165816521656154a062615260525061)) = box36647_13_gram301_run0 := by decide +kernel

private def box36647_13_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram301_run0.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265))).map Grid.toRows)
private def box36647_13_gram301_run8 : Option (Grid 11) := box36647_13_gram301_run8Rows.map Grid.ofRows
private theorem box36647_13_gram301_run8_eq : (box36647_13_gram301_run0.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265)) = box36647_13_gram301_run8 := by decide +kernel

private def box36647_13_gram301_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram301_run8.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a984986486546052))).map Grid.toRows)
private def box36647_13_gram301_run16 : Option (Grid 11) := box36647_13_gram301_run16Rows.map Grid.ofRows
private theorem box36647_13_gram301_run16_eq : (box36647_13_gram301_run8.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a984986486546052)) = box36647_13_gram301_run16 := by decide +kernel

private def box36647_13_gram301_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram301_run16.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a14081904181208210))).map Grid.toRows)
private def box36647_13_gram301_run24 : Option (Grid 11) := box36647_13_gram301_run24Rows.map Grid.ofRows
private theorem box36647_13_gram301_run24_eq : (box36647_13_gram301_run16.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a14081904181208210)) = box36647_13_gram301_run24 := by decide +kernel

private def box36647_13_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram301_run24.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a0658065619491845084))).map Grid.toRows)
private def box36647_13_gram301_run32 : Option (Grid 11) := box36647_13_gram301_run32Rows.map Grid.ofRows
private theorem box36647_13_gram301_run32_eq : (box36647_13_gram301_run24.bind (run row36647Orientation.signs 8 0x5041502121a02180a09882a6a98690854085a165a0658065619491845084)) = box36647_13_gram301_run32 := by decide +kernel

private def box36647_13_gram301_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram301_run32.bind (run row36647Orientation.signs 7 0x5041502121a02180a09882a6a986))).map Grid.toRows)
private def box36647_13_gram301_run40 : Option (Grid 11) := box36647_13_gram301_run40Rows.map Grid.ofRows
private theorem box36647_13_gram301_run40_eq : (box36647_13_gram301_run32.bind (run row36647Orientation.signs 7 0x5041502121a02180a09882a6a986)) = box36647_13_gram301_run40 := by decide +kernel

private theorem box36647_13_gram301_run : box36647_13_gram299_right.bind (run row36647Orientation.signs 47 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265a165816521656154a062615260525061) = box36647_13_gram301_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265a165816521656154a062615260525061 box36647_13_gram301_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265 box36647_13_gram301_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a984986486546052 box36647_13_gram301_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a14081904181208210 box36647_13_gram301_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x5041502121a02180a09882a6a98690854085a165a0658065619491845084 box36647_13_gram301_run32_eq (box36647_13_gram301_run40_eq)))))

def box36647_13_gram301 : Tree 11 := .close 47 0x5041502121a02180a09882a6a98690854085a165a065806561949184508498648654504290a1408190418120821085a682a6a9868065a98498648654605250614051a021502185a6a465a2654265a165816521656154a062615260525061
private theorem box36647_13_gram301_checked : box36647_13_gram301.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram299_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram301_run (by decide +kernel)

def box36647_13_gram299 : Tree 11 := .split 22 0x85a6865485a6865485a6865485a6865485a6216581948564865492549154615485a642a6a465869461949564 5 6 (113591201807175) box36647_13_gram300 box36647_13_gram301
private theorem box36647_13_gram299_checked : box36647_13_gram299.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram298_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram299_run box36647_13_gram299_left_eq box36647_13_gram299_right_eq box36647_13_gram300_checked box36647_13_gram301_checked

private def box36647_13_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram298_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a650218654215485a621658194865492549154615485a642a6619495648564))).map Grid.toRows)
private def box36647_13_gram302_run0 : Option (Grid 11) := box36647_13_gram302_run0Rows.map Grid.ofRows
private theorem box36647_13_gram302_run0_eq : (box36647_13_gram298_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a650218654215485a621658194865492549154615485a642a6619495648564)) = box36647_13_gram302_run0 := by decide +kernel

private def box36647_13_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram302_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a650218654215485a6216581948654))).map Grid.toRows)
private def box36647_13_gram302_run8 : Option (Grid 11) := box36647_13_gram302_run8Rows.map Grid.ofRows
private theorem box36647_13_gram302_run8_eq : (box36647_13_gram302_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a650218654215485a6216581948654)) = box36647_13_gram302_run8 := by decide +kernel

private def box36647_13_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram302_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654))).map Grid.toRows)
private def box36647_13_gram302_run16 : Option (Grid 11) := box36647_13_gram302_run16Rows.map Grid.ofRows
private theorem box36647_13_gram302_run16_eq : (box36647_13_gram302_run8.bind (run row36647Orientation.signs 4 0x85a6865485a68654)) = box36647_13_gram302_run16 := by decide +kernel

private theorem box36647_13_gram302_run : box36647_13_gram298_right.bind (run row36647Orientation.signs 20 0x85a6865485a6865485a650218654215485a621658194865492549154615485a642a6619495648564) = box36647_13_gram302_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x85a6865485a6865485a650218654215485a621658194865492549154615485a642a6619495648564 box36647_13_gram302_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x85a6865485a6865485a650218654215485a6216581948654 box36647_13_gram302_run8_eq (box36647_13_gram302_run16_eq))

private def box36647_13_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram302_run16 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram302_left : Option (Grid 11) := box36647_13_gram302_leftRows.map Grid.ofRows
private theorem box36647_13_gram302_left_eq : splitChild? row36647Orientation.signs box36647_13_gram302_run16 0 0 5 6 (113591201807175) false = box36647_13_gram302_left := by decide +kernel

private def box36647_13_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram302_run16 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram302_right : Option (Grid 11) := box36647_13_gram302_rightRows.map Grid.ofRows
private theorem box36647_13_gram302_right_eq : splitChild? row36647Orientation.signs box36647_13_gram302_run16 0 0 5 6 (113591201807175) true = box36647_13_gram302_right := by decide +kernel

private def box36647_13_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram302_left.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a265426521659864956485648654615461526052))).map Grid.toRows)
private def box36647_13_gram303_run0 : Option (Grid 11) := box36647_13_gram303_run0Rows.map Grid.ofRows
private theorem box36647_13_gram303_run0_eq : (box36647_13_gram302_left.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a265426521659864956485648654615461526052)) = box36647_13_gram303_run0 := by decide +kernel

private def box36647_13_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run0.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a2654265))).map Grid.toRows)
private def box36647_13_gram303_run8 : Option (Grid 11) := box36647_13_gram303_run8Rows.map Grid.ofRows
private theorem box36647_13_gram303_run8_eq : (box36647_13_gram303_run0.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a2654265)) = box36647_13_gram303_run8 := by decide +kernel

private def box36647_13_gram303_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run8.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a6816580658194986486549254725491549382))).map Grid.toRows)
private def box36647_13_gram303_run16 : Option (Grid 11) := box36647_13_gram303_run16Rows.map Grid.ofRows
private theorem box36647_13_gram303_run16_eq : (box36647_13_gram303_run8.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a6816580658194986486549254725491549382)) = box36647_13_gram303_run16 := by decide +kernel

private def box36647_13_gram303_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run16.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a68165))).map Grid.toRows)
private def box36647_13_gram303_run24 : Option (Grid 11) := box36647_13_gram303_run24Rows.map Grid.ofRows
private theorem box36647_13_gram303_run24_eq : (box36647_13_gram303_run16.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a68165)) = box36647_13_gram303_run24 := by decide +kernel

private def box36647_13_gram303_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run24.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a986438580655374327498648654708393824382))).map Grid.toRows)
private def box36647_13_gram303_run32 : Option (Grid 11) := box36647_13_gram303_run32Rows.map Grid.ofRows
private theorem box36647_13_gram303_run32_eq : (box36647_13_gram303_run24.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a986438580655374327498648654708393824382)) = box36647_13_gram303_run32 := by decide +kernel

private def box36647_13_gram303_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run32.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385))).map Grid.toRows)
private def box36647_13_gram303_run40 : Option (Grid 11) := box36647_13_gram303_run40Rows.map Grid.ofRows
private theorem box36647_13_gram303_run40_eq : (box36647_13_gram303_run32.bind (run row36647Orientation.signs 8 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385)) = box36647_13_gram303_run40 := by decide +kernel

private def box36647_13_gram303_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run40.bind (run row36647Orientation.signs 8 0x95849854987395738753938293728542534232708230))).map Grid.toRows)
private def box36647_13_gram303_run48 : Option (Grid 11) := box36647_13_gram303_run48Rows.map Grid.ofRows
private theorem box36647_13_gram303_run48_eq : (box36647_13_gram303_run40.bind (run row36647Orientation.signs 8 0x95849854987395738753938293728542534232708230)) = box36647_13_gram303_run48 := by decide +kernel

private def box36647_13_gram303_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram303_run48.bind (run row36647Orientation.signs 3 0x958498549873))).map Grid.toRows)
private def box36647_13_gram303_run56 : Option (Grid 11) := box36647_13_gram303_run56Rows.map Grid.ofRows
private theorem box36647_13_gram303_run56_eq : (box36647_13_gram303_run48.bind (run row36647Orientation.signs 3 0x958498549873)) = box36647_13_gram303_run56 := by decide +kernel

private theorem box36647_13_gram303_run : box36647_13_gram302_left.bind (run row36647Orientation.signs 59 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a265426521659864956485648654615461526052) = box36647_13_gram303_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a265426521659864956485648654615461526052 box36647_13_gram303_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a2654265 box36647_13_gram303_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a6816580658194986486549254725491549382 box36647_13_gram303_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a68165 box36647_13_gram303_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a986438580655374327498648654708393824382 box36647_13_gram303_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385 box36647_13_gram303_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x95849854987395738753938293728542534232708230 box36647_13_gram303_run48_eq (box36647_13_gram303_run56_eq)))))))

def box36647_13_gram303 : Tree 11 := .close 59 0x9584985498739573875393829372854253423270823087208210539785a692a682a6a9864385806553743274986486547083938243826052874250618210539785a682a681658065819498648654925472549154938260525061502185a682a67495a265426521659864956485648654615461526052
private theorem box36647_13_gram303_checked : box36647_13_gram303.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram302_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram303_run (by decide +kernel)

private def box36647_13_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram302_right.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_13_gram304_run0 : Option (Grid 11) := box36647_13_gram304_run0Rows.map Grid.ofRows
private theorem box36647_13_gram304_run0_eq : (box36647_13_gram302_right.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495a2654265a16521659564865461546152)) = box36647_13_gram304_run0 := by decide +kernel

private def box36647_13_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run0.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495))).map Grid.toRows)
private def box36647_13_gram304_run8 : Option (Grid 11) := box36647_13_gram304_run8Rows.map Grid.ofRows
private theorem box36647_13_gram304_run8_eq : (box36647_13_gram304_run0.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495)) = box36647_13_gram304_run8 := by decide +kernel

private def box36647_13_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run8.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a6806598648654))).map Grid.toRows)
private def box36647_13_gram304_run16 : Option (Grid 11) := box36647_13_gram304_run16Rows.map Grid.ofRows
private theorem box36647_13_gram304_run16_eq : (box36647_13_gram304_run8.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a6806598648654)) = box36647_13_gram304_run16 := by decide +kernel

private def box36647_13_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run16.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a680658654708393824382605287428542))).map Grid.toRows)
private def box36647_13_gram304_run24 : Option (Grid 11) := box36647_13_gram304_run24Rows.map Grid.ofRows
private theorem box36647_13_gram304_run24_eq : (box36647_13_gram304_run16.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a680658654708393824382605287428542)) = box36647_13_gram304_run24 := by decide +kernel

private def box36647_13_gram304_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run24.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6))).map Grid.toRows)
private def box36647_13_gram304_run32 : Option (Grid 11) := box36647_13_gram304_run32Rows.map Grid.ofRows
private theorem box36647_13_gram304_run32_eq : (box36647_13_gram304_run24.bind (run row36647Orientation.signs 8 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6)) = box36647_13_gram304_run32 := by decide +kernel

private def box36647_13_gram304_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run32.bind (run row36647Orientation.signs 8 0x2075508480547283708382738073875340728542534250424081))).map Grid.toRows)
private def box36647_13_gram304_run40 : Option (Grid 11) := box36647_13_gram304_run40Rows.map Grid.ofRows
private theorem box36647_13_gram304_run40_eq : (box36647_13_gram304_run32.bind (run row36647Orientation.signs 8 0x2075508480547283708382738073875340728542534250424081)) = box36647_13_gram304_run40 := by decide +kernel

private def box36647_13_gram304_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram304_run40.bind (run row36647Orientation.signs 5 0x20755084805472837083))).map Grid.toRows)
private def box36647_13_gram304_run48 : Option (Grid 11) := box36647_13_gram304_run48Rows.map Grid.ofRows
private theorem box36647_13_gram304_run48_eq : (box36647_13_gram304_run40.bind (run row36647Orientation.signs 5 0x20755084805472837083)) = box36647_13_gram304_run48 := by decide +kernel

private theorem box36647_13_gram304_run : box36647_13_gram302_right.bind (run row36647Orientation.signs 53 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495a2654265a16521659564865461546152) = box36647_13_gram304_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495a2654265a16521659564865461546152 box36647_13_gram304_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495 box36647_13_gram304_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a6806598648654 box36647_13_gram304_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a680658654708393824382605287428542 box36647_13_gram304_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6 box36647_13_gram304_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x2075508480547283708382738073875340728542534250424081 box36647_13_gram304_run40_eq (box36647_13_gram304_run48_eq))))))

def box36647_13_gram304 : Tree 11 := .close 53 0x207550848054728370838273807387534072854253425042408180413270872081208210539785a682a6806586547083938243826052874285425061821085a682a681a680659864865492547254605250614051502185a67495a2654265a16521659564865461546152
private theorem box36647_13_gram304_checked : box36647_13_gram304.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram302_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram304_run (by decide +kernel)

def box36647_13_gram302 : Tree 11 := .split 20 0x85a6865485a6865485a650218654215485a621658194865492549154615485a642a6619495648564 5 6 (113591201807175) box36647_13_gram303 box36647_13_gram304
private theorem box36647_13_gram302_checked : box36647_13_gram302.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram298_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram302_run box36647_13_gram302_left_eq box36647_13_gram302_right_eq box36647_13_gram303_checked box36647_13_gram304_checked

def box36647_13_gram298 : Tree 11 := .split 3 0x915495644251 4 6 (-187858038704700) box36647_13_gram299 box36647_13_gram302
private theorem box36647_13_gram298_checked : box36647_13_gram298.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram294_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram298_run box36647_13_gram298_left_eq box36647_13_gram298_right_eq box36647_13_gram299_checked box36647_13_gram302_checked

def box36647_13_gram294 : Tree 11 := .split 5 0x86a443a821a6a465a265 4 5 (14568752610477) box36647_13_gram295 box36647_13_gram298
private theorem box36647_13_gram294_checked : box36647_13_gram294.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram293_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram294_run box36647_13_gram294_left_eq box36647_13_gram294_right_eq box36647_13_gram295_checked box36647_13_gram298_checked

private def box36647_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram293_right.bind (run row36647Orientation.signs 2 0x42a65062))).map Grid.toRows)
private def box36647_13_gram305_run0 : Option (Grid 11) := box36647_13_gram305_run0Rows.map Grid.ofRows
private theorem box36647_13_gram305_run0_eq : (box36647_13_gram293_right.bind (run row36647Orientation.signs 2 0x42a65062)) = box36647_13_gram305_run0 := by decide +kernel

private theorem box36647_13_gram305_run : box36647_13_gram293_right.bind (run row36647Orientation.signs 2 0x42a65062) = box36647_13_gram305_run0 :=
  box36647_13_gram305_run0_eq

private def box36647_13_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram305_run0 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram305_left : Option (Grid 11) := box36647_13_gram305_leftRows.map Grid.ofRows
private theorem box36647_13_gram305_left_eq : splitChild? row36647Orientation.signs box36647_13_gram305_run0 0 0 5 6 (138346814106349) false = box36647_13_gram305_left := by decide +kernel

private def box36647_13_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram305_run0 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram305_right : Option (Grid 11) := box36647_13_gram305_rightRows.map Grid.ofRows
private theorem box36647_13_gram305_right_eq : splitChild? row36647Orientation.signs box36647_13_gram305_run0 0 0 5 6 (138346814106349) true = box36647_13_gram305_right := by decide +kernel

private def box36647_13_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram305_left.bind (run row36647Orientation.signs 8 0x615221a686a46194915443a8a465a2659564))).map Grid.toRows)
private def box36647_13_gram306_run0 : Option (Grid 11) := box36647_13_gram306_run0Rows.map Grid.ofRows
private theorem box36647_13_gram306_run0_eq : (box36647_13_gram305_left.bind (run row36647Orientation.signs 8 0x615221a686a46194915443a8a465a2659564)) = box36647_13_gram306_run0 := by decide +kernel

private def box36647_13_gram306_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram306_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_13_gram306_run8 : Option (Grid 11) := box36647_13_gram306_run8Rows.map Grid.ofRows
private theorem box36647_13_gram306_run8_eq : (box36647_13_gram306_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_13_gram306_run8 := by decide +kernel

private theorem box36647_13_gram306_run : box36647_13_gram305_left.bind (run row36647Orientation.signs 9 0x615221a686a46194915443a8a465a2659564) = box36647_13_gram306_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615221a686a46194915443a8a465a2659564 box36647_13_gram306_run0_eq (box36647_13_gram306_run8_eq)

private def box36647_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram306_run8 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram306_left : Option (Grid 11) := box36647_13_gram306_leftRows.map Grid.ofRows
private theorem box36647_13_gram306_left_eq : splitChild? row36647Orientation.signs box36647_13_gram306_run8 0 0 4 5 (14568752610477) false = box36647_13_gram306_left := by decide +kernel

private def box36647_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram306_run8 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram306_right : Option (Grid 11) := box36647_13_gram306_rightRows.map Grid.ofRows
private theorem box36647_13_gram306_right_eq : splitChild? row36647Orientation.signs box36647_13_gram306_run8 0 0 4 5 (14568752610477) true = box36647_13_gram306_right := by decide +kernel

private def box36647_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram306_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6865485a681948654915485a6956460525041))).map Grid.toRows)
private def box36647_13_gram307_run0 : Option (Grid 11) := box36647_13_gram307_run0Rows.map Grid.ofRows
private theorem box36647_13_gram307_run0_eq : (box36647_13_gram306_left.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a6865485a681948654915485a6956460525041)) = box36647_13_gram307_run0 := by decide +kernel

private def box36647_13_gram307_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram307_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_13_gram307_run8 : Option (Grid 11) := box36647_13_gram307_run8Rows.map Grid.ofRows
private theorem box36647_13_gram307_run8_eq : (box36647_13_gram307_run0.bind (run row36647Orientation.signs 8 0x85a69586865485a6865485a6865485a6865485a68654)) = box36647_13_gram307_run8 := by decide +kernel

private def box36647_13_gram307_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram307_run8.bind (run row36647Orientation.signs 3 0x85a695868654))).map Grid.toRows)
private def box36647_13_gram307_run16 : Option (Grid 11) := box36647_13_gram307_run16Rows.map Grid.ofRows
private theorem box36647_13_gram307_run16_eq : (box36647_13_gram307_run8.bind (run row36647Orientation.signs 3 0x85a695868654)) = box36647_13_gram307_run16 := by decide +kernel

private theorem box36647_13_gram307_run : box36647_13_gram306_left.bind (run row36647Orientation.signs 19 0x85a69586865485a6865485a6865485a6865485a6865485a681948654915485a6956460525041) = box36647_13_gram307_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a69586865485a6865485a6865485a6865485a6865485a681948654915485a6956460525041 box36647_13_gram307_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a69586865485a6865485a6865485a6865485a68654 box36647_13_gram307_run8_eq (box36647_13_gram307_run16_eq))

private def box36647_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram307_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram307_left : Option (Grid 11) := box36647_13_gram307_leftRows.map Grid.ofRows
private theorem box36647_13_gram307_left_eq : splitChild? row36647Orientation.signs box36647_13_gram307_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram307_left := by decide +kernel

private def box36647_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram307_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram307_right : Option (Grid 11) := box36647_13_gram307_rightRows.map Grid.ofRows
private theorem box36647_13_gram307_right_eq : splitChild? row36647Orientation.signs box36647_13_gram307_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram307_right := by decide +kernel

private def box36647_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram307_left.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a6426521658065869485946194956498548654))).map Grid.toRows)
private def box36647_13_gram308_run0 : Option (Grid 11) := box36647_13_gram308_run0Rows.map Grid.ofRows
private theorem box36647_13_gram308_run0_eq : (box36647_13_gram307_left.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a6426521658065869485946194956498548654)) = box36647_13_gram308_run0 := by decide +kernel

private def box36647_13_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram308_run0.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a64265))).map Grid.toRows)
private def box36647_13_gram308_run8 : Option (Grid 11) := box36647_13_gram308_run8Rows.map Grid.ofRows
private theorem box36647_13_gram308_run8_eq : (box36647_13_gram308_run0.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a64265)) = box36647_13_gram308_run8 := by decide +kernel

private def box36647_13_gram308_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram308_run8.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154))).map Grid.toRows)
private def box36647_13_gram308_run16 : Option (Grid 11) := box36647_13_gram308_run16Rows.map Grid.ofRows
private theorem box36647_13_gram308_run16_eq : (box36647_13_gram308_run8.bind (run row36647Orientation.signs 8 0x105350828052534232803270821085a682a6508680658194856486549154)) = box36647_13_gram308_run16 := by decide +kernel

private def box36647_13_gram308_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram308_run16.bind (run row36647Orientation.signs 7 0x1053508280525342328032708210))).map Grid.toRows)
private def box36647_13_gram308_run24 : Option (Grid 11) := box36647_13_gram308_run24Rows.map Grid.ofRows
private theorem box36647_13_gram308_run24_eq : (box36647_13_gram308_run16.bind (run row36647Orientation.signs 7 0x1053508280525342328032708210)) = box36647_13_gram308_run24 := by decide +kernel

private theorem box36647_13_gram308_run : box36647_13_gram307_left.bind (run row36647Orientation.signs 31 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a6426521658065869485946194956498548654) = box36647_13_gram308_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a6426521658065869485946194956498548654 box36647_13_gram308_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a64265 box36647_13_gram308_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x105350828052534232803270821085a682a6508680658194856486549154 box36647_13_gram308_run16_eq (box36647_13_gram308_run24_eq)))

def box36647_13_gram308 : Tree 11 := .close 31 0x105350828052534232803270821085a682a6508680658194856486549154815470834382821085a682a681a6426521658065869485946194956498548654
private theorem box36647_13_gram308_checked : box36647_13_gram308.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram307_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram308_run (by decide +kernel)

private def box36647_13_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram307_right.bind (run row36647Orientation.signs 8 0x827332708720821082a681658065819486547254915470838742821085a682a6749542652165806561949564856486548154))).map Grid.toRows)
private def box36647_13_gram309_run0 : Option (Grid 11) := box36647_13_gram309_run0Rows.map Grid.ofRows
private theorem box36647_13_gram309_run0_eq : (box36647_13_gram307_right.bind (run row36647Orientation.signs 8 0x827332708720821082a681658065819486547254915470838742821085a682a6749542652165806561949564856486548154)) = box36647_13_gram309_run0 := by decide +kernel

private def box36647_13_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram309_run0.bind (run row36647Orientation.signs 8 0x827332708720821082a681658065819486547254915470838742821085a682a67495))).map Grid.toRows)
private def box36647_13_gram309_run8 : Option (Grid 11) := box36647_13_gram309_run8Rows.map Grid.ofRows
private theorem box36647_13_gram309_run8_eq : (box36647_13_gram309_run0.bind (run row36647Orientation.signs 8 0x827332708720821082a681658065819486547254915470838742821085a682a67495)) = box36647_13_gram309_run8 := by decide +kernel

private def box36647_13_gram309_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram309_run8.bind (run row36647Orientation.signs 8 0x827332708720821082a68165806581948654))).map Grid.toRows)
private def box36647_13_gram309_run16 : Option (Grid 11) := box36647_13_gram309_run16Rows.map Grid.ofRows
private theorem box36647_13_gram309_run16_eq : (box36647_13_gram309_run8.bind (run row36647Orientation.signs 8 0x827332708720821082a68165806581948654)) = box36647_13_gram309_run16 := by decide +kernel

private def box36647_13_gram309_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram309_run16.bind (run row36647Orientation.signs 1 0x8273))).map Grid.toRows)
private def box36647_13_gram309_run24 : Option (Grid 11) := box36647_13_gram309_run24Rows.map Grid.ofRows
private theorem box36647_13_gram309_run24_eq : (box36647_13_gram309_run16.bind (run row36647Orientation.signs 1 0x8273)) = box36647_13_gram309_run24 := by decide +kernel

private theorem box36647_13_gram309_run : box36647_13_gram307_right.bind (run row36647Orientation.signs 25 0x827332708720821082a681658065819486547254915470838742821085a682a6749542652165806561949564856486548154) = box36647_13_gram309_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x827332708720821082a681658065819486547254915470838742821085a682a6749542652165806561949564856486548154 box36647_13_gram309_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x827332708720821082a681658065819486547254915470838742821085a682a67495 box36647_13_gram309_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x827332708720821082a68165806581948654 box36647_13_gram309_run16_eq (box36647_13_gram309_run24_eq)))

def box36647_13_gram309 : Tree 11 := .close 25 0x827332708720821082a681658065819486547254915470838742821085a682a6749542652165806561949564856486548154
private theorem box36647_13_gram309_checked : box36647_13_gram309.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram307_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram309_run (by decide +kernel)

def box36647_13_gram307 : Tree 11 := .split 19 0x85a69586865485a6865485a6865485a6865485a6865485a681948654915485a6956460525041 4 6 (-187858038704700) box36647_13_gram308 box36647_13_gram309
private theorem box36647_13_gram307_checked : box36647_13_gram307.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram306_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram307_run box36647_13_gram307_left_eq box36647_13_gram307_right_eq box36647_13_gram308_checked box36647_13_gram309_checked

private def box36647_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram306_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546152a052425185a6216561949154))).map Grid.toRows)
private def box36647_13_gram310_run0 : Option (Grid 11) := box36647_13_gram310_run0Rows.map Grid.ofRows
private theorem box36647_13_gram310_run0_eq : (box36647_13_gram306_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546152a052425185a6216561949154)) = box36647_13_gram310_run0 := by decide +kernel

private def box36647_13_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram310_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_13_gram310_run8 : Option (Grid 11) := box36647_13_gram310_run8Rows.map Grid.ofRows
private theorem box36647_13_gram310_run8_eq : (box36647_13_gram310_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6)) = box36647_13_gram310_run8 := by decide +kernel

private def box36647_13_gram310_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram310_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_13_gram310_run16 : Option (Grid 11) := box36647_13_gram310_run16Rows.map Grid.ofRows
private theorem box36647_13_gram310_run16_eq : (box36647_13_gram310_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_13_gram310_run16 := by decide +kernel

private theorem box36647_13_gram310_run : box36647_13_gram306_right.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546152a052425185a6216561949154) = box36647_13_gram310_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546152a052425185a6216561949154 box36647_13_gram310_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6 box36647_13_gram310_run8_eq (box36647_13_gram310_run16_eq))

private def box36647_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram310_run16 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram310_left : Option (Grid 11) := box36647_13_gram310_leftRows.map Grid.ofRows
private theorem box36647_13_gram310_left_eq : splitChild? row36647Orientation.signs box36647_13_gram310_run16 0 0 4 6 (-187858038704700) false = box36647_13_gram310_left := by decide +kernel

private def box36647_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram310_run16 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram310_right : Option (Grid 11) := box36647_13_gram310_rightRows.map Grid.ofRows
private theorem box36647_13_gram310_right_eq : splitChild? row36647Orientation.signs box36647_13_gram310_run16 0 0 4 6 (-187858038704700) true = box36647_13_gram310_right := by decide +kernel

private def box36647_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram310_left.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6819461948654915485a6426586949564))).map Grid.toRows)
private def box36647_13_gram311_run0 : Option (Grid 11) := box36647_13_gram311_run0Rows.map Grid.ofRows
private theorem box36647_13_gram311_run0_eq : (box36647_13_gram310_left.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6819461948654915485a6426586949564)) = box36647_13_gram311_run0 := by decide +kernel

private def box36647_13_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram311_run0.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6))).map Grid.toRows)
private def box36647_13_gram311_run8 : Option (Grid 11) := box36647_13_gram311_run8Rows.map Grid.ofRows
private theorem box36647_13_gram311_run8_eq : (box36647_13_gram311_run0.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6)) = box36647_13_gram311_run8 := by decide +kernel

private def box36647_13_gram311_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram311_run8.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a68165806586546052))).map Grid.toRows)
private def box36647_13_gram311_run16 : Option (Grid 11) := box36647_13_gram311_run16Rows.map Grid.ofRows
private theorem box36647_13_gram311_run16_eq : (box36647_13_gram311_run8.bind (run row36647Orientation.signs 8 0x50425041408580655084504240818120821082a68165806586546052)) = box36647_13_gram311_run16 := by decide +kernel

private def box36647_13_gram311_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram311_run16.bind (run row36647Orientation.signs 6 0x504250414085806550845042))).map Grid.toRows)
private def box36647_13_gram311_run24 : Option (Grid 11) := box36647_13_gram311_run24Rows.map Grid.ofRows
private theorem box36647_13_gram311_run24_eq : (box36647_13_gram311_run16.bind (run row36647Orientation.signs 6 0x504250414085806550845042)) = box36647_13_gram311_run24 := by decide +kernel

private theorem box36647_13_gram311_run : box36647_13_gram310_left.bind (run row36647Orientation.signs 30 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6819461948654915485a6426586949564) = box36647_13_gram311_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6819461948654915485a6426586949564 box36647_13_gram311_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6 box36647_13_gram311_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x50425041408580655084504240818120821082a68165806586546052 box36647_13_gram311_run16_eq (box36647_13_gram311_run24_eq)))

def box36647_13_gram311 : Tree 11 := .close 30 0x50425041408580655084504240818120821082a6816580658654605250614051502185a621658654615485a6819461948654915485a6426586949564
private theorem box36647_13_gram311_checked : box36647_13_gram311.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram310_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram311_run (by decide +kernel)

private def box36647_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram310_right.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984a9648654915485a6a465426595648654))).map Grid.toRows)
private def box36647_13_gram312_run0 : Option (Grid 11) := box36647_13_gram312_run0Rows.map Grid.ofRows
private theorem box36647_13_gram312_run0_eq : (box36647_13_gram310_right.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984a9648654915485a6a465426595648654)) = box36647_13_gram312_run0 := by decide +kernel

private def box36647_13_gram312_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984))).map Grid.toRows)
private def box36647_13_gram312_run8 : Option (Grid 11) := box36647_13_gram312_run8Rows.map Grid.ofRows
private theorem box36647_13_gram312_run8_eq : (box36647_13_gram312_run0.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984)) = box36647_13_gram312_run8 := by decide +kernel

private def box36647_13_gram312_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6))).map Grid.toRows)
private def box36647_13_gram312_run16 : Option (Grid 11) := box36647_13_gram312_run16Rows.map Grid.ofRows
private theorem box36647_13_gram312_run16_eq : (box36647_13_gram312_run8.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6)) = box36647_13_gram312_run16 := by decide +kernel

private def box36647_13_gram312_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a6))).map Grid.toRows)
private def box36647_13_gram312_run24 : Option (Grid 11) := box36647_13_gram312_run24Rows.map Grid.ofRows
private theorem box36647_13_gram312_run24_eq : (box36647_13_gram312_run16.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a6)) = box36647_13_gram312_run24 := by decide +kernel

private def box36647_13_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081))).map Grid.toRows)
private def box36647_13_gram312_run32 : Option (Grid 11) := box36647_13_gram312_run32Rows.map Grid.ofRows
private theorem box36647_13_gram312_run32_eq : (box36647_13_gram312_run24.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081)) = box36647_13_gram312_run32 := by decide +kernel

private def box36647_13_gram312_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run32.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a08450849854))).map Grid.toRows)
private def box36647_13_gram312_run40 : Option (Grid 11) := box36647_13_gram312_run40Rows.map Grid.ofRows
private theorem box36647_13_gram312_run40_eq : (box36647_13_gram312_run32.bind (run row36647Orientation.signs 8 0x21a02180a120a09882a6a0658065a08450849854)) = box36647_13_gram312_run40 := by decide +kernel

private def box36647_13_gram312_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram312_run40.bind (run row36647Orientation.signs 2 0x21a02180))).map Grid.toRows)
private def box36647_13_gram312_run48 : Option (Grid 11) := box36647_13_gram312_run48Rows.map Grid.ofRows
private theorem box36647_13_gram312_run48_eq : (box36647_13_gram312_run40.bind (run row36647Orientation.signs 2 0x21a02180)) = box36647_13_gram312_run48 := by decide +kernel

private theorem box36647_13_gram312_run : box36647_13_gram310_right.bind (run row36647Orientation.signs 50 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984a9648654915485a6a465426595648654) = box36647_13_gram312_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984a9648654915485a6a465426595648654 box36647_13_gram312_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984 box36647_13_gram312_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6 box36647_13_gram312_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a6 box36647_13_gram312_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081 box36647_13_gram312_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x21a02180a120a09882a6a0658065a08450849854 box36647_13_gram312_run40_eq (box36647_13_gram312_run48_eq))))))

def box36647_13_gram312 : Tree 11 := .close 50 0x21a02180a120a09882a6a0658065a0845084985486548154905460528542504290a14081a0615061904180418120821085a682a681a680658654605250614051502185a6a16521658654615485a681946194a984a9648654915485a6a465426595648654
private theorem box36647_13_gram312_checked : box36647_13_gram312.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram310_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram312_run (by decide +kernel)

def box36647_13_gram310 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a686546152a052425185a6216561949154 4 6 (-187858038704700) box36647_13_gram311 box36647_13_gram312
private theorem box36647_13_gram310_checked : box36647_13_gram310.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram306_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram310_run box36647_13_gram310_left_eq box36647_13_gram310_right_eq box36647_13_gram311_checked box36647_13_gram312_checked

def box36647_13_gram306 : Tree 11 := .split 9 0x615221a686a46194915443a8a465a2659564 4 5 (14568752610477) box36647_13_gram307 box36647_13_gram310
private theorem box36647_13_gram306_checked : box36647_13_gram306.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram305_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram306_run box36647_13_gram306_left_eq box36647_13_gram306_right_eq box36647_13_gram307_checked box36647_13_gram310_checked

private def box36647_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram305_right.bind (run row36647Orientation.signs 4 0x43a8a465a2655062))).map Grid.toRows)
private def box36647_13_gram313_run0 : Option (Grid 11) := box36647_13_gram313_run0Rows.map Grid.ofRows
private theorem box36647_13_gram313_run0_eq : (box36647_13_gram305_right.bind (run row36647Orientation.signs 4 0x43a8a465a2655062)) = box36647_13_gram313_run0 := by decide +kernel

private theorem box36647_13_gram313_run : box36647_13_gram305_right.bind (run row36647Orientation.signs 4 0x43a8a465a2655062) = box36647_13_gram313_run0 :=
  box36647_13_gram313_run0_eq

private def box36647_13_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram313_run0 0 0 4 5 (14568752610477) false).map Grid.toRows)
private def box36647_13_gram313_left : Option (Grid 11) := box36647_13_gram313_leftRows.map Grid.ofRows
private theorem box36647_13_gram313_left_eq : splitChild? row36647Orientation.signs box36647_13_gram313_run0 0 0 4 5 (14568752610477) false = box36647_13_gram313_left := by decide +kernel

private def box36647_13_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram313_run0 0 0 4 5 (14568752610477) true).map Grid.toRows)
private def box36647_13_gram313_right : Option (Grid 11) := box36647_13_gram313_rightRows.map Grid.ofRows
private theorem box36647_13_gram313_right_eq : splitChild? row36647Orientation.signs box36647_13_gram313_run0 0 0 4 5 (14568752610477) true = box36647_13_gram313_right := by decide +kernel

private def box36647_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram313_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a491542154a46542655041))).map Grid.toRows)
private def box36647_13_gram314_run0 : Option (Grid 11) := box36647_13_gram314_run0Rows.map Grid.ofRows
private theorem box36647_13_gram314_run0_eq : (box36647_13_gram313_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686a491542154a46542655041)) = box36647_13_gram314_run0 := by decide +kernel

private def box36647_13_gram314_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram314_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_13_gram314_run8 : Option (Grid 11) := box36647_13_gram314_run8Rows.map Grid.ofRows
private theorem box36647_13_gram314_run8_eq : (box36647_13_gram314_run0.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_13_gram314_run8 := by decide +kernel

private theorem box36647_13_gram314_run : box36647_13_gram313_left.bind (run row36647Orientation.signs 11 0x85a6865485a6865485a686a491542154a46542655041) = box36647_13_gram314_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a686a491542154a46542655041 box36647_13_gram314_run0_eq (box36647_13_gram314_run8_eq)

private def box36647_13_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram314_run8 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram314_left : Option (Grid 11) := box36647_13_gram314_leftRows.map Grid.ofRows
private theorem box36647_13_gram314_left_eq : splitChild? row36647Orientation.signs box36647_13_gram314_run8 0 0 4 6 (-187858038704700) false = box36647_13_gram314_left := by decide +kernel

private def box36647_13_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram314_run8 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram314_right : Option (Grid 11) := box36647_13_gram314_rightRows.map Grid.ofRows
private theorem box36647_13_gram314_right_eq : splitChild? row36647Orientation.signs box36647_13_gram314_run8 0 0 4 6 (-187858038704700) true = box36647_13_gram314_right := by decide +kernel

private def box36647_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram314_left.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654825481543154605285a65086819486549154605285a682a68694619495648654))).map Grid.toRows)
private def box36647_13_gram315_run0 : Option (Grid 11) := box36647_13_gram315_run0Rows.map Grid.ofRows
private theorem box36647_13_gram315_run0_eq : (box36647_13_gram314_left.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654825481543154605285a65086819486549154605285a682a68694619495648654)) = box36647_13_gram315_run0 := by decide +kernel

private def box36647_13_gram315_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram315_run0.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654825481543154605285a6508681948654))).map Grid.toRows)
private def box36647_13_gram315_run8 : Option (Grid 11) := box36647_13_gram315_run8Rows.map Grid.ofRows
private theorem box36647_13_gram315_run8_eq : (box36647_13_gram315_run0.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654825481543154605285a6508681948654)) = box36647_13_gram315_run8 := by decide +kernel

private def box36647_13_gram315_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram315_run8.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654))).map Grid.toRows)
private def box36647_13_gram315_run16 : Option (Grid 11) := box36647_13_gram315_run16Rows.map Grid.ofRows
private theorem box36647_13_gram315_run16_eq : (box36647_13_gram315_run8.bind (run row36647Orientation.signs 8 0x823132802180816031602150632082105086806563848654)) = box36647_13_gram315_run16 := by decide +kernel

private def box36647_13_gram315_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram315_run16.bind (run row36647Orientation.signs 4 0x8231328021808160))).map Grid.toRows)
private def box36647_13_gram315_run24 : Option (Grid 11) := box36647_13_gram315_run24Rows.map Grid.ofRows
private theorem box36647_13_gram315_run24_eq : (box36647_13_gram315_run16.bind (run row36647Orientation.signs 4 0x8231328021808160)) = box36647_13_gram315_run24 := by decide +kernel

private theorem box36647_13_gram315_run : box36647_13_gram314_left.bind (run row36647Orientation.signs 28 0x823132802180816031602150632082105086806563848654825481543154605285a65086819486549154605285a682a68694619495648654) = box36647_13_gram315_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x823132802180816031602150632082105086806563848654825481543154605285a65086819486549154605285a682a68694619495648654 box36647_13_gram315_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x823132802180816031602150632082105086806563848654825481543154605285a6508681948654 box36647_13_gram315_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x823132802180816031602150632082105086806563848654 box36647_13_gram315_run16_eq (box36647_13_gram315_run24_eq)))

def box36647_13_gram315 : Tree 11 := .close 28 0x823132802180816031602150632082105086806563848654825481543154605285a65086819486549154605285a682a68694619495648654
private theorem box36647_13_gram315_checked : box36647_13_gram315.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram314_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram315_run (by decide +kernel)

private def box36647_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram314_right.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a650868065865481546052405285a682a6426521656194956486546154))).map Grid.toRows)
private def box36647_13_gram316_run0 : Option (Grid 11) := box36647_13_gram316_run0Rows.map Grid.ofRows
private theorem box36647_13_gram316_run0_eq : (box36647_13_gram314_right.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a650868065865481546052405285a682a6426521656194956486546154)) = box36647_13_gram316_run0 := by decide +kernel

private def box36647_13_gram316_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram316_run0.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a6508680658654815460524052))).map Grid.toRows)
private def box36647_13_gram316_run8 : Option (Grid 11) := box36647_13_gram316_run8Rows.map Grid.ofRows
private theorem box36647_13_gram316_run8_eq : (box36647_13_gram316_run0.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a6508680658654815460524052)) = box36647_13_gram316_run8 := by decide +kernel

private def box36647_13_gram316_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram316_run8.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041))).map Grid.toRows)
private def box36647_13_gram316_run16 : Option (Grid 11) := box36647_13_gram316_run16Rows.map Grid.ofRows
private theorem box36647_13_gram316_run16_eq : (box36647_13_gram316_run8.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041)) = box36647_13_gram316_run16 := by decide +kernel

private def box36647_13_gram316_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram316_run16.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654))).map Grid.toRows)
private def box36647_13_gram316_run24 : Option (Grid 11) := box36647_13_gram316_run24Rows.map Grid.ofRows
private theorem box36647_13_gram316_run24_eq : (box36647_13_gram316_run16.bind (run row36647Orientation.signs 8 0x432121a03280a09882a6a9869086806598548654)) = box36647_13_gram316_run24 := by decide +kernel

private def box36647_13_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram316_run24.bind (run row36647Orientation.signs 2 0x432121a0))).map Grid.toRows)
private def box36647_13_gram316_run32 : Option (Grid 11) := box36647_13_gram316_run32Rows.map Grid.ofRows
private theorem box36647_13_gram316_run32_eq : (box36647_13_gram316_run24.bind (run row36647Orientation.signs 2 0x432121a0)) = box36647_13_gram316_run32 := by decide +kernel

private theorem box36647_13_gram316_run : box36647_13_gram314_right.bind (run row36647Orientation.signs 34 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a650868065865481546052405285a682a6426521656194956486546154) = box36647_13_gram316_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a650868065865481546052405285a682a6426521656194956486546154 box36647_13_gram316_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a6508680658654815460524052 box36647_13_gram316_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041 box36647_13_gram316_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x432121a03280a09882a6a9869086806598548654 box36647_13_gram316_run24_eq (box36647_13_gram316_run32_eq))))

def box36647_13_gram316 : Tree 11 := .close 34 0x432121a03280a09882a6a9869086806598548654315490544382a0626052405285429041821085a650868065865481546052405285a682a6426521656194956486546154
private theorem box36647_13_gram316_checked : box36647_13_gram316.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram314_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram316_run (by decide +kernel)

def box36647_13_gram314 : Tree 11 := .split 11 0x85a6865485a6865485a686a491542154a46542655041 4 6 (-187858038704700) box36647_13_gram315 box36647_13_gram316
private theorem box36647_13_gram314_checked : box36647_13_gram314.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram313_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram314_run box36647_13_gram314_left_eq box36647_13_gram314_right_eq box36647_13_gram315_checked box36647_13_gram316_checked

private def box36647_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram313_right.bind (run row36647Orientation.signs 2 0xa4658154))).map Grid.toRows)
private def box36647_13_gram317_run0 : Option (Grid 11) := box36647_13_gram317_run0Rows.map Grid.ofRows
private theorem box36647_13_gram317_run0_eq : (box36647_13_gram313_right.bind (run row36647Orientation.signs 2 0xa4658154)) = box36647_13_gram317_run0 := by decide +kernel

private theorem box36647_13_gram317_run : box36647_13_gram313_right.bind (run row36647Orientation.signs 2 0xa4658154) = box36647_13_gram317_run0 :=
  box36647_13_gram317_run0_eq

private def box36647_13_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram317_run0 0 0 4 6 (-187858038704700) false).map Grid.toRows)
private def box36647_13_gram317_left : Option (Grid 11) := box36647_13_gram317_leftRows.map Grid.ofRows
private theorem box36647_13_gram317_left_eq : splitChild? row36647Orientation.signs box36647_13_gram317_run0 0 0 4 6 (-187858038704700) false = box36647_13_gram317_left := by decide +kernel

private def box36647_13_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram317_run0 0 0 4 6 (-187858038704700) true).map Grid.toRows)
private def box36647_13_gram317_right : Option (Grid 11) := box36647_13_gram317_rightRows.map Grid.ofRows
private theorem box36647_13_gram317_right_eq : splitChild? row36647Orientation.signs box36647_13_gram317_run0 0 0 4 6 (-187858038704700) true = box36647_13_gram317_right := by decide +kernel

private def box36647_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram317_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a621a661948654915485a686a486949564))).map Grid.toRows)
private def box36647_13_gram318_run0 : Option (Grid 11) := box36647_13_gram318_run0Rows.map Grid.ofRows
private theorem box36647_13_gram318_run0_eq : (box36647_13_gram317_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a621a661948654915485a686a486949564)) = box36647_13_gram318_run0 := by decide +kernel

private def box36647_13_gram318_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram318_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_13_gram318_run8 : Option (Grid 11) := box36647_13_gram318_run8Rows.map Grid.ofRows
private theorem box36647_13_gram318_run8_eq : (box36647_13_gram318_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6)) = box36647_13_gram318_run8 := by decide +kernel

private def box36647_13_gram318_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram318_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6))).map Grid.toRows)
private def box36647_13_gram318_run16 : Option (Grid 11) := box36647_13_gram318_run16Rows.map Grid.ofRows
private theorem box36647_13_gram318_run16_eq : (box36647_13_gram318_run8.bind (run row36647Orientation.signs 3 0x85a6865485a6)) = box36647_13_gram318_run16 := by decide +kernel

private theorem box36647_13_gram318_run : box36647_13_gram317_left.bind (run row36647Orientation.signs 19 0x85a6865485a6865485a6865485a6865485a6865485a621a661948654915485a686a486949564) = box36647_13_gram318_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x85a6865485a6865485a6865485a6865485a6865485a621a661948654915485a686a486949564 box36647_13_gram318_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x85a6865485a6865485a6865485a6865485a6865485a6 box36647_13_gram318_run8_eq (box36647_13_gram318_run16_eq))

private def box36647_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram318_run16 0 0 5 6 (144535717181143) false).map Grid.toRows)
private def box36647_13_gram318_left : Option (Grid 11) := box36647_13_gram318_leftRows.map Grid.ofRows
private theorem box36647_13_gram318_left_eq : splitChild? row36647Orientation.signs box36647_13_gram318_run16 0 0 5 6 (144535717181143) false = box36647_13_gram318_left := by decide +kernel

private def box36647_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram318_run16 0 0 5 6 (144535717181143) true).map Grid.toRows)
private def box36647_13_gram318_right : Option (Grid 11) := box36647_13_gram318_rightRows.map Grid.ofRows
private theorem box36647_13_gram318_right_eq : splitChild? row36647Orientation.signs box36647_13_gram318_run16 0 0 5 6 (144535717181143) true = box36647_13_gram318_right := by decide +kernel

private def box36647_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram318_left.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a681658065619486548254915421546052506185a682a642652165956486546152))).map Grid.toRows)
private def box36647_13_gram319_run0 : Option (Grid 11) := box36647_13_gram319_run0Rows.map Grid.ofRows
private theorem box36647_13_gram319_run0_eq : (box36647_13_gram318_left.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a681658065619486548254915421546052506185a682a642652165956486546152)) = box36647_13_gram319_run0 := by decide +kernel

private def box36647_13_gram319_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram319_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a681658065619486548254915421546052))).map Grid.toRows)
private def box36647_13_gram319_run8 : Option (Grid 11) := box36647_13_gram319_run8Rows.map Grid.ofRows
private theorem box36647_13_gram319_run8_eq : (box36647_13_gram319_run0.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a681658065619486548254915421546052)) = box36647_13_gram319_run8 := by decide +kernel

private def box36647_13_gram319_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram319_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a6))).map Grid.toRows)
private def box36647_13_gram319_run16 : Option (Grid 11) := box36647_13_gram319_run16Rows.map Grid.ofRows
private theorem box36647_13_gram319_run16_eq : (box36647_13_gram319_run8.bind (run row36647Orientation.signs 8 0x40854065508450424081405150218120821085a6)) = box36647_13_gram319_run16 := by decide +kernel

private def box36647_13_gram319_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram319_run16.bind (run row36647Orientation.signs 2 0x40854065))).map Grid.toRows)
private def box36647_13_gram319_run24 : Option (Grid 11) := box36647_13_gram319_run24Rows.map Grid.ofRows
private theorem box36647_13_gram319_run24_eq : (box36647_13_gram319_run16.bind (run row36647Orientation.signs 2 0x40854065)) = box36647_13_gram319_run24 := by decide +kernel

private theorem box36647_13_gram319_run : box36647_13_gram318_left.bind (run row36647Orientation.signs 26 0x40854065508450424081405150218120821085a681658065619486548254915421546052506185a682a642652165956486546152) = box36647_13_gram319_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40854065508450424081405150218120821085a681658065619486548254915421546052506185a682a642652165956486546152 box36647_13_gram319_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40854065508450424081405150218120821085a681658065619486548254915421546052 box36647_13_gram319_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40854065508450424081405150218120821085a6 box36647_13_gram319_run16_eq (box36647_13_gram319_run24_eq)))

def box36647_13_gram319 : Tree 11 := .close 26 0x40854065508450424081405150218120821085a681658065619486548254915421546052506185a682a642652165956486546152
private theorem box36647_13_gram319_checked : box36647_13_gram319.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram318_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram319_run (by decide +kernel)

private def box36647_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram318_right.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465a2654265956486546154506276526052))).map Grid.toRows)
private def box36647_13_gram320_run0 : Option (Grid 11) := box36647_13_gram320_run0Rows.map Grid.ofRows
private theorem box36647_13_gram320_run0_eq : (box36647_13_gram318_right.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465a2654265956486546154506276526052)) = box36647_13_gram320_run0 := by decide +kernel

private def box36647_13_gram320_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram320_run0.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465))).map Grid.toRows)
private def box36647_13_gram320_run8 : Option (Grid 11) := box36647_13_gram320_run8Rows.map Grid.ofRows
private theorem box36647_13_gram320_run8_eq : (box36647_13_gram320_run0.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465)) = box36647_13_gram320_run8 := by decide +kernel

private def box36647_13_gram320_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram320_run8.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a9869276806598548654))).map Grid.toRows)
private def box36647_13_gram320_run16 : Option (Grid 11) := box36647_13_gram320_run16Rows.map Grid.ofRows
private theorem box36647_13_gram320_run16_eq : (box36647_13_gram320_run8.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a34243823270821082a982a681a6a9869276806598548654)) = box36647_13_gram320_run16 := by decide +kernel

private def box36647_13_gram320_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram320_run16.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a342438232708210))).map Grid.toRows)
private def box36647_13_gram320_run24 : Option (Grid 11) := box36647_13_gram320_run24Rows.map Grid.ofRows
private theorem box36647_13_gram320_run24_eq : (box36647_13_gram320_run16.bind (run row36647Orientation.signs 8 0xa48282303254534143a8a342438232708210)) = box36647_13_gram320_run24 := by decide +kernel

private def box36647_13_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram320_run24.bind (run row36647Orientation.signs 1 0xa482))).map Grid.toRows)
private def box36647_13_gram320_run32 : Option (Grid 11) := box36647_13_gram320_run32Rows.map Grid.ofRows
private theorem box36647_13_gram320_run32_eq : (box36647_13_gram320_run24.bind (run row36647Orientation.signs 1 0xa482)) = box36647_13_gram320_run32 := by decide +kernel

private theorem box36647_13_gram320_run : box36647_13_gram318_right.bind (run row36647Orientation.signs 33 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465a2654265956486546154506276526052) = box36647_13_gram320_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465a2654265956486546154506276526052 box36647_13_gram320_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465 box36647_13_gram320_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa48282303254534143a8a34243823270821082a982a681a6a9869276806598548654 box36647_13_gram320_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa48282303254534143a8a342438232708210 box36647_13_gram320_run24_eq (box36647_13_gram320_run32_eq))))

def box36647_13_gram320 : Tree 11 := .close 33 0xa48282303254534143a8a34243823270821082a982a681a6a98692768065985486549254706250626052506143a885a6a465a2654265956486546154506276526052
private theorem box36647_13_gram320_checked : box36647_13_gram320.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram318_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram320_run (by decide +kernel)

def box36647_13_gram318 : Tree 11 := .split 19 0x85a6865485a6865485a6865485a6865485a6865485a621a661948654915485a686a486949564 5 6 (144535717181143) box36647_13_gram319 box36647_13_gram320
private theorem box36647_13_gram318_checked : box36647_13_gram318.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram317_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram318_run box36647_13_gram318_left_eq box36647_13_gram318_right_eq box36647_13_gram319_checked box36647_13_gram320_checked

private def box36647_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram317_right.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a6216586a46194915421a6a465426561949564))).map Grid.toRows)
private def box36647_13_gram321_run0 : Option (Grid 11) := box36647_13_gram321_run0Rows.map Grid.ofRows
private theorem box36647_13_gram321_run0_eq : (box36647_13_gram317_right.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a6216586a46194915421a6a465426561949564)) = box36647_13_gram321_run0 := by decide +kernel

private def box36647_13_gram321_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run0.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a62165))).map Grid.toRows)
private def box36647_13_gram321_run8 : Option (Grid 11) := box36647_13_gram321_run8Rows.map Grid.ofRows
private theorem box36647_13_gram321_run8_eq : (box36647_13_gram321_run0.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a62165)) = box36647_13_gram321_run8 := by decide +kernel

private def box36647_13_gram321_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run8.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a686546152))).map Grid.toRows)
private def box36647_13_gram321_run16 : Option (Grid 11) := box36647_13_gram321_run16Rows.map Grid.ofRows
private theorem box36647_13_gram321_run16_eq : (box36647_13_gram321_run8.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a686546152)) = box36647_13_gram321_run16 := by decide +kernel

private def box36647_13_gram321_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run16.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654))).map Grid.toRows)
private def box36647_13_gram321_run24 : Option (Grid 11) := box36647_13_gram321_run24Rows.map Grid.ofRows
private theorem box36647_13_gram321_run24_eq : (box36647_13_gram321_run16.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654)) = box36647_13_gram321_run24 := by decide +kernel

private def box36647_13_gram321_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run24.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654))).map Grid.toRows)
private def box36647_13_gram321_run32 : Option (Grid 11) := box36647_13_gram321_run32Rows.map Grid.ofRows
private theorem box36647_13_gram321_run32_eq : (box36647_13_gram321_run24.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654)) = box36647_13_gram321_run32 := by decide +kernel

private def box36647_13_gram321_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run32.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a6))).map Grid.toRows)
private def box36647_13_gram321_run40 : Option (Grid 11) := box36647_13_gram321_run40Rows.map Grid.ofRows
private theorem box36647_13_gram321_run40_eq : (box36647_13_gram321_run32.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a6)) = box36647_13_gram321_run40 := by decide +kernel

private def box36647_13_gram321_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run40.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065))).map Grid.toRows)
private def box36647_13_gram321_run48 : Option (Grid 11) := box36647_13_gram321_run48Rows.map Grid.ofRows
private theorem box36647_13_gram321_run48_eq : (box36647_13_gram321_run40.bind (run row36647Orientation.signs 8 0x1054408250424081806181608120821082a681a686a58065)) = box36647_13_gram321_run48 := by decide +kernel

private def box36647_13_gram321_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram321_run48.bind (run row36647Orientation.signs 4 0x1054408250424081))).map Grid.toRows)
private def box36647_13_gram321_run56 : Option (Grid 11) := box36647_13_gram321_run56Rows.map Grid.ofRows
private theorem box36647_13_gram321_run56_eq : (box36647_13_gram321_run48.bind (run row36647Orientation.signs 4 0x1054408250424081)) = box36647_13_gram321_run56 := by decide +kernel

private theorem box36647_13_gram321_run : box36647_13_gram317_right.bind (run row36647Orientation.signs 60 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a6216586a46194915421a6a465426561949564) = box36647_13_gram321_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a6216586a46194915421a6a465426561949564 box36647_13_gram321_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a62165 box36647_13_gram321_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a686546152 box36647_13_gram321_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654 box36647_13_gram321_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654 box36647_13_gram321_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a6 box36647_13_gram321_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x1054408250424081806181608120821082a681a686a58065 box36647_13_gram321_run48_eq (box36647_13_gram321_run56_eq)))))))

def box36647_13_gram321 : Tree 11 := .close 60 0x1054408250424081806181608120821082a681a686a58065815485428210806581548542821085a68065865481548542821085a680658654815485424051821085a681a680658654506185a686546052506185a68654615285a682a6865461542154425185a6216586a46194915421a6a465426561949564
private theorem box36647_13_gram321_checked : box36647_13_gram321.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram317_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram321_run (by decide +kernel)

def box36647_13_gram317 : Tree 11 := .split 2 0xa4658154 4 6 (-187858038704700) box36647_13_gram318 box36647_13_gram321
private theorem box36647_13_gram317_checked : box36647_13_gram317.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram313_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram317_run box36647_13_gram317_left_eq box36647_13_gram317_right_eq box36647_13_gram318_checked box36647_13_gram321_checked

def box36647_13_gram313 : Tree 11 := .split 4 0x43a8a465a2655062 4 5 (14568752610477) box36647_13_gram314 box36647_13_gram317
private theorem box36647_13_gram313_checked : box36647_13_gram313.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram305_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram313_run box36647_13_gram313_left_eq box36647_13_gram313_right_eq box36647_13_gram314_checked box36647_13_gram317_checked

def box36647_13_gram305 : Tree 11 := .split 2 0x42a65062 5 6 (138346814106349) box36647_13_gram306 box36647_13_gram313
private theorem box36647_13_gram305_checked : box36647_13_gram305.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram293_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram305_run box36647_13_gram305_left_eq box36647_13_gram305_right_eq box36647_13_gram306_checked box36647_13_gram313_checked

def box36647_13_gram293 : Tree 11 := .split 4 0x9864a49686946194 5 6 (125969007956762) box36647_13_gram294 box36647_13_gram305
theorem box36647_13_gram293_checked : box36647_13_gram293.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram292_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram293_run box36647_13_gram293_left_eq box36647_13_gram293_right_eq box36647_13_gram294_checked box36647_13_gram305_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
