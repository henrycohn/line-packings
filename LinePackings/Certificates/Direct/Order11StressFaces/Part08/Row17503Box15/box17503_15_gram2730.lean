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
private def box17503_15_gram2730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2634_right.bind (run row17503Orientation.signs 2 0x87a1a031))).map Grid.toRows)
private def box17503_15_gram2730_run0 : Option (Grid 11) := box17503_15_gram2730_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2730_run0_eq : (box17503_15_gram2634_right.bind (run row17503Orientation.signs 2 0x87a1a031)) = box17503_15_gram2730_run0 := by decide +kernel

private theorem box17503_15_gram2730_run : box17503_15_gram2634_right.bind (run row17503Orientation.signs 2 0x87a1a031) = box17503_15_gram2730_run0 :=
  box17503_15_gram2730_run0_eq

private def box17503_15_gram2730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2730_run0 0 0 8 10 (-29194608781758) false).map Grid.toRows)
private def box17503_15_gram2730_left : Option (Grid 11) := box17503_15_gram2730_leftRows.map Grid.ofRows
private theorem box17503_15_gram2730_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2730_run0 0 0 8 10 (-29194608781758) false = box17503_15_gram2730_left := by decide +kernel

private def box17503_15_gram2730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2730_run0 0 0 8 10 (-29194608781758) true).map Grid.toRows)
private def box17503_15_gram2730_right : Option (Grid 11) := box17503_15_gram2730_rightRows.map Grid.ofRows
private theorem box17503_15_gram2730_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2730_run0 0 0 8 10 (-29194608781758) true = box17503_15_gram2730_right := by decide +kernel

private def box17503_15_gram2731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2730_left.bind (run row17503Orientation.signs 8 0x938191a451a454a1a94191a851a851a487a1))).map Grid.toRows)
private def box17503_15_gram2731_run0 : Option (Grid 11) := box17503_15_gram2731_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2731_run0_eq : (box17503_15_gram2730_left.bind (run row17503Orientation.signs 8 0x938191a451a454a1a94191a851a851a487a1)) = box17503_15_gram2731_run0 := by decide +kernel

private def box17503_15_gram2731_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2731_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_15_gram2731_run8 : Option (Grid 11) := box17503_15_gram2731_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2731_run8_eq : (box17503_15_gram2731_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_15_gram2731_run8 := by decide +kernel

private theorem box17503_15_gram2731_run : box17503_15_gram2730_left.bind (run row17503Orientation.signs 9 0x938191a451a454a1a94191a851a851a487a1) = box17503_15_gram2731_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938191a451a454a1a94191a851a851a487a1 box17503_15_gram2731_run0_eq (box17503_15_gram2731_run8_eq)

private def box17503_15_gram2731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2731_run8 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram2731_left : Option (Grid 11) := box17503_15_gram2731_leftRows.map Grid.ofRows
private theorem box17503_15_gram2731_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2731_run8 0 0 1 8 (177226635255925) false = box17503_15_gram2731_left := by decide +kernel

private def box17503_15_gram2731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2731_run8 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram2731_right : Option (Grid 11) := box17503_15_gram2731_rightRows.map Grid.ofRows
private theorem box17503_15_gram2731_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2731_run8 0 0 1 8 (177226635255925) true = box17503_15_gram2731_right := by decide +kernel

private def box17503_15_gram2732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2731_left.bind (run row17503Orientation.signs 8 0x84a3a183a943a371718393a887a34381a371a94184a0718340a1a0818031))).map Grid.toRows)
private def box17503_15_gram2732_run0 : Option (Grid 11) := box17503_15_gram2732_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2732_run0_eq : (box17503_15_gram2731_left.bind (run row17503Orientation.signs 8 0x84a3a183a943a371718393a887a34381a371a94184a0718340a1a0818031)) = box17503_15_gram2732_run0 := by decide +kernel

private def box17503_15_gram2732_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2732_run0.bind (run row17503Orientation.signs 7 0x84a3a183a943a371718393a887a3))).map Grid.toRows)
private def box17503_15_gram2732_run8 : Option (Grid 11) := box17503_15_gram2732_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2732_run8_eq : (box17503_15_gram2732_run0.bind (run row17503Orientation.signs 7 0x84a3a183a943a371718393a887a3)) = box17503_15_gram2732_run8 := by decide +kernel

private theorem box17503_15_gram2732_run : box17503_15_gram2731_left.bind (run row17503Orientation.signs 15 0x84a3a183a943a371718393a887a34381a371a94184a0718340a1a0818031) = box17503_15_gram2732_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x84a3a183a943a371718393a887a34381a371a94184a0718340a1a0818031 box17503_15_gram2732_run0_eq (box17503_15_gram2732_run8_eq)

private def box17503_15_gram2732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2732_run8 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2732_left : Option (Grid 11) := box17503_15_gram2732_leftRows.map Grid.ofRows
private theorem box17503_15_gram2732_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2732_run8 0 0 8 10 (-41473249224938) false = box17503_15_gram2732_left := by decide +kernel

private def box17503_15_gram2732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2732_run8 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2732_right : Option (Grid 11) := box17503_15_gram2732_rightRows.map Grid.ofRows
private theorem box17503_15_gram2732_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2732_run8 0 0 8 10 (-41473249224938) true = box17503_15_gram2732_right := by decide +kernel

private def box17503_15_gram2733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2732_left.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a893a853a891a851a8a183718387a184a1))).map Grid.toRows)
private def box17503_15_gram2733_run0 : Option (Grid 11) := box17503_15_gram2733_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2733_run0_eq : (box17503_15_gram2732_left.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a893a853a891a851a8a183718387a184a1)) = box17503_15_gram2733_run0 := by decide +kernel

private def box17503_15_gram2733_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_run0.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a8))).map Grid.toRows)
private def box17503_15_gram2733_run8 : Option (Grid 11) := box17503_15_gram2733_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2733_run8_eq : (box17503_15_gram2733_run0.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a8)) = box17503_15_gram2733_run8 := by decide +kernel

private def box17503_15_gram2733_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_run8.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a3))).map Grid.toRows)
private def box17503_15_gram2733_run16 : Option (Grid 11) := box17503_15_gram2733_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2733_run16_eq : (box17503_15_gram2733_run8.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a3)) = box17503_15_gram2733_run16 := by decide +kernel

private def box17503_15_gram2733_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_run16.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a47183))).map Grid.toRows)
private def box17503_15_gram2733_run24 : Option (Grid 11) := box17503_15_gram2733_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2733_run24_eq : (box17503_15_gram2733_run16.bind (run row17503Orientation.signs 8 0x91a451a487a354a1a3717251a03151a47183)) = box17503_15_gram2733_run24 := by decide +kernel

private def box17503_15_gram2733_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_run24.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram2733_run32 : Option (Grid 11) := box17503_15_gram2733_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2733_run32_eq : (box17503_15_gram2733_run24.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram2733_run32 := by decide +kernel

private theorem box17503_15_gram2733_run : box17503_15_gram2732_left.bind (run row17503Orientation.signs 33 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a893a853a891a851a8a183718387a184a1) = box17503_15_gram2733_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a893a853a891a851a8a183718387a184a1 box17503_15_gram2733_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a8 box17503_15_gram2733_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a3 box17503_15_gram2733_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x91a451a487a354a1a3717251a03151a47183 box17503_15_gram2733_run24_eq (box17503_15_gram2733_run32_eq))))

private def box17503_15_gram2733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2733_run32 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2733_left : Option (Grid 11) := box17503_15_gram2733_leftRows.map Grid.ofRows
private theorem box17503_15_gram2733_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2733_run32 0 0 1 8 (165292165390749) false = box17503_15_gram2733_left := by decide +kernel

private def box17503_15_gram2733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2733_run32 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2733_right : Option (Grid 11) := box17503_15_gram2733_rightRows.map Grid.ofRows
private theorem box17503_15_gram2733_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2733_run32 0 0 1 8 (165292165390749) true = box17503_15_gram2733_right := by decide +kernel

private def box17503_15_gram2734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_left.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083a94384a140a197814381a08170818031))).map Grid.toRows)
private def box17503_15_gram2734_run0 : Option (Grid 11) := box17503_15_gram2734_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run0_eq : (box17503_15_gram2733_left.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083a94384a140a197814381a08170818031)) = box17503_15_gram2734_run0 := by decide +kernel

private def box17503_15_gram2734_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run0.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083))).map Grid.toRows)
private def box17503_15_gram2734_run8 : Option (Grid 11) := box17503_15_gram2734_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run8_eq : (box17503_15_gram2734_run0.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083)) = box17503_15_gram2734_run8 := by decide +kernel

private def box17503_15_gram2734_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run8.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a8))).map Grid.toRows)
private def box17503_15_gram2734_run16 : Option (Grid 11) := box17503_15_gram2734_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run16_eq : (box17503_15_gram2734_run8.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a8)) = box17503_15_gram2734_run16 := by decide +kernel

private def box17503_15_gram2734_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run16.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251))).map Grid.toRows)
private def box17503_15_gram2734_run24 : Option (Grid 11) := box17503_15_gram2734_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run24_eq : (box17503_15_gram2734_run16.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251)) = box17503_15_gram2734_run24 := by decide +kernel

private def box17503_15_gram2734_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run24.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183))).map Grid.toRows)
private def box17503_15_gram2734_run32 : Option (Grid 11) := box17503_15_gram2734_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run32_eq : (box17503_15_gram2734_run24.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183)) = box17503_15_gram2734_run32 := by decide +kernel

private def box17503_15_gram2734_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run32.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a8))).map Grid.toRows)
private def box17503_15_gram2734_run40 : Option (Grid 11) := box17503_15_gram2734_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run40_eq : (box17503_15_gram2734_run32.bind (run row17503Orientation.signs 8 0x905295329271726190315031329091802130321032a997a893a8)) = box17503_15_gram2734_run40 := by decide +kernel

private def box17503_15_gram2734_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2734_run40.bind (run row17503Orientation.signs 5 0x90529532927172619031))).map Grid.toRows)
private def box17503_15_gram2734_run48 : Option (Grid 11) := box17503_15_gram2734_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2734_run48_eq : (box17503_15_gram2734_run40.bind (run row17503Orientation.signs 5 0x90529532927172619031)) = box17503_15_gram2734_run48 := by decide +kernel

private theorem box17503_15_gram2734_run : box17503_15_gram2733_left.bind (run row17503Orientation.signs 53 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083a94384a140a197814381a08170818031) = box17503_15_gram2734_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083a94384a140a197814381a08170818031 box17503_15_gram2734_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083 box17503_15_gram2734_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a8 box17503_15_gram2734_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251 box17503_15_gram2734_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183 box17503_15_gram2734_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x905295329271726190315031329091802130321032a997a893a8 box17503_15_gram2734_run40_eq (box17503_15_gram2734_run48_eq))))))

def box17503_15_gram2734 : Tree 11 := .close 53 0x905295329271726190315031329091802130321032a997a893a853a851a890a891a451a4619454a3a183a9436152905243816571a3719271a251725150316480217064a997a895a893a851a850a886a7a69791a484a371837083a94384a140a197814381a08170818031
private theorem box17503_15_gram2734_checked : box17503_15_gram2734.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2733_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2734_run (by decide +kernel)

private def box17503_15_gram2735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2733_right.bind (run row17503Orientation.signs 8 0x905250819271725190315031217097a895a875a893a891a851a891a47083a94387a170a1a3814381a08184518031))).map Grid.toRows)
private def box17503_15_gram2735_run0 : Option (Grid 11) := box17503_15_gram2735_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2735_run0_eq : (box17503_15_gram2733_right.bind (run row17503Orientation.signs 8 0x905250819271725190315031217097a895a875a893a891a851a891a47083a94387a170a1a3814381a08184518031)) = box17503_15_gram2735_run0 := by decide +kernel

private def box17503_15_gram2735_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2735_run0.bind (run row17503Orientation.signs 8 0x905250819271725190315031217097a895a875a893a891a851a891a47083))).map Grid.toRows)
private def box17503_15_gram2735_run8 : Option (Grid 11) := box17503_15_gram2735_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2735_run8_eq : (box17503_15_gram2735_run0.bind (run row17503Orientation.signs 8 0x905250819271725190315031217097a895a875a893a891a851a891a47083)) = box17503_15_gram2735_run8 := by decide +kernel

private def box17503_15_gram2735_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2735_run8.bind (run row17503Orientation.signs 7 0x9052508192717251903150312170))).map Grid.toRows)
private def box17503_15_gram2735_run16 : Option (Grid 11) := box17503_15_gram2735_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2735_run16_eq : (box17503_15_gram2735_run8.bind (run row17503Orientation.signs 7 0x9052508192717251903150312170)) = box17503_15_gram2735_run16 := by decide +kernel

private theorem box17503_15_gram2735_run : box17503_15_gram2733_right.bind (run row17503Orientation.signs 23 0x905250819271725190315031217097a895a875a893a891a851a891a47083a94387a170a1a3814381a08184518031) = box17503_15_gram2735_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905250819271725190315031217097a895a875a893a891a851a891a47083a94387a170a1a3814381a08184518031 box17503_15_gram2735_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905250819271725190315031217097a895a875a893a891a851a891a47083 box17503_15_gram2735_run8_eq (box17503_15_gram2735_run16_eq))

def box17503_15_gram2735 : Tree 11 := .close 23 0x905250819271725190315031217097a895a875a893a891a851a891a47083a94387a170a1a3814381a08184518031
private theorem box17503_15_gram2735_checked : box17503_15_gram2735.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2733_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2735_run (by decide +kernel)

def box17503_15_gram2733 : Tree 11 := .split 33 0x91a451a487a354a1a3717251a03151a4718384a154a193a853a851a851a487a395a384a3a183a94354a14381a371503175a893a853a891a851a8a183718387a184a1 1 8 (165292165390749) box17503_15_gram2734 box17503_15_gram2735
private theorem box17503_15_gram2733_checked : box17503_15_gram2733.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2732_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2733_run box17503_15_gram2733_left_eq box17503_15_gram2733_right_eq box17503_15_gram2734_checked box17503_15_gram2735_checked

private def box17503_15_gram2736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2732_right.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a15081a37151a4718354a175a851a887a3))).map Grid.toRows)
private def box17503_15_gram2736_run0 : Option (Grid 11) := box17503_15_gram2736_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2736_run0_eq : (box17503_15_gram2732_right.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a15081a37151a4718354a175a851a887a3)) = box17503_15_gram2736_run0 := by decide +kernel

private def box17503_15_gram2736_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2736_run0.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a1))).map Grid.toRows)
private def box17503_15_gram2736_run8 : Option (Grid 11) := box17503_15_gram2736_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2736_run8_eq : (box17503_15_gram2736_run0.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a1)) = box17503_15_gram2736_run8 := by decide +kernel

private def box17503_15_gram2736_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2736_run8.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a8))).map Grid.toRows)
private def box17503_15_gram2736_run16 : Option (Grid 11) := box17503_15_gram2736_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2736_run16_eq : (box17503_15_gram2736_run8.bind (run row17503Orientation.signs 8 0x503151a454a151a4a18354a1a37193a853a8)) = box17503_15_gram2736_run16 := by decide +kernel

private def box17503_15_gram2736_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2736_run16.bind (run row17503Orientation.signs 1 0x5031))).map Grid.toRows)
private def box17503_15_gram2736_run24 : Option (Grid 11) := box17503_15_gram2736_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2736_run24_eq : (box17503_15_gram2736_run16.bind (run row17503Orientation.signs 1 0x5031)) = box17503_15_gram2736_run24 := by decide +kernel

private theorem box17503_15_gram2736_run : box17503_15_gram2732_right.bind (run row17503Orientation.signs 25 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a15081a37151a4718354a175a851a887a3) = box17503_15_gram2736_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a15081a37151a4718354a175a851a887a3 box17503_15_gram2736_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a1 box17503_15_gram2736_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x503151a454a151a4a18354a1a37193a853a8 box17503_15_gram2736_run16_eq (box17503_15_gram2736_run24_eq)))

private def box17503_15_gram2736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2736_run24 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2736_left : Option (Grid 11) := box17503_15_gram2736_leftRows.map Grid.ofRows
private theorem box17503_15_gram2736_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2736_run24 0 0 1 8 (165292165390749) false = box17503_15_gram2736_left := by decide +kernel

private def box17503_15_gram2736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2736_run24 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2736_right : Option (Grid 11) := box17503_15_gram2736_rightRows.map Grid.ofRows
private theorem box17503_15_gram2736_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2736_run24 0 0 1 8 (165292165390749) true = box17503_15_gram2736_right := by decide +kernel

private def box17503_15_gram2737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2736_left.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8a1837183a083a94384a14381a0818031))).map Grid.toRows)
private def box17503_15_gram2737_run0 : Option (Grid 11) := box17503_15_gram2737_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run0_eq : (box17503_15_gram2736_left.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8a1837183a083a94384a14381a0818031)) = box17503_15_gram2737_run0 := by decide +kernel

private def box17503_15_gram2737_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run0.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2737_run8 : Option (Grid 11) := box17503_15_gram2737_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run8_eq : (box17503_15_gram2737_run0.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8)) = box17503_15_gram2737_run8 := by decide +kernel

private def box17503_15_gram2737_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run8.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a1))).map Grid.toRows)
private def box17503_15_gram2737_run16 : Option (Grid 11) := box17503_15_gram2737_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run16_eq : (box17503_15_gram2737_run8.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a1)) = box17503_15_gram2737_run16 := by decide +kernel

private def box17503_15_gram2737_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run16.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a4))).map Grid.toRows)
private def box17503_15_gram2737_run24 : Option (Grid 11) := box17503_15_gram2737_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run24_eq : (box17503_15_gram2737_run16.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a4)) = box17503_15_gram2737_run24 := by decide +kernel

private def box17503_15_gram2737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run24.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a251))).map Grid.toRows)
private def box17503_15_gram2737_run32 : Option (Grid 11) := box17503_15_gram2737_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run32_eq : (box17503_15_gram2737_run24.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a251)) = box17503_15_gram2737_run32 := by decide +kernel

private def box17503_15_gram2737_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run32.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943))).map Grid.toRows)
private def box17503_15_gram2737_run40 : Option (Grid 11) := box17503_15_gram2737_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run40_eq : (box17503_15_gram2737_run32.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943)) = box17503_15_gram2737_run40 := by decide +kernel

private def box17503_15_gram2737_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run40.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a8))).map Grid.toRows)
private def box17503_15_gram2737_run48 : Option (Grid 11) := box17503_15_gram2737_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run48_eq : (box17503_15_gram2737_run40.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a8)) = box17503_15_gram2737_run48 := by decide +kernel

private def box17503_15_gram2737_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run48.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a371927172515031))).map Grid.toRows)
private def box17503_15_gram2737_run56 : Option (Grid 11) := box17503_15_gram2737_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run56_eq : (box17503_15_gram2737_run48.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a371927172515031)) = box17503_15_gram2737_run56 := by decide +kernel

private def box17503_15_gram2737_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run56.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a3))).map Grid.toRows)
private def box17503_15_gram2737_run64 : Option (Grid 11) := box17503_15_gram2737_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run64_eq : (box17503_15_gram2737_run56.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a3)) = box17503_15_gram2737_run64 := by decide +kernel

private def box17503_15_gram2737_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run64.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a8))).map Grid.toRows)
private def box17503_15_gram2737_run72 : Option (Grid 11) := box17503_15_gram2737_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run72_eq : (box17503_15_gram2737_run64.bind (run row17503Orientation.signs 8 0x9532539192513290927021709130952097a895a893a890a8)) = box17503_15_gram2737_run72 := by decide +kernel

private def box17503_15_gram2737_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2737_run72.bind (run row17503Orientation.signs 4 0x9532539192513290))).map Grid.toRows)
private def box17503_15_gram2737_run80 : Option (Grid 11) := box17503_15_gram2737_run80Rows.map Grid.ofRows
private theorem box17503_15_gram2737_run80_eq : (box17503_15_gram2737_run72.bind (run row17503Orientation.signs 4 0x9532539192513290)) = box17503_15_gram2737_run80 := by decide +kernel

private theorem box17503_15_gram2737_run : box17503_15_gram2736_left.bind (run row17503Orientation.signs 84 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8a1837183a083a94384a14381a0818031) = box17503_15_gram2737_run80 :=
  run_from_eq row17503Orientation.signs 8 76 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8a1837183a083a94384a14381a0818031 box17503_15_gram2737_run0_eq (run_from_eq row17503Orientation.signs 8 68 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8 box17503_15_gram2737_run8_eq (run_from_eq row17503Orientation.signs 8 60 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a1 box17503_15_gram2737_run16_eq (run_from_eq row17503Orientation.signs 8 52 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a4 box17503_15_gram2737_run24_eq (run_from_eq row17503Orientation.signs 8 44 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a251 box17503_15_gram2737_run32_eq (run_from_eq row17503Orientation.signs 8 36 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943 box17503_15_gram2737_run40_eq (run_from_eq row17503Orientation.signs 8 28 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a8 box17503_15_gram2737_run48_eq (run_from_eq row17503Orientation.signs 8 20 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a371927172515031 box17503_15_gram2737_run56_eq (run_from_eq row17503Orientation.signs 8 12 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a3 box17503_15_gram2737_run64_eq (run_from_eq row17503Orientation.signs 8 4 0x9532539192513290927021709130952097a895a893a890a8 box17503_15_gram2737_run72_eq (box17503_15_gram2737_run80_eq))))))))))

def box17503_15_gram2737 : Tree 11 := .close 84 0x9532539192513290927021709130952097a895a893a890a870a850a85198a098928591a451a495a354a3a94390524381a37192717251503182a08490a9809180217097a895a893a853a890a891a451a4718390837083a943905284a154a140a14381a3719271a25172515031217097a895a875a851a891a451a487a395a3a1837083a94384a154a14381a3717251215093a851a870a850a8a1837183a083a94384a14381a0818031
private theorem box17503_15_gram2737_checked : box17503_15_gram2737.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2736_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2737_run (by decide +kernel)

private def box17503_15_gram2738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2736_right.bind (run row17503Orientation.signs 6 0x108551a454a151a8a183a381))).map Grid.toRows)
private def box17503_15_gram2738_run0 : Option (Grid 11) := box17503_15_gram2738_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2738_run0_eq : (box17503_15_gram2736_right.bind (run row17503Orientation.signs 6 0x108551a454a151a8a183a381)) = box17503_15_gram2738_run0 := by decide +kernel

private theorem box17503_15_gram2738_run : box17503_15_gram2736_right.bind (run row17503Orientation.signs 6 0x108551a454a151a8a183a381) = box17503_15_gram2738_run0 :=
  box17503_15_gram2738_run0_eq

def box17503_15_gram2738 : Tree 11 := .close 6 0x108551a454a151a8a183a381
private theorem box17503_15_gram2738_checked : box17503_15_gram2738.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2736_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2738_run (by decide +kernel)

def box17503_15_gram2736 : Tree 11 := .split 25 0x503151a454a151a4a18354a1a37193a853a851a851a4a183718354a151a487a354a15081a37151a4718354a175a851a887a3 1 8 (165292165390749) box17503_15_gram2737 box17503_15_gram2738
private theorem box17503_15_gram2736_checked : box17503_15_gram2736.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2732_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2736_run box17503_15_gram2736_left_eq box17503_15_gram2736_right_eq box17503_15_gram2737_checked box17503_15_gram2738_checked

def box17503_15_gram2732 : Tree 11 := .split 15 0x84a3a183a943a371718393a887a34381a371a94184a0718340a1a0818031 8 10 (-41473249224938) box17503_15_gram2733 box17503_15_gram2736
private theorem box17503_15_gram2732_checked : box17503_15_gram2732.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2731_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2732_run box17503_15_gram2732_left_eq box17503_15_gram2732_right_eq box17503_15_gram2733_checked box17503_15_gram2736_checked

private def box17503_15_gram2739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2731_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2739_run0 : Option (Grid 11) := box17503_15_gram2739_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2739_run0_eq : (box17503_15_gram2731_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2739_run0 := by decide +kernel

private theorem box17503_15_gram2739_run : box17503_15_gram2731_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2739_run0 :=
  box17503_15_gram2739_run0_eq

def box17503_15_gram2739 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2739_checked : box17503_15_gram2739.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2731_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2739_run (by decide +kernel)

def box17503_15_gram2731 : Tree 11 := .split 9 0x938191a451a454a1a94191a851a851a487a1 1 8 (177226635255925) box17503_15_gram2732 box17503_15_gram2739
private theorem box17503_15_gram2731_checked : box17503_15_gram2731.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2730_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2731_run box17503_15_gram2731_left_eq box17503_15_gram2731_right_eq box17503_15_gram2732_checked box17503_15_gram2739_checked

private def box17503_15_gram2740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2730_right.bind (run row17503Orientation.signs 5 0x51a454a151a4518353a8))).map Grid.toRows)
private def box17503_15_gram2740_run0 : Option (Grid 11) := box17503_15_gram2740_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2740_run0_eq : (box17503_15_gram2730_right.bind (run row17503Orientation.signs 5 0x51a454a151a4518353a8)) = box17503_15_gram2740_run0 := by decide +kernel

private theorem box17503_15_gram2740_run : box17503_15_gram2730_right.bind (run row17503Orientation.signs 5 0x51a454a151a4518353a8) = box17503_15_gram2740_run0 :=
  box17503_15_gram2740_run0_eq

private def box17503_15_gram2740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2740_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram2740_left : Option (Grid 11) := box17503_15_gram2740_leftRows.map Grid.ofRows
private theorem box17503_15_gram2740_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2740_run0 0 0 1 8 (177226635255925) false = box17503_15_gram2740_left := by decide +kernel

private def box17503_15_gram2740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2740_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram2740_right : Option (Grid 11) := box17503_15_gram2740_rightRows.map Grid.ofRows
private theorem box17503_15_gram2740_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2740_run0 0 0 1 8 (177226635255925) true = box17503_15_gram2740_right := by decide +kernel

private def box17503_15_gram2741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2740_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram2741_run0 : Option (Grid 11) := box17503_15_gram2741_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2741_run0_eq : (box17503_15_gram2740_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram2741_run0 := by decide +kernel

private theorem box17503_15_gram2741_run : box17503_15_gram2740_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram2741_run0 :=
  box17503_15_gram2741_run0_eq

private def box17503_15_gram2741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2741_run0 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram2741_left : Option (Grid 11) := box17503_15_gram2741_leftRows.map Grid.ofRows
private theorem box17503_15_gram2741_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2741_run0 0 0 1 10 (188816934543098) false = box17503_15_gram2741_left := by decide +kernel

private def box17503_15_gram2741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2741_run0 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram2741_right : Option (Grid 11) := box17503_15_gram2741_rightRows.map Grid.ofRows
private theorem box17503_15_gram2741_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2741_run0 0 0 1 10 (188816934543098) true = box17503_15_gram2741_right := by decide +kernel

private def box17503_15_gram2742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2741_left.bind (run row17503Orientation.signs 8 0x51a454a1508151a4518354a1538151a454a1))).map Grid.toRows)
private def box17503_15_gram2742_run0 : Option (Grid 11) := box17503_15_gram2742_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2742_run0_eq : (box17503_15_gram2741_left.bind (run row17503Orientation.signs 8 0x51a454a1508151a4518354a1538151a454a1)) = box17503_15_gram2742_run0 := by decide +kernel

private def box17503_15_gram2742_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2742_run0.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_15_gram2742_run8 : Option (Grid 11) := box17503_15_gram2742_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2742_run8_eq : (box17503_15_gram2742_run0.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_15_gram2742_run8 := by decide +kernel

private theorem box17503_15_gram2742_run : box17503_15_gram2741_left.bind (run row17503Orientation.signs 9 0x51a454a1508151a4518354a1538151a454a1) = box17503_15_gram2742_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51a454a1508151a4518354a1538151a454a1 box17503_15_gram2742_run0_eq (box17503_15_gram2742_run8_eq)

private def box17503_15_gram2742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2742_run8 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram2742_left : Option (Grid 11) := box17503_15_gram2742_leftRows.map Grid.ofRows
private theorem box17503_15_gram2742_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2742_run8 0 0 8 10 (-16915968338578) false = box17503_15_gram2742_left := by decide +kernel

private def box17503_15_gram2742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2742_run8 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram2742_right : Option (Grid 11) := box17503_15_gram2742_rightRows.map Grid.ofRows
private theorem box17503_15_gram2742_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2742_run8 0 0 8 10 (-16915968338578) true = box17503_15_gram2742_right := by decide +kernel

private def box17503_15_gram2743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2742_left.bind (run row17503Orientation.signs 7 0xa941903184a591a4938195a891a8))).map Grid.toRows)
private def box17503_15_gram2743_run0 : Option (Grid 11) := box17503_15_gram2743_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2743_run0_eq : (box17503_15_gram2742_left.bind (run row17503Orientation.signs 7 0xa941903184a591a4938195a891a8)) = box17503_15_gram2743_run0 := by decide +kernel

private theorem box17503_15_gram2743_run : box17503_15_gram2742_left.bind (run row17503Orientation.signs 7 0xa941903184a591a4938195a891a8) = box17503_15_gram2743_run0 :=
  box17503_15_gram2743_run0_eq

private def box17503_15_gram2743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2743_run0 0 0 1 8 (165292165390749) false).map Grid.toRows)
private def box17503_15_gram2743_left : Option (Grid 11) := box17503_15_gram2743_leftRows.map Grid.ofRows
private theorem box17503_15_gram2743_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2743_run0 0 0 1 8 (165292165390749) false = box17503_15_gram2743_left := by decide +kernel

private def box17503_15_gram2743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2743_run0 0 0 1 8 (165292165390749) true).map Grid.toRows)
private def box17503_15_gram2743_right : Option (Grid 11) := box17503_15_gram2743_rightRows.map Grid.ofRows
private theorem box17503_15_gram2743_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2743_run0 0 0 1 8 (165292165390749) true = box17503_15_gram2743_right := by decide +kernel

private def box17503_15_gram2744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2743_left.bind (run row17503Orientation.signs 8 0x82a0215093a851a47183a94354a14381a251503193a851a870a887a3a083a381a08150818031))).map Grid.toRows)
private def box17503_15_gram2744_run0 : Option (Grid 11) := box17503_15_gram2744_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2744_run0_eq : (box17503_15_gram2743_left.bind (run row17503Orientation.signs 8 0x82a0215093a851a47183a94354a14381a251503193a851a870a887a3a083a381a08150818031)) = box17503_15_gram2744_run0 := by decide +kernel

private def box17503_15_gram2744_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2744_run0.bind (run row17503Orientation.signs 8 0x82a0215093a851a47183a94354a14381a251503193a8))).map Grid.toRows)
private def box17503_15_gram2744_run8 : Option (Grid 11) := box17503_15_gram2744_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2744_run8_eq : (box17503_15_gram2744_run0.bind (run row17503Orientation.signs 8 0x82a0215093a851a47183a94354a14381a251503193a8)) = box17503_15_gram2744_run8 := by decide +kernel

private def box17503_15_gram2744_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2744_run8.bind (run row17503Orientation.signs 3 0x82a0215093a8))).map Grid.toRows)
private def box17503_15_gram2744_run16 : Option (Grid 11) := box17503_15_gram2744_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2744_run16_eq : (box17503_15_gram2744_run8.bind (run row17503Orientation.signs 3 0x82a0215093a8)) = box17503_15_gram2744_run16 := by decide +kernel

private theorem box17503_15_gram2744_run : box17503_15_gram2743_left.bind (run row17503Orientation.signs 19 0x82a0215093a851a47183a94354a14381a251503193a851a870a887a3a083a381a08150818031) = box17503_15_gram2744_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x82a0215093a851a47183a94354a14381a251503193a851a870a887a3a083a381a08150818031 box17503_15_gram2744_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x82a0215093a851a47183a94354a14381a251503193a8 box17503_15_gram2744_run8_eq (box17503_15_gram2744_run16_eq))

private def box17503_15_gram2744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2744_run16 0 0 1 10 (182677614321508) false).map Grid.toRows)
private def box17503_15_gram2744_left : Option (Grid 11) := box17503_15_gram2744_leftRows.map Grid.ofRows
private theorem box17503_15_gram2744_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2744_run16 0 0 1 10 (182677614321508) false = box17503_15_gram2744_left := by decide +kernel

private def box17503_15_gram2744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2744_run16 0 0 1 10 (182677614321508) true).map Grid.toRows)
private def box17503_15_gram2744_right : Option (Grid 11) := box17503_15_gram2744_rightRows.map Grid.ofRows
private theorem box17503_15_gram2744_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2744_run16 0 0 1 10 (182677614321508) true = box17503_15_gram2744_right := by decide +kernel

private def box17503_15_gram2745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2744_left.bind (run row17503Orientation.signs 8 0x809440939052508193a890a8928551a4a943954354a1538143814051503182a051a851a484a154a1a081a251))).map Grid.toRows)
private def box17503_15_gram2745_run0 : Option (Grid 11) := box17503_15_gram2745_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2745_run0_eq : (box17503_15_gram2744_left.bind (run row17503Orientation.signs 8 0x809440939052508193a890a8928551a4a943954354a1538143814051503182a051a851a484a154a1a081a251)) = box17503_15_gram2745_run0 := by decide +kernel

private def box17503_15_gram2745_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2745_run0.bind (run row17503Orientation.signs 8 0x809440939052508193a890a8928551a4a943954354a1538143814051))).map Grid.toRows)
private def box17503_15_gram2745_run8 : Option (Grid 11) := box17503_15_gram2745_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2745_run8_eq : (box17503_15_gram2745_run0.bind (run row17503Orientation.signs 8 0x809440939052508193a890a8928551a4a943954354a1538143814051)) = box17503_15_gram2745_run8 := by decide +kernel

private def box17503_15_gram2745_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2745_run8.bind (run row17503Orientation.signs 6 0x809440939052508193a890a8))).map Grid.toRows)
private def box17503_15_gram2745_run16 : Option (Grid 11) := box17503_15_gram2745_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2745_run16_eq : (box17503_15_gram2745_run8.bind (run row17503Orientation.signs 6 0x809440939052508193a890a8)) = box17503_15_gram2745_run16 := by decide +kernel

private theorem box17503_15_gram2745_run : box17503_15_gram2744_left.bind (run row17503Orientation.signs 22 0x809440939052508193a890a8928551a4a943954354a1538143814051503182a051a851a484a154a1a081a251) = box17503_15_gram2745_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809440939052508193a890a8928551a4a943954354a1538143814051503182a051a851a484a154a1a081a251 box17503_15_gram2745_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809440939052508193a890a8928551a4a943954354a1538143814051 box17503_15_gram2745_run8_eq (box17503_15_gram2745_run16_eq))

def box17503_15_gram2745 : Tree 11 := .close 22 0x809440939052508193a890a8928551a4a943954354a1538143814051503182a051a851a484a154a1a081a251
private theorem box17503_15_gram2745_checked : box17503_15_gram2745.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2744_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2745_run (by decide +kernel)

private def box17503_15_gram2746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2744_right.bind (run row17503Orientation.signs 8 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a451a471837083a94387a175a154a1a381))).map Grid.toRows)
private def box17503_15_gram2746_run0 : Option (Grid 11) := box17503_15_gram2746_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2746_run0_eq : (box17503_15_gram2744_right.bind (run row17503Orientation.signs 8 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a451a471837083a94387a175a154a1a381)) = box17503_15_gram2746_run0 := by decide +kernel

private def box17503_15_gram2746_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2746_run0.bind (run row17503Orientation.signs 8 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a4))).map Grid.toRows)
private def box17503_15_gram2746_run8 : Option (Grid 11) := box17503_15_gram2746_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2746_run8_eq : (box17503_15_gram2746_run0.bind (run row17503Orientation.signs 8 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a4)) = box17503_15_gram2746_run8 := by decide +kernel

private def box17503_15_gram2746_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2746_run8.bind (run row17503Orientation.signs 8 0x904390529581438150819271845143517251405150312170))).map Grid.toRows)
private def box17503_15_gram2746_run16 : Option (Grid 11) := box17503_15_gram2746_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2746_run16_eq : (box17503_15_gram2746_run8.bind (run row17503Orientation.signs 8 0x904390529581438150819271845143517251405150312170)) = box17503_15_gram2746_run16 := by decide +kernel

private def box17503_15_gram2746_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2746_run16.bind (run row17503Orientation.signs 4 0x9043905295814381))).map Grid.toRows)
private def box17503_15_gram2746_run24 : Option (Grid 11) := box17503_15_gram2746_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2746_run24_eq : (box17503_15_gram2746_run16.bind (run row17503Orientation.signs 4 0x9043905295814381)) = box17503_15_gram2746_run24 := by decide +kernel

private theorem box17503_15_gram2746_run : box17503_15_gram2744_right.bind (run row17503Orientation.signs 28 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a451a471837083a94387a175a154a1a381) = box17503_15_gram2746_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a451a471837083a94387a175a154a1a381 box17503_15_gram2746_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a4 box17503_15_gram2746_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x904390529581438150819271845143517251405150312170 box17503_15_gram2746_run16_eq (box17503_15_gram2746_run24_eq)))

def box17503_15_gram2746 : Tree 11 := .close 28 0x90439052958143815081927184514351725140515031217097a875a893a853a851a890a8728591a451a471837083a94387a175a154a1a381
private theorem box17503_15_gram2746_checked : box17503_15_gram2746.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2744_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2746_run (by decide +kernel)

def box17503_15_gram2744 : Tree 11 := .split 19 0x82a0215093a851a47183a94354a14381a251503193a851a870a887a3a083a381a08150818031 1 10 (182677614321508) box17503_15_gram2745 box17503_15_gram2746
private theorem box17503_15_gram2744_checked : box17503_15_gram2744.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2743_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2744_run box17503_15_gram2744_left_eq box17503_15_gram2744_right_eq box17503_15_gram2745_checked box17503_15_gram2746_checked

private def box17503_15_gram2747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2743_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2747_run0 : Option (Grid 11) := box17503_15_gram2747_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2747_run0_eq : (box17503_15_gram2743_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2747_run0 := by decide +kernel

private theorem box17503_15_gram2747_run : box17503_15_gram2743_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2747_run0 :=
  box17503_15_gram2747_run0_eq

def box17503_15_gram2747 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2747_checked : box17503_15_gram2747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2743_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2747_run (by decide +kernel)

def box17503_15_gram2743 : Tree 11 := .split 7 0xa941903184a591a4938195a891a8 1 8 (165292165390749) box17503_15_gram2744 box17503_15_gram2747
private theorem box17503_15_gram2743_checked : box17503_15_gram2743.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2742_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2743_run box17503_15_gram2743_left_eq box17503_15_gram2743_right_eq box17503_15_gram2744_checked box17503_15_gram2747_checked

private def box17503_15_gram2748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2742_right.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941503175a853a851a887a591a491839381))).map Grid.toRows)
private def box17503_15_gram2748_run0 : Option (Grid 11) := box17503_15_gram2748_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run0_eq : (box17503_15_gram2742_right.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941503175a853a851a887a591a491839381)) = box17503_15_gram2748_run0 := by decide +kernel

private def box17503_15_gram2748_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run0.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941))).map Grid.toRows)
private def box17503_15_gram2748_run8 : Option (Grid 11) := box17503_15_gram2748_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run8_eq : (box17503_15_gram2748_run0.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941)) = box17503_15_gram2748_run8 := by decide +kernel

private def box17503_15_gram2748_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run8.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a251405150312150))).map Grid.toRows)
private def box17503_15_gram2748_run16 : Option (Grid 11) := box17503_15_gram2748_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run16_eq : (box17503_15_gram2748_run8.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a251405150312150)) = box17503_15_gram2748_run16 := by decide +kernel

private def box17503_15_gram2748_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run16.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a19381))).map Grid.toRows)
private def box17503_15_gram2748_run24 : Option (Grid 11) := box17503_15_gram2748_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run24_eq : (box17503_15_gram2748_run16.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a19381)) = box17503_15_gram2748_run24 := by decide +kernel

private def box17503_15_gram2748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run24.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5))).map Grid.toRows)
private def box17503_15_gram2748_run32 : Option (Grid 11) := box17503_15_gram2748_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run32_eq : (box17503_15_gram2748_run24.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5)) = box17503_15_gram2748_run32 := by decide +kernel

private def box17503_15_gram2748_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run32.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a193815381508143514251))).map Grid.toRows)
private def box17503_15_gram2748_run40 : Option (Grid 11) := box17503_15_gram2748_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run40_eq : (box17503_15_gram2748_run32.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a193815381508143514251)) = box17503_15_gram2748_run40 := by decide +kernel

private def box17503_15_gram2748_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run40.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954))).map Grid.toRows)
private def box17503_15_gram2748_run48 : Option (Grid 11) := box17503_15_gram2748_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run48_eq : (box17503_15_gram2748_run40.bind (run row17503Orientation.signs 8 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954)) = box17503_15_gram2748_run48 := by decide +kernel

private def box17503_15_gram2748_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run48.bind (run row17503Orientation.signs 8 0x205442939243504254a1508143514251405180315031215032404310))).map Grid.toRows)
private def box17503_15_gram2748_run56 : Option (Grid 11) := box17503_15_gram2748_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run56_eq : (box17503_15_gram2748_run48.bind (run row17503Orientation.signs 8 0x205442939243504254a1508143514251405180315031215032404310)) = box17503_15_gram2748_run56 := by decide +kernel

private def box17503_15_gram2748_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2748_run56.bind (run row17503Orientation.signs 6 0x205442939243504254a15081))).map Grid.toRows)
private def box17503_15_gram2748_run64 : Option (Grid 11) := box17503_15_gram2748_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2748_run64_eq : (box17503_15_gram2748_run56.bind (run row17503Orientation.signs 6 0x205442939243504254a15081)) = box17503_15_gram2748_run64 := by decide +kernel

private theorem box17503_15_gram2748_run : box17503_15_gram2742_right.bind (run row17503Orientation.signs 70 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941503175a853a851a887a591a491839381) = box17503_15_gram2748_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941503175a853a851a887a591a491839381 box17503_15_gram2748_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941 box17503_15_gram2748_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a251405150312150 box17503_15_gram2748_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a19381 box17503_15_gram2748_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5 box17503_15_gram2748_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a193815381508143514251 box17503_15_gram2748_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954 box17503_15_gram2748_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x205442939243504254a1508143514251405180315031215032404310 box17503_15_gram2748_run56_eq (box17503_15_gram2748_run64_eq))))))))

def box17503_15_gram2748 : Tree 11 := .close 70 0x205442939243504254a150814351425140518031503121503240431093a851a8429681a59285a18551a4a954a154954354a1938153815081435142514051a341503164502150431051a882a5a18551a49184a1546054918354a193815381508165714351a25140515031215051a884a591a451a4a154718354a1a941503175a853a851a887a591a491839381
private theorem box17503_15_gram2748_checked : box17503_15_gram2748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2742_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2748_run (by decide +kernel)

def box17503_15_gram2742 : Tree 11 := .split 9 0x51a454a1508151a4518354a1538151a454a1 8 10 (-16915968338578) box17503_15_gram2743 box17503_15_gram2748
private theorem box17503_15_gram2742_checked : box17503_15_gram2742.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2741_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2742_run box17503_15_gram2742_left_eq box17503_15_gram2742_right_eq box17503_15_gram2743_checked box17503_15_gram2748_checked

private def box17503_15_gram2749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2741_right.bind (run row17503Orientation.signs 5 0x108551a454a151a454a1))).map Grid.toRows)
private def box17503_15_gram2749_run0 : Option (Grid 11) := box17503_15_gram2749_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2749_run0_eq : (box17503_15_gram2741_right.bind (run row17503Orientation.signs 5 0x108551a454a151a454a1)) = box17503_15_gram2749_run0 := by decide +kernel

private theorem box17503_15_gram2749_run : box17503_15_gram2741_right.bind (run row17503Orientation.signs 5 0x108551a454a151a454a1) = box17503_15_gram2749_run0 :=
  box17503_15_gram2749_run0_eq

def box17503_15_gram2749 : Tree 11 := .close 5 0x108551a454a151a454a1
private theorem box17503_15_gram2749_checked : box17503_15_gram2749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2741_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2749_run (by decide +kernel)

def box17503_15_gram2741 : Tree 11 := .split 1 0x8031 1 10 (188816934543098) box17503_15_gram2742 box17503_15_gram2749
private theorem box17503_15_gram2741_checked : box17503_15_gram2741.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2740_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2741_run box17503_15_gram2741_left_eq box17503_15_gram2741_right_eq box17503_15_gram2742_checked box17503_15_gram2749_checked

private def box17503_15_gram2750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2740_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_15_gram2750_run0 : Option (Grid 11) := box17503_15_gram2750_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2750_run0_eq : (box17503_15_gram2740_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_15_gram2750_run0 := by decide +kernel

private theorem box17503_15_gram2750_run : box17503_15_gram2740_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_15_gram2750_run0 :=
  box17503_15_gram2750_run0_eq

def box17503_15_gram2750 : Tree 11 := .close 1 0x8051
private theorem box17503_15_gram2750_checked : box17503_15_gram2750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2740_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2750_run (by decide +kernel)

def box17503_15_gram2740 : Tree 11 := .split 5 0x51a454a151a4518353a8 1 8 (177226635255925) box17503_15_gram2741 box17503_15_gram2750
private theorem box17503_15_gram2740_checked : box17503_15_gram2740.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2730_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2740_run box17503_15_gram2740_left_eq box17503_15_gram2740_right_eq box17503_15_gram2741_checked box17503_15_gram2750_checked

def box17503_15_gram2730 : Tree 11 := .split 2 0x87a1a031 8 10 (-29194608781758) box17503_15_gram2731 box17503_15_gram2740
theorem box17503_15_gram2730_checked : box17503_15_gram2730.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2634_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2730_run box17503_15_gram2730_left_eq box17503_15_gram2730_right_eq box17503_15_gram2731_checked box17503_15_gram2740_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
