module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box15.Bounds

/-! # Gram checks for row 5620 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram92_right.bind (run row5620Orientation.signs 3 0x403181944391))).map Grid.toRows)
private def box5620_15_gram112_run0 : Option (Grid 12) := box5620_15_gram112_run0Rows.map Grid.ofRows
private theorem box5620_15_gram112_run0_eq : (box5620_15_gram92_right.bind (run row5620Orientation.signs 3 0x403181944391)) = box5620_15_gram112_run0 := by decide +kernel

private theorem box5620_15_gram112_run : box5620_15_gram92_right.bind (run row5620Orientation.signs 3 0x403181944391) = box5620_15_gram112_run0 :=
  box5620_15_gram112_run0_eq

private def box5620_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram112_run0 0 0 3 9 (-150257105227325) false).map Grid.toRows)
private def box5620_15_gram112_left : Option (Grid 12) := box5620_15_gram112_leftRows.map Grid.ofRows
private theorem box5620_15_gram112_left_eq : splitChild? row5620Orientation.signs box5620_15_gram112_run0 0 0 3 9 (-150257105227325) false = box5620_15_gram112_left := by decide +kernel

private def box5620_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram112_run0 0 0 3 9 (-150257105227325) true).map Grid.toRows)
private def box5620_15_gram112_right : Option (Grid 12) := box5620_15_gram112_rightRows.map Grid.ofRows
private theorem box5620_15_gram112_right_eq : splitChild? row5620Orientation.signs box5620_15_gram112_run0 0 0 3 9 (-150257105227325) true = box5620_15_gram112_right := by decide +kernel

private def box5620_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram112_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_15_gram113_run0 : Option (Grid 12) := box5620_15_gram113_run0Rows.map Grid.ofRows
private theorem box5620_15_gram113_run0_eq : (box5620_15_gram112_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_15_gram113_run0 := by decide +kernel

private theorem box5620_15_gram113_run : box5620_15_gram112_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_15_gram113_run0 :=
  box5620_15_gram113_run0_eq

def box5620_15_gram113 : Tree 12 := .close 1 0x9031
private theorem box5620_15_gram113_checked : box5620_15_gram113.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram113_run (by decide +kernel)

private def box5620_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram112_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210a873716342902130a397329676939063))).map Grid.toRows)
private def box5620_15_gram114_run0 : Option (Grid 12) := box5620_15_gram114_run0Rows.map Grid.ofRows
private theorem box5620_15_gram114_run0_eq : (box5620_15_gram112_right.bind (run row5620Orientation.signs 8 0x803132102130321021303210a873716342902130a397329676939063)) = box5620_15_gram114_run0 := by decide +kernel

private def box5620_15_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram114_run0.bind (run row5620Orientation.signs 6 0x803132102130321021303210))).map Grid.toRows)
private def box5620_15_gram114_run8 : Option (Grid 12) := box5620_15_gram114_run8Rows.map Grid.ofRows
private theorem box5620_15_gram114_run8_eq : (box5620_15_gram114_run0.bind (run row5620Orientation.signs 6 0x803132102130321021303210)) = box5620_15_gram114_run8 := by decide +kernel

private theorem box5620_15_gram114_run : box5620_15_gram112_right.bind (run row5620Orientation.signs 14 0x803132102130321021303210a873716342902130a397329676939063) = box5620_15_gram114_run8 :=
  run_from_eq row5620Orientation.signs 8 6 0x803132102130321021303210a873716342902130a397329676939063 box5620_15_gram114_run0_eq (box5620_15_gram114_run8_eq)

private def box5620_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram114_run8 0 0 7 9 (-131026520157511) false).map Grid.toRows)
private def box5620_15_gram114_left : Option (Grid 12) := box5620_15_gram114_leftRows.map Grid.ofRows
private theorem box5620_15_gram114_left_eq : splitChild? row5620Orientation.signs box5620_15_gram114_run8 0 0 7 9 (-131026520157511) false = box5620_15_gram114_left := by decide +kernel

private def box5620_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram114_run8 0 0 7 9 (-131026520157511) true).map Grid.toRows)
private def box5620_15_gram114_right : Option (Grid 12) := box5620_15_gram114_rightRows.map Grid.ofRows
private theorem box5620_15_gram114_right_eq : splitChild? row5620Orientation.signs box5620_15_gram114_run8 0 0 7 9 (-131026520157511) true = box5620_15_gram114_right := by decide +kernel

private def box5620_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram114_left.bind (run row5620Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5620_15_gram115_run0 : Option (Grid 12) := box5620_15_gram115_run0Rows.map Grid.ofRows
private theorem box5620_15_gram115_run0_eq : (box5620_15_gram114_left.bind (run row5620Orientation.signs 2 0xa293a397)) = box5620_15_gram115_run0 := by decide +kernel

private theorem box5620_15_gram115_run : box5620_15_gram114_left.bind (run row5620Orientation.signs 2 0xa293a397) = box5620_15_gram115_run0 :=
  box5620_15_gram115_run0_eq

private def box5620_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram115_run0 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram115_left : Option (Grid 12) := box5620_15_gram115_leftRows.map Grid.ofRows
private theorem box5620_15_gram115_left_eq : splitChild? row5620Orientation.signs box5620_15_gram115_run0 0 0 1 9 (59783816569271) false = box5620_15_gram115_left := by decide +kernel

private def box5620_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram115_run0 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram115_right : Option (Grid 12) := box5620_15_gram115_rightRows.map Grid.ofRows
private theorem box5620_15_gram115_right_eq : splitChild? row5620Orientation.signs box5620_15_gram115_run0 0 0 1 9 (59783816569271) true = box5620_15_gram115_right := by decide +kernel

private def box5620_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram115_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2))).map Grid.toRows)
private def box5620_15_gram116_run0 : Option (Grid 12) := box5620_15_gram116_run0Rows.map Grid.ofRows
private theorem box5620_15_gram116_run0_eq : (box5620_15_gram115_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2)) = box5620_15_gram116_run0 := by decide +kernel

private theorem box5620_15_gram116_run : box5620_15_gram115_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2) = box5620_15_gram116_run0 :=
  box5620_15_gram116_run0_eq

private def box5620_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram116_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram116_left : Option (Grid 12) := box5620_15_gram116_leftRows.map Grid.ofRows
private theorem box5620_15_gram116_left_eq : splitChild? row5620Orientation.signs box5620_15_gram116_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram116_left := by decide +kernel

private def box5620_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram116_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram116_right : Option (Grid 12) := box5620_15_gram116_rightRows.map Grid.ofRows
private theorem box5620_15_gram116_right_eq : splitChild? row5620Orientation.signs box5620_15_gram116_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram116_right := by decide +kernel

private def box5620_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram116_left.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693a1936193609390639843439140919031))).map Grid.toRows)
private def box5620_15_gram117_run0 : Option (Grid 12) := box5620_15_gram117_run0Rows.map Grid.ofRows
private theorem box5620_15_gram117_run0_eq : (box5620_15_gram116_left.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693a1936193609390639843439140919031)) = box5620_15_gram117_run0 := by decide +kernel

private def box5620_15_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run0.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693))).map Grid.toRows)
private def box5620_15_gram117_run8 : Option (Grid 12) := box5620_15_gram117_run8Rows.map Grid.ofRows
private theorem box5620_15_gram117_run8_eq : (box5620_15_gram117_run0.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693)) = box5620_15_gram117_run8 := by decide +kernel

private def box5620_15_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run8.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a29182914291409121904230))).map Grid.toRows)
private def box5620_15_gram117_run16 : Option (Grid 12) := box5620_15_gram117_run16Rows.map Grid.ofRows
private theorem box5620_15_gram117_run16_eq : (box5620_15_gram117_run8.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a29182914291409121904230)) = box5620_15_gram117_run16 := by decide +kernel

private def box5620_15_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run16.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a2))).map Grid.toRows)
private def box5620_15_gram117_run24 : Option (Grid 12) := box5620_15_gram117_run24Rows.map Grid.ofRows
private theorem box5620_15_gram117_run24_eq : (box5620_15_gram117_run16.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a2)) = box5620_15_gram117_run24 := by decide +kernel

private def box5620_15_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run24.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176))).map Grid.toRows)
private def box5620_15_gram117_run32 : Option (Grid 12) := box5620_15_gram117_run32Rows.map Grid.ofRows
private theorem box5620_15_gram117_run32_eq : (box5620_15_gram117_run24.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176)) = box5620_15_gram117_run32 := by decide +kernel

private def box5620_15_gram117_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run32.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062))).map Grid.toRows)
private def box5620_15_gram117_run40 : Option (Grid 12) := box5620_15_gram117_run40Rows.map Grid.ofRows
private theorem box5620_15_gram117_run40_eq : (box5620_15_gram117_run32.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062)) = box5620_15_gram117_run40 := by decide +kernel

private def box5620_15_gram117_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run40.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a2978396))).map Grid.toRows)
private def box5620_15_gram117_run48 : Option (Grid 12) := box5620_15_gram117_run48Rows.map Grid.ofRows
private theorem box5620_15_gram117_run48_eq : (box5620_15_gram117_run40.bind (run row5620Orientation.signs 8 0x83428291429198419821432142308130213032a9a2978396)) = box5620_15_gram117_run48 := by decide +kernel

private def box5620_15_gram117_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram117_run48.bind (run row5620Orientation.signs 4 0x8342829142919841))).map Grid.toRows)
private def box5620_15_gram117_run56 : Option (Grid 12) := box5620_15_gram117_run56Rows.map Grid.ofRows
private theorem box5620_15_gram117_run56_eq : (box5620_15_gram117_run48.bind (run row5620Orientation.signs 4 0x8342829142919841)) = box5620_15_gram117_run56 := by decide +kernel

private theorem box5620_15_gram117_run : box5620_15_gram116_left.bind (run row5620Orientation.signs 60 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693a1936193609390639843439140919031) = box5620_15_gram117_run56 :=
  run_from_eq row5620Orientation.signs 8 52 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693a1936193609390639843439140919031 box5620_15_gram117_run0_eq (run_from_eq row5620Orientation.signs 8 44 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693 box5620_15_gram117_run8_eq (run_from_eq row5620Orientation.signs 8 36 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a29182914291409121904230 box5620_15_gram117_run16_eq (run_from_eq row5620Orientation.signs 8 28 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a2 box5620_15_gram117_run24_eq (run_from_eq row5620Orientation.signs 8 20 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176 box5620_15_gram117_run32_eq (run_from_eq row5620Orientation.signs 8 12 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062 box5620_15_gram117_run40_eq (run_from_eq row5620Orientation.signs 8 4 0x83428291429198419821432142308130213032a9a2978396 box5620_15_gram117_run48_eq (box5620_15_gram117_run56_eq)))))))

def box5620_15_gram117 : Tree 12 := .close 60 0x83428291429198419821432142308130213032a9a297839692a572a5a29581947293428395a28062a2919841952151a0759081303210a176a2958294a69342837163a063804395a280625062a2918291429140912190423051a9a697a3978396a1768194a6937693a1936193609390639843439140919031
private theorem box5620_15_gram117_checked : box5620_15_gram117.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram117_run (by decide +kernel)

private def box5620_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram116_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2506260322130a39732967693a293a193))).map Grid.toRows)
private def box5620_15_gram118_run0 : Option (Grid 12) := box5620_15_gram118_run0Rows.map Grid.ofRows
private theorem box5620_15_gram118_run0_eq : (box5620_15_gram116_right.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2506260322130a39732967693a293a193)) = box5620_15_gram118_run0 := by decide +kernel

private def box5620_15_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2))).map Grid.toRows)
private def box5620_15_gram118_run8 : Option (Grid 12) := box5620_15_gram118_run8Rows.map Grid.ofRows
private theorem box5620_15_gram118_run8_eq : (box5620_15_gram118_run0.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2)) = box5620_15_gram118_run8 := by decide +kernel

private def box5620_15_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a832))).map Grid.toRows)
private def box5620_15_gram118_run16 : Option (Grid 12) := box5620_15_gram118_run16Rows.map Grid.ofRows
private theorem box5620_15_gram118_run16_eq : (box5620_15_gram118_run8.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a832)) = box5620_15_gram118_run16 := by decide +kernel

private def box5620_15_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run16.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396))).map Grid.toRows)
private def box5620_15_gram118_run24 : Option (Grid 12) := box5620_15_gram118_run24Rows.map Grid.ofRows
private theorem box5620_15_gram118_run24_eq : (box5620_15_gram118_run16.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396)) = box5620_15_gram118_run24 := by decide +kernel

private def box5620_15_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run24.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a2939063))).map Grid.toRows)
private def box5620_15_gram118_run32 : Option (Grid 12) := box5620_15_gram118_run32Rows.map Grid.ofRows
private theorem box5620_15_gram118_run32_eq : (box5620_15_gram118_run24.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a2939063)) = box5620_15_gram118_run32 := by decide +kernel

private def box5620_15_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run32.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a13260328291984175902130))).map Grid.toRows)
private def box5620_15_gram118_run40 : Option (Grid 12) := box5620_15_gram118_run40Rows.map Grid.ofRows
private theorem box5620_15_gram118_run40_eq : (box5620_15_gram118_run32.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a13260328291984175902130)) = box5620_15_gram118_run40 := by decide +kernel

private def box5620_15_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run40.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a2))).map Grid.toRows)
private def box5620_15_gram118_run48 : Option (Grid 12) := box5620_15_gram118_run48Rows.map Grid.ofRows
private theorem box5620_15_gram118_run48_eq : (box5620_15_gram118_run40.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a2)) = box5620_15_gram118_run48 := by decide +kernel

private def box5620_15_gram118_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run48.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5))).map Grid.toRows)
private def box5620_15_gram118_run56 : Option (Grid 12) := box5620_15_gram118_run56Rows.map Grid.ofRows
private theorem box5620_15_gram118_run56_eq : (box5620_15_gram118_run48.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5)) = box5620_15_gram118_run56 := by decide +kernel

private def box5620_15_gram118_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run56.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a132984195217590))).map Grid.toRows)
private def box5620_15_gram118_run64 : Option (Grid 12) := box5620_15_gram118_run64Rows.map Grid.ofRows
private theorem box5620_15_gram118_run64_eq : (box5620_15_gram118_run56.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a932979286a17672a5a295a132984195217590)) = box5620_15_gram118_run64 := by decide +kernel

private def box5620_15_gram118_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run64.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93297))).map Grid.toRows)
private def box5620_15_gram118_run72 : Option (Grid 12) := box5620_15_gram118_run72Rows.map Grid.ofRows
private theorem box5620_15_gram118_run72_eq : (box5620_15_gram118_run64.bind (run row5620Orientation.signs 8 0x329692a5a293952121305120321051a93297)) = box5620_15_gram118_run72 := by decide +kernel

private def box5620_15_gram118_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram118_run72.bind (run row5620Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5620_15_gram118_run80 : Option (Grid 12) := box5620_15_gram118_run80Rows.map Grid.ofRows
private theorem box5620_15_gram118_run80_eq : (box5620_15_gram118_run72.bind (run row5620Orientation.signs 1 0x3296)) = box5620_15_gram118_run80 := by decide +kernel

private theorem box5620_15_gram118_run : box5620_15_gram116_right.bind (run row5620Orientation.signs 81 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2506260322130a39732967693a293a193) = box5620_15_gram118_run80 :=
  run_from_eq row5620Orientation.signs 8 73 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2506260322130a39732967693a293a193 box5620_15_gram118_run0_eq (run_from_eq row5620Orientation.signs 8 65 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2 box5620_15_gram118_run8_eq (run_from_eq row5620Orientation.signs 8 57 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a832 box5620_15_gram118_run16_eq (run_from_eq row5620Orientation.signs 8 49 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396 box5620_15_gram118_run24_eq (run_from_eq row5620Orientation.signs 8 41 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a2939063 box5620_15_gram118_run32_eq (run_from_eq row5620Orientation.signs 8 33 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a13260328291984175902130 box5620_15_gram118_run40_eq (run_from_eq row5620Orientation.signs 8 25 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a2 box5620_15_gram118_run48_eq (run_from_eq row5620Orientation.signs 8 17 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5 box5620_15_gram118_run56_eq (run_from_eq row5620Orientation.signs 8 9 0x329692a5a293952121305120321051a932979286a17672a5a295a132984195217590 box5620_15_gram118_run64_eq (run_from_eq row5620Orientation.signs 8 1 0x329692a5a293952121305120321051a93297 box5620_15_gram118_run72_eq (box5620_15_gram118_run80_eq))))))))))

def box5620_15_gram118 : Tree 12 := .close 81 0x329692a5a293952121305120321051a932979286a17672a5a295a13298419521759021305120321051a9a2973297928672a5a295819498a3a893a2937293906395a28162a832a1326032829198417590213032108396a295819498a3a893a293906395a28162a83260329841213032108396a295819498a3a293829395a28162a83221303210a295a893a693a293829395a2506260322130a39732967693a293a193
private theorem box5620_15_gram118_checked : box5620_15_gram118.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram118_run (by decide +kernel)

def box5620_15_gram116 : Tree 12 := .split 4 0xa29595a2a29595a2 3 9 (-140350146490306) box5620_15_gram117 box5620_15_gram118
private theorem box5620_15_gram116_checked : box5620_15_gram116.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram116_run box5620_15_gram116_left_eq box5620_15_gram116_right_eq box5620_15_gram117_checked box5620_15_gram118_checked

private def box5620_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram115_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031))).map Grid.toRows)
private def box5620_15_gram119_run0 : Option (Grid 12) := box5620_15_gram119_run0Rows.map Grid.ofRows
private theorem box5620_15_gram119_run0_eq : (box5620_15_gram115_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031)) = box5620_15_gram119_run0 := by decide +kernel

private def box5620_15_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram119_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230))).map Grid.toRows)
private def box5620_15_gram119_run8 : Option (Grid 12) := box5620_15_gram119_run8Rows.map Grid.ofRows
private theorem box5620_15_gram119_run8_eq : (box5620_15_gram119_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230)) = box5620_15_gram119_run8 := by decide +kernel

private def box5620_15_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram119_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296))).map Grid.toRows)
private def box5620_15_gram119_run16 : Option (Grid 12) := box5620_15_gram119_run16Rows.map Grid.ofRows
private theorem box5620_15_gram119_run16_eq : (box5620_15_gram119_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296)) = box5620_15_gram119_run16 := by decide +kernel

private def box5620_15_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram119_run16.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_15_gram119_run24 : Option (Grid 12) := box5620_15_gram119_run24Rows.map Grid.ofRows
private theorem box5620_15_gram119_run24_eq : (box5620_15_gram119_run16.bind (run row5620Orientation.signs 1 0x3120)) = box5620_15_gram119_run24 := by decide +kernel

private theorem box5620_15_gram119_run : box5620_15_gram115_right.bind (run row5620Orientation.signs 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031) = box5620_15_gram119_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031 box5620_15_gram119_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984181308396329692868294428380628291429198414230 box5620_15_gram119_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841813083963296 box5620_15_gram119_run16_eq (box5620_15_gram119_run24_eq)))

def box5620_15_gram119 : Tree 12 := .close 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031
private theorem box5620_15_gram119_checked : box5620_15_gram119.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram119_run (by decide +kernel)

def box5620_15_gram115 : Tree 12 := .split 2 0xa293a397 1 9 (59783816569271) box5620_15_gram116 box5620_15_gram119
private theorem box5620_15_gram115_checked : box5620_15_gram115.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram115_run box5620_15_gram115_left_eq box5620_15_gram115_right_eq box5620_15_gram116_checked box5620_15_gram119_checked

private def box5620_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram114_right.bind (run row5620Orientation.signs 4 0xa2937163a3977693))).map Grid.toRows)
private def box5620_15_gram120_run0 : Option (Grid 12) := box5620_15_gram120_run0Rows.map Grid.ofRows
private theorem box5620_15_gram120_run0_eq : (box5620_15_gram114_right.bind (run row5620Orientation.signs 4 0xa2937163a3977693)) = box5620_15_gram120_run0 := by decide +kernel

private theorem box5620_15_gram120_run : box5620_15_gram114_right.bind (run row5620Orientation.signs 4 0xa2937163a3977693) = box5620_15_gram120_run0 :=
  box5620_15_gram120_run0_eq

private def box5620_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram120_run0 0 0 1 9 (59783816569271) false).map Grid.toRows)
private def box5620_15_gram120_left : Option (Grid 12) := box5620_15_gram120_leftRows.map Grid.ofRows
private theorem box5620_15_gram120_left_eq : splitChild? row5620Orientation.signs box5620_15_gram120_run0 0 0 1 9 (59783816569271) false = box5620_15_gram120_left := by decide +kernel

private def box5620_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram120_run0 0 0 1 9 (59783816569271) true).map Grid.toRows)
private def box5620_15_gram120_right : Option (Grid 12) := box5620_15_gram120_rightRows.map Grid.ofRows
private theorem box5620_15_gram120_right_eq : splitChild? row5620Orientation.signs box5620_15_gram120_run0 0 0 1 9 (59783816569271) true = box5620_15_gram120_right := by decide +kernel

private def box5620_15_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram120_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2))).map Grid.toRows)
private def box5620_15_gram121_run0 : Option (Grid 12) := box5620_15_gram121_run0Rows.map Grid.ofRows
private theorem box5620_15_gram121_run0_eq : (box5620_15_gram120_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2)) = box5620_15_gram121_run0 := by decide +kernel

private theorem box5620_15_gram121_run : box5620_15_gram120_left.bind (run row5620Orientation.signs 4 0xa29595a2a29595a2) = box5620_15_gram121_run0 :=
  box5620_15_gram121_run0_eq

private def box5620_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram121_run0 0 0 3 9 (-140350146490306) false).map Grid.toRows)
private def box5620_15_gram121_left : Option (Grid 12) := box5620_15_gram121_leftRows.map Grid.ofRows
private theorem box5620_15_gram121_left_eq : splitChild? row5620Orientation.signs box5620_15_gram121_run0 0 0 3 9 (-140350146490306) false = box5620_15_gram121_left := by decide +kernel

private def box5620_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_15_gram121_run0 0 0 3 9 (-140350146490306) true).map Grid.toRows)
private def box5620_15_gram121_right : Option (Grid 12) := box5620_15_gram121_rightRows.map Grid.ofRows
private theorem box5620_15_gram121_right_eq : splitChild? row5620Orientation.signs box5620_15_gram121_run0 0 0 3 9 (-140350146490306) true = box5620_15_gram121_right := by decide +kernel

private def box5620_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram121_left.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693a1936193609390639843439140919031))).map Grid.toRows)
private def box5620_15_gram122_run0 : Option (Grid 12) := box5620_15_gram122_run0Rows.map Grid.ofRows
private theorem box5620_15_gram122_run0_eq : (box5620_15_gram121_left.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693a1936193609390639843439140919031)) = box5620_15_gram122_run0 := by decide +kernel

private def box5620_15_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run0.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693))).map Grid.toRows)
private def box5620_15_gram122_run8 : Option (Grid 12) := box5620_15_gram122_run8Rows.map Grid.ofRows
private theorem box5620_15_gram122_run8_eq : (box5620_15_gram122_run0.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693)) = box5620_15_gram122_run8 := by decide +kernel

private def box5620_15_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run8.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9))).map Grid.toRows)
private def box5620_15_gram122_run16 : Option (Grid 12) := box5620_15_gram122_run16Rows.map Grid.ofRows
private theorem box5620_15_gram122_run16_eq : (box5620_15_gram122_run8.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9)) = box5620_15_gram122_run16 := by decide +kernel

private def box5620_15_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run16.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a28062))).map Grid.toRows)
private def box5620_15_gram122_run24 : Option (Grid 12) := box5620_15_gram122_run24Rows.map Grid.ofRows
private theorem box5620_15_gram122_run24_eq : (box5620_15_gram122_run16.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a28062)) = box5620_15_gram122_run24 := by decide +kernel

private def box5620_15_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run24.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a2958294))).map Grid.toRows)
private def box5620_15_gram122_run32 : Option (Grid 12) := box5620_15_gram122_run32Rows.map Grid.ofRows
private theorem box5620_15_gram122_run32_eq : (box5620_15_gram122_run24.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a2958294)) = box5620_15_gram122_run32 := by decide +kernel

private def box5620_15_gram122_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run32.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832))).map Grid.toRows)
private def box5620_15_gram122_run40 : Option (Grid 12) := box5620_15_gram122_run40Rows.map Grid.ofRows
private theorem box5620_15_gram122_run40_eq : (box5620_15_gram122_run32.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832)) = box5620_15_gram122_run40 := by decide +kernel

private def box5620_15_gram122_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run40.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5))).map Grid.toRows)
private def box5620_15_gram122_run48 : Option (Grid 12) := box5620_15_gram122_run48Rows.map Grid.ofRows
private theorem box5620_15_gram122_run48_eq : (box5620_15_gram122_run40.bind (run row5620Orientation.signs 8 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5)) = box5620_15_gram122_run48 := by decide +kernel

private def box5620_15_gram122_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram122_run48.bind (run row5620Orientation.signs 7 0x90a5a083a06350a26072a2919241))).map Grid.toRows)
private def box5620_15_gram122_run56 : Option (Grid 12) := box5620_15_gram122_run56Rows.map Grid.ofRows
private theorem box5620_15_gram122_run56_eq : (box5620_15_gram122_run48.bind (run row5620Orientation.signs 7 0x90a5a083a06350a26072a2919241)) = box5620_15_gram122_run56 := by decide +kernel

private theorem box5620_15_gram122_run : box5620_15_gram121_left.bind (run row5620Orientation.signs 63 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693a1936193609390639843439140919031) = box5620_15_gram122_run56 :=
  run_from_eq row5620Orientation.signs 8 55 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693a1936193609390639843439140919031 box5620_15_gram122_run0_eq (run_from_eq row5620Orientation.signs 8 47 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693 box5620_15_gram122_run8_eq (run_from_eq row5620Orientation.signs 8 39 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9 box5620_15_gram122_run16_eq (run_from_eq row5620Orientation.signs 8 31 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a28062 box5620_15_gram122_run24_eq (run_from_eq row5620Orientation.signs 8 23 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a2958294 box5620_15_gram122_run32_eq (run_from_eq row5620Orientation.signs 8 15 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832 box5620_15_gram122_run40_eq (run_from_eq row5620Orientation.signs 8 7 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5 box5620_15_gram122_run48_eq (box5620_15_gram122_run56_eq)))))))

def box5620_15_gram122 : Tree 12 := .close 63 0x90a5a083a06350a26072a2919241a82195212130329750978396928672a5a295819472934283a08395a28062a832a291984151a0759081303210a29582944283a1737163a0638243804395a280625062a2918291429140912190423051a9a697a3978396a1768194a893a6937693a1936193609390639843439140919031
private theorem box5620_15_gram122_checked : box5620_15_gram122.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box5620_15_gram122_run (by decide +kernel)

private def box5620_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram121_right.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a173716395a2506260322130a39732967693a293))).map Grid.toRows)
private def box5620_15_gram123_run0 : Option (Grid 12) := box5620_15_gram123_run0Rows.map Grid.ofRows
private theorem box5620_15_gram123_run0_eq : (box5620_15_gram121_right.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a173716395a2506260322130a39732967693a293)) = box5620_15_gram123_run0 := by decide +kernel

private def box5620_15_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run0.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a1737163))).map Grid.toRows)
private def box5620_15_gram123_run8 : Option (Grid 12) := box5620_15_gram123_run8Rows.map Grid.ofRows
private theorem box5620_15_gram123_run8_eq : (box5620_15_gram123_run0.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a1737163)) = box5620_15_gram123_run8 := by decide +kernel

private def box5620_15_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run8.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a491))).map Grid.toRows)
private def box5620_15_gram123_run16 : Option (Grid 12) := box5620_15_gram123_run16Rows.map Grid.ofRows
private theorem box5620_15_gram123_run16_eq : (box5620_15_gram123_run8.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a491)) = box5620_15_gram123_run16 := by decide +kernel

private def box5620_15_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run16.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293))).map Grid.toRows)
private def box5620_15_gram123_run24 : Option (Grid 12) := box5620_15_gram123_run24Rows.map Grid.ofRows
private theorem box5620_15_gram123_run24_eq : (box5620_15_gram123_run16.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293)) = box5620_15_gram123_run24 := by decide +kernel

private def box5620_15_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run24.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091))).map Grid.toRows)
private def box5620_15_gram123_run32 : Option (Grid 12) := box5620_15_gram123_run32Rows.map Grid.ofRows
private theorem box5620_15_gram123_run32_eq : (box5620_15_gram123_run24.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091)) = box5620_15_gram123_run32 := by decide +kernel

private def box5620_15_gram123_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run32.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a493729342839063))).map Grid.toRows)
private def box5620_15_gram123_run40 : Option (Grid 12) := box5620_15_gram123_run40Rows.map Grid.ofRows
private theorem box5620_15_gram123_run40_eq : (box5620_15_gram123_run32.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a493729342839063)) = box5620_15_gram123_run40 := by decide +kernel

private def box5620_15_gram123_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run40.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297))).map Grid.toRows)
private def box5620_15_gram123_run48 : Option (Grid 12) := box5620_15_gram123_run48Rows.map Grid.ofRows
private theorem box5620_15_gram123_run48_eq : (box5620_15_gram123_run40.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297)) = box5620_15_gram123_run48 := by decide +kernel

private def box5620_15_gram123_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run48.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a2))).map Grid.toRows)
private def box5620_15_gram123_run56 : Option (Grid 12) := box5620_15_gram123_run56Rows.map Grid.ofRows
private theorem box5620_15_gram123_run56_eq : (box5620_15_gram123_run48.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a2)) = box5620_15_gram123_run56 := by decide +kernel

private def box5620_15_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run56.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a2973297))).map Grid.toRows)
private def box5620_15_gram123_run64 : Option (Grid 12) := box5620_15_gram123_run64Rows.map Grid.ofRows
private theorem box5620_15_gram123_run64_eq : (box5620_15_gram123_run56.bind (run row5620Orientation.signs 8 0x973292412130321072a5a295328472934283824395a242914321759021303210a2973297)) = box5620_15_gram123_run64 := by decide +kernel

private def box5620_15_gram123_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run64.bind (run row5620Orientation.signs 8 0x973292412130321072a5a2953284729342838243))).map Grid.toRows)
private def box5620_15_gram123_run72 : Option (Grid 12) := box5620_15_gram123_run72Rows.map Grid.ofRows
private theorem box5620_15_gram123_run72_eq : (box5620_15_gram123_run64.bind (run row5620Orientation.signs 8 0x973292412130321072a5a2953284729342838243)) = box5620_15_gram123_run72 := by decide +kernel

private def box5620_15_gram123_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram123_run72.bind (run row5620Orientation.signs 2 0x97329241))).map Grid.toRows)
private def box5620_15_gram123_run80 : Option (Grid 12) := box5620_15_gram123_run80Rows.map Grid.ofRows
private theorem box5620_15_gram123_run80_eq : (box5620_15_gram123_run72.bind (run row5620Orientation.signs 2 0x97329241)) = box5620_15_gram123_run80 := by decide +kernel

private theorem box5620_15_gram123_run : box5620_15_gram121_right.bind (run row5620Orientation.signs 82 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a173716395a2506260322130a39732967693a293) = box5620_15_gram123_run80 :=
  run_from_eq row5620Orientation.signs 8 74 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a173716395a2506260322130a39732967693a293 box5620_15_gram123_run0_eq (run_from_eq row5620Orientation.signs 8 66 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a1737163 box5620_15_gram123_run8_eq (run_from_eq row5620Orientation.signs 8 58 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a491 box5620_15_gram123_run16_eq (run_from_eq row5620Orientation.signs 8 50 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293 box5620_15_gram123_run24_eq (run_from_eq row5620Orientation.signs 8 42 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091 box5620_15_gram123_run32_eq (run_from_eq row5620Orientation.signs 8 34 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a493729342839063 box5620_15_gram123_run40_eq (run_from_eq row5620Orientation.signs 8 26 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297 box5620_15_gram123_run48_eq (run_from_eq row5620Orientation.signs 8 18 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a2 box5620_15_gram123_run56_eq (run_from_eq row5620Orientation.signs 8 10 0x973292412130321072a5a295328472934283824395a242914321759021303210a2973297 box5620_15_gram123_run64_eq (run_from_eq row5620Orientation.signs 8 2 0x973292412130321072a5a2953284729342838243 box5620_15_gram123_run72_eq (box5620_15_gram123_run80_eq))))))))))

def box5620_15_gram123 : Tree 12 := .close 82 0x973292412130321072a5a295328472934283824395a242914321759021303210a29732978396928672a572934283824395a250a24291984175904230213043a9a2973297839672a5a2958194a49372934283906395a2816298326032a491a29142914091984175902130321043a9a29581948293a063906395a281629832a1326032a49121303210a295a693a2938293a173716395a2506260322130a39732967693a293
private theorem box5620_15_gram123_checked : box5620_15_gram123.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram121_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram123_run (by decide +kernel)

def box5620_15_gram121 : Tree 12 := .split 4 0xa29595a2a29595a2 3 9 (-140350146490306) box5620_15_gram122 box5620_15_gram123
private theorem box5620_15_gram121_checked : box5620_15_gram121.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box5620_15_gram121_run box5620_15_gram121_left_eq box5620_15_gram121_right_eq box5620_15_gram122_checked box5620_15_gram123_checked

private def box5620_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram120_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031))).map Grid.toRows)
private def box5620_15_gram124_run0 : Option (Grid 12) := box5620_15_gram124_run0Rows.map Grid.ofRows
private theorem box5620_15_gram124_run0_eq : (box5620_15_gram120_right.bind (run row5620Orientation.signs 8 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031)) = box5620_15_gram124_run0 := by decide +kernel

private def box5620_15_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram124_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230))).map Grid.toRows)
private def box5620_15_gram124_run8 : Option (Grid 12) := box5620_15_gram124_run8Rows.map Grid.ofRows
private theorem box5620_15_gram124_run8_eq : (box5620_15_gram124_run0.bind (run row5620Orientation.signs 8 0x31203296928621944283984181308396329692868294428380628291429198414230)) = box5620_15_gram124_run8 := by decide +kernel

private def box5620_15_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram124_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296))).map Grid.toRows)
private def box5620_15_gram124_run16 : Option (Grid 12) := box5620_15_gram124_run16Rows.map Grid.ofRows
private theorem box5620_15_gram124_run16_eq : (box5620_15_gram124_run8.bind (run row5620Orientation.signs 8 0x312032969286219442839841813083963296)) = box5620_15_gram124_run16 := by decide +kernel

private def box5620_15_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_15_gram124_run16.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_15_gram124_run24 : Option (Grid 12) := box5620_15_gram124_run24Rows.map Grid.ofRows
private theorem box5620_15_gram124_run24_eq : (box5620_15_gram124_run16.bind (run row5620Orientation.signs 1 0x3120)) = box5620_15_gram124_run24 := by decide +kernel

private theorem box5620_15_gram124_run : box5620_15_gram120_right.bind (run row5620Orientation.signs 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031) = box5620_15_gram124_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031 box5620_15_gram124_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283984181308396329692868294428380628291429198414230 box5620_15_gram124_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442839841813083963296 box5620_15_gram124_run16_eq (box5620_15_gram124_run24_eq)))

def box5620_15_gram124 : Tree 12 := .close 25 0x3120329692862194428398418130839632969286829442838062829142919841423081308194804380624391829140919031
private theorem box5620_15_gram124_checked : box5620_15_gram124.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box5620_15_gram124_run (by decide +kernel)

def box5620_15_gram120 : Tree 12 := .split 4 0xa2937163a3977693 1 9 (59783816569271) box5620_15_gram121 box5620_15_gram124
private theorem box5620_15_gram120_checked : box5620_15_gram120.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram120_run box5620_15_gram120_left_eq box5620_15_gram120_right_eq box5620_15_gram121_checked box5620_15_gram124_checked

def box5620_15_gram114 : Tree 12 := .split 14 0x803132102130321021303210a873716342902130a397329676939063 7 9 (-131026520157511) box5620_15_gram115 box5620_15_gram120
private theorem box5620_15_gram114_checked : box5620_15_gram114.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram112_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram114_run box5620_15_gram114_left_eq box5620_15_gram114_right_eq box5620_15_gram115_checked box5620_15_gram120_checked

def box5620_15_gram112 : Tree 12 := .split 3 0x403181944391 3 9 (-150257105227325) box5620_15_gram113 box5620_15_gram114
theorem box5620_15_gram112_checked : box5620_15_gram112.checkToFrom row5620Orientation.signs (fun _ => false) box5620_15_gram92_right = true :=
  Tree.checkToFrom_split_eq box5620_15_gram112_run box5620_15_gram112_left_eq box5620_15_gram112_right_eq box5620_15_gram113_checked box5620_15_gram114_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
