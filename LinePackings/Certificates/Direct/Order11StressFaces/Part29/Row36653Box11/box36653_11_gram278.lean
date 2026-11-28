module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_11_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram252_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram278_run0 : Option (Grid 11) := box36653_11_gram278_run0Rows.map Grid.ofRows
private theorem box36653_11_gram278_run0_eq : (box36653_11_gram252_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram278_run0 := by decide +kernel

private theorem box36653_11_gram278_run : box36653_11_gram252_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram278_run0 :=
  box36653_11_gram278_run0_eq

private def box36653_11_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram278_run0 0 0 0 8 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram278_left : Option (Grid 11) := box36653_11_gram278_leftRows.map Grid.ofRows
private theorem box36653_11_gram278_left_eq : splitChild? row36653Orientation.signs box36653_11_gram278_run0 0 0 0 8 (74612961007904) false = box36653_11_gram278_left := by decide +kernel

private def box36653_11_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram278_run0 0 0 0 8 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram278_right : Option (Grid 11) := box36653_11_gram278_rightRows.map Grid.ofRows
private theorem box36653_11_gram278_right_eq : splitChild? row36653Orientation.signs box36653_11_gram278_run0 0 0 0 8 (74612961007904) true = box36653_11_gram278_right := by decide +kernel

private theorem box36653_11_gram279_run : box36653_11_gram278_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram278_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram278_left

private def box36653_11_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram278_left 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram279_left : Option (Grid 11) := box36653_11_gram279_leftRows.map Grid.ofRows
private theorem box36653_11_gram279_left_eq : splitChild? row36653Orientation.signs box36653_11_gram278_left 0 0 5 8 (-124518222493662) false = box36653_11_gram279_left := by decide +kernel

private def box36653_11_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram278_left 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram279_right : Option (Grid 11) := box36653_11_gram279_rightRows.map Grid.ofRows
private theorem box36653_11_gram279_right_eq : splitChild? row36653Orientation.signs box36653_11_gram278_left 0 0 5 8 (-124518222493662) true = box36653_11_gram279_right := by decide +kernel

private def box36653_11_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram279_left.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065a8))).map Grid.toRows)
private def box36653_11_gram280_run0 : Option (Grid 11) := box36653_11_gram280_run0Rows.map Grid.ofRows
private theorem box36653_11_gram280_run0_eq : (box36653_11_gram279_left.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065a8)) = box36653_11_gram280_run0 := by decide +kernel

private theorem box36653_11_gram280_run : box36653_11_gram279_left.bind (run row36653Orientation.signs 8 0x605240515480652060524051548065a8) = box36653_11_gram280_run0 :=
  box36653_11_gram280_run0_eq

private def box36653_11_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram280_run0 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram280_left : Option (Grid 11) := box36653_11_gram280_leftRows.map Grid.ofRows
private theorem box36653_11_gram280_left_eq : splitChild? row36653Orientation.signs box36653_11_gram280_run0 0 0 0 5 (186899799350856) false = box36653_11_gram280_left := by decide +kernel

private def box36653_11_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram280_run0 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram280_right : Option (Grid 11) := box36653_11_gram280_rightRows.map Grid.ofRows
private theorem box36653_11_gram280_right_eq : splitChild? row36653Orientation.signs box36653_11_gram280_run0 0 0 0 5 (186899799350856) true = box36653_11_gram280_right := by decide +kernel

private def box36653_11_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram280_left.bind (run row36653Orientation.signs 8 0x605240515480652053206120321064a8a6854085618460523180815021506520))).map Grid.toRows)
private def box36653_11_gram281_run0 : Option (Grid 11) := box36653_11_gram281_run0Rows.map Grid.ofRows
private theorem box36653_11_gram281_run0_eq : (box36653_11_gram280_left.bind (run row36653Orientation.signs 8 0x605240515480652053206120321064a8a6854085618460523180815021506520)) = box36653_11_gram281_run0 := by decide +kernel

private def box36653_11_gram281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram281_run0.bind (run row36653Orientation.signs 8 0x605240515480652053206120321064a8))).map Grid.toRows)
private def box36653_11_gram281_run8 : Option (Grid 11) := box36653_11_gram281_run8Rows.map Grid.ofRows
private theorem box36653_11_gram281_run8_eq : (box36653_11_gram281_run0.bind (run row36653Orientation.signs 8 0x605240515480652053206120321064a8)) = box36653_11_gram281_run8 := by decide +kernel

private theorem box36653_11_gram281_run : box36653_11_gram280_left.bind (run row36653Orientation.signs 16 0x605240515480652053206120321064a8a6854085618460523180815021506520) = box36653_11_gram281_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x605240515480652053206120321064a8a6854085618460523180815021506520 box36653_11_gram281_run0_eq (box36653_11_gram281_run8_eq)

private def box36653_11_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram281_run8 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram281_left : Option (Grid 11) := box36653_11_gram281_leftRows.map Grid.ofRows
private theorem box36653_11_gram281_left_eq : splitChild? row36653Orientation.signs box36653_11_gram281_run8 0 0 0 8 (62136645636465) false = box36653_11_gram281_left := by decide +kernel

private def box36653_11_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram281_run8 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram281_right : Option (Grid 11) := box36653_11_gram281_rightRows.map Grid.ofRows
private theorem box36653_11_gram281_right_eq : splitChild? row36653Orientation.signs box36653_11_gram281_run8 0 0 0 8 (62136645636465) true = box36653_11_gram281_right := by decide +kernel

private def box36653_11_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram281_left.bind (run row36653Orientation.signs 8 0x542054104210428640866084648064314380618461324051643154804380318082508150))).map Grid.toRows)
private def box36653_11_gram282_run0 : Option (Grid 11) := box36653_11_gram282_run0Rows.map Grid.ofRows
private theorem box36653_11_gram282_run0_eq : (box36653_11_gram281_left.bind (run row36653Orientation.signs 8 0x542054104210428640866084648064314380618461324051643154804380318082508150)) = box36653_11_gram282_run0 := by decide +kernel

private def box36653_11_gram282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram282_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408660846480643143806184))).map Grid.toRows)
private def box36653_11_gram282_run8 : Option (Grid 11) := box36653_11_gram282_run8Rows.map Grid.ofRows
private theorem box36653_11_gram282_run8_eq : (box36653_11_gram282_run0.bind (run row36653Orientation.signs 8 0x5420541042104286408660846480643143806184)) = box36653_11_gram282_run8 := by decide +kernel

private def box36653_11_gram282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram282_run8.bind (run row36653Orientation.signs 2 0x54205410))).map Grid.toRows)
private def box36653_11_gram282_run16 : Option (Grid 11) := box36653_11_gram282_run16Rows.map Grid.ofRows
private theorem box36653_11_gram282_run16_eq : (box36653_11_gram282_run8.bind (run row36653Orientation.signs 2 0x54205410)) = box36653_11_gram282_run16 := by decide +kernel

private theorem box36653_11_gram282_run : box36653_11_gram281_left.bind (run row36653Orientation.signs 18 0x542054104210428640866084648064314380618461324051643154804380318082508150) = box36653_11_gram282_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x542054104210428640866084648064314380618461324051643154804380318082508150 box36653_11_gram282_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x5420541042104286408660846480643143806184 box36653_11_gram282_run8_eq (box36653_11_gram282_run16_eq))

def box36653_11_gram282 : Tree 11 := .close 18 0x542054104210428640866084648064314380618461324051643154804380318082508150
private theorem box36653_11_gram282_checked : box36653_11_gram282.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram281_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram282_run (by decide +kernel)

private def box36653_11_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram281_right.bind (run row36653Orientation.signs 8 0x408660846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150))).map Grid.toRows)
private def box36653_11_gram283_run0 : Option (Grid 11) := box36653_11_gram283_run0Rows.map Grid.ofRows
private theorem box36653_11_gram283_run0_eq : (box36653_11_gram281_right.bind (run row36653Orientation.signs 8 0x408660846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150)) = box36653_11_gram283_run0 := by decide +kernel

private def box36653_11_gram283_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram283_run0.bind (run row36653Orientation.signs 8 0x408660846052405165316480318081406520541053a8408640856184a3546052))).map Grid.toRows)
private def box36653_11_gram283_run8 : Option (Grid 11) := box36653_11_gram283_run8Rows.map Grid.ofRows
private theorem box36653_11_gram283_run8_eq : (box36653_11_gram283_run0.bind (run row36653Orientation.signs 8 0x408660846052405165316480318081406520541053a8408640856184a3546052)) = box36653_11_gram283_run8 := by decide +kernel

private def box36653_11_gram283_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram283_run8.bind (run row36653Orientation.signs 8 0x40866084605240516531648031808140))).map Grid.toRows)
private def box36653_11_gram283_run16 : Option (Grid 11) := box36653_11_gram283_run16Rows.map Grid.ofRows
private theorem box36653_11_gram283_run16_eq : (box36653_11_gram283_run8.bind (run row36653Orientation.signs 8 0x40866084605240516531648031808140)) = box36653_11_gram283_run16 := by decide +kernel

private theorem box36653_11_gram283_run : box36653_11_gram281_right.bind (run row36653Orientation.signs 24 0x408660846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150) = box36653_11_gram283_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0x408660846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150 box36653_11_gram283_run0_eq (run_from_eq row36653Orientation.signs 8 8 0x408660846052405165316480318081406520541053a8408640856184a3546052 box36653_11_gram283_run8_eq (box36653_11_gram283_run16_eq))

def box36653_11_gram283 : Tree 11 := .close 24 0x408660846052405165316480318081406520541053a8408640856184a354605240516431658054805380438031808150
private theorem box36653_11_gram283_checked : box36653_11_gram283.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram281_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram283_run (by decide +kernel)

def box36653_11_gram281 : Tree 11 := .split 16 0x605240515480652053206120321064a8a6854085618460523180815021506520 0 8 (62136645636465) box36653_11_gram282 box36653_11_gram283
private theorem box36653_11_gram281_checked : box36653_11_gram281.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram280_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram281_run box36653_11_gram281_left_eq box36653_11_gram281_right_eq box36653_11_gram282_checked box36653_11_gram283_checked

private def box36653_11_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram280_right.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a35460524051548043803260652053203210408560524051658054803180815021506520))).map Grid.toRows)
private def box36653_11_gram284_run0 : Option (Grid 11) := box36653_11_gram284_run0Rows.map Grid.ofRows
private theorem box36653_11_gram284_run0_eq : (box36653_11_gram280_right.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a35460524051548043803260652053203210408560524051658054803180815021506520)) = box36653_11_gram284_run0 := by decide +kernel

private def box36653_11_gram284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram284_run0.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a354605240515480438032606520532032104085))).map Grid.toRows)
private def box36653_11_gram284_run8 : Option (Grid 11) := box36653_11_gram284_run8Rows.map Grid.ofRows
private theorem box36653_11_gram284_run8_eq : (box36653_11_gram284_run0.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a354605240515480438032606520532032104085)) = box36653_11_gram284_run8 := by decide +kernel

private def box36653_11_gram284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram284_run8.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a3546052))).map Grid.toRows)
private def box36653_11_gram284_run16 : Option (Grid 11) := box36653_11_gram284_run16Rows.map Grid.ofRows
private theorem box36653_11_gram284_run16_eq : (box36653_11_gram284_run8.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a3546052)) = box36653_11_gram284_run16 := by decide +kernel

private def box36653_11_gram284_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram284_run16.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a25482546543605242514051658064806520541042104086608464536052))).map Grid.toRows)
private def box36653_11_gram284_run24 : Option (Grid 11) := box36653_11_gram284_run24Rows.map Grid.ofRows
private theorem box36653_11_gram284_run24_eq : (box36653_11_gram284_run16.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a25482546543605242514051658064806520541042104086608464536052)) = box36653_11_gram284_run24 := by decide +kernel

private def box36653_11_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram284_run24.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580))).map Grid.toRows)
private def box36653_11_gram284_run32 : Option (Grid 11) := box36653_11_gram284_run32Rows.map Grid.ofRows
private theorem box36653_11_gram284_run32_eq : (box36653_11_gram284_run24.bind (run row36653Orientation.signs 8 0x421042a64086a685a285826565846084a254825465436052425140516580)) = box36653_11_gram284_run32 := by decide +kernel

private def box36653_11_gram284_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram284_run32.bind (run row36653Orientation.signs 7 0x421042a64086a685a28582656584))).map Grid.toRows)
private def box36653_11_gram284_run40 : Option (Grid 11) := box36653_11_gram284_run40Rows.map Grid.ofRows
private theorem box36653_11_gram284_run40_eq : (box36653_11_gram284_run32.bind (run row36653Orientation.signs 7 0x421042a64086a685a28582656584)) = box36653_11_gram284_run40 := by decide +kernel

private theorem box36653_11_gram284_run : box36653_11_gram280_right.bind (run row36653Orientation.signs 47 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a35460524051548043803260652053203210408560524051658054803180815021506520) = box36653_11_gram284_run40 :=
  run_from_eq row36653Orientation.signs 8 39 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a35460524051548043803260652053203210408560524051658054803180815021506520 box36653_11_gram284_run0_eq (run_from_eq row36653Orientation.signs 8 31 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a354605240515480438032606520532032104085 box36653_11_gram284_run8_eq (run_from_eq row36653Orientation.signs 8 23 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a3546052 box36653_11_gram284_run16_eq (run_from_eq row36653Orientation.signs 8 15 0x421042a64086a685a285826565846084a25482546543605242514051658064806520541042104086608464536052 box36653_11_gram284_run24_eq (run_from_eq row36653Orientation.signs 8 7 0x421042a64086a685a285826565846084a254825465436052425140516580 box36653_11_gram284_run32_eq (box36653_11_gram284_run40_eq)))))

def box36653_11_gram284 : Tree 11 := .close 47 0x421042a64086a685a285826565846084a254825465436052425140516580648065205410421040866084645360524051548043806520532053a8a35460524051548043803260652053203210408560524051658054803180815021506520
private theorem box36653_11_gram284_checked : box36653_11_gram284.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram280_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram284_run (by decide +kernel)

def box36653_11_gram280 : Tree 11 := .split 8 0x605240515480652060524051548065a8 0 5 (186899799350856) box36653_11_gram281 box36653_11_gram284
private theorem box36653_11_gram280_checked : box36653_11_gram280.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram279_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram280_run box36653_11_gram280_left_eq box36653_11_gram280_right_eq box36653_11_gram281_checked box36653_11_gram284_checked

private theorem box36653_11_gram285_run : box36653_11_gram279_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram279_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram279_right

private def box36653_11_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram279_right 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram285_left : Option (Grid 11) := box36653_11_gram285_leftRows.map Grid.ofRows
private theorem box36653_11_gram285_left_eq : splitChild? row36653Orientation.signs box36653_11_gram279_right 0 0 0 5 (186899799350856) false = box36653_11_gram285_left := by decide +kernel

private def box36653_11_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram279_right 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram285_right : Option (Grid 11) := box36653_11_gram285_rightRows.map Grid.ofRows
private theorem box36653_11_gram285_right_eq : splitChild? row36653Orientation.signs box36653_11_gram279_right 0 0 0 5 (186899799350856) true = box36653_11_gram285_right := by decide +kernel

private def box36653_11_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram285_left.bind (run row36653Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box36653_11_gram286_run0 : Option (Grid 11) := box36653_11_gram286_run0Rows.map Grid.ofRows
private theorem box36653_11_gram286_run0_eq : (box36653_11_gram285_left.bind (run row36653Orientation.signs 2 0x61202150)) = box36653_11_gram286_run0 := by decide +kernel

private theorem box36653_11_gram286_run : box36653_11_gram285_left.bind (run row36653Orientation.signs 2 0x61202150) = box36653_11_gram286_run0 :=
  box36653_11_gram286_run0_eq

private def box36653_11_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram286_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram286_left : Option (Grid 11) := box36653_11_gram286_leftRows.map Grid.ofRows
private theorem box36653_11_gram286_left_eq : splitChild? row36653Orientation.signs box36653_11_gram286_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram286_left := by decide +kernel

private def box36653_11_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram286_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram286_right : Option (Grid 11) := box36653_11_gram286_rightRows.map Grid.ofRows
private theorem box36653_11_gram286_right_eq : splitChild? row36653Orientation.signs box36653_11_gram286_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram286_right := by decide +kernel

private def box36653_11_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram286_left.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480538053103210a685a285318082508150))).map Grid.toRows)
private def box36653_11_gram287_run0 : Option (Grid 11) := box36653_11_gram287_run0Rows.map Grid.ofRows
private theorem box36653_11_gram287_run0_eq : (box36653_11_gram286_left.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480538053103210a685a285318082508150)) = box36653_11_gram287_run0 := by decide +kernel

private def box36653_11_gram287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run0.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480))).map Grid.toRows)
private def box36653_11_gram287_run8 : Option (Grid 11) := box36653_11_gram287_run8Rows.map Grid.ofRows
private theorem box36653_11_gram287_run8_eq : (box36653_11_gram287_run0.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480)) = box36653_11_gram287_run8 := by decide +kernel

private def box36653_11_gram287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run8.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120))).map Grid.toRows)
private def box36653_11_gram287_run16 : Option (Grid 11) := box36653_11_gram287_run16Rows.map Grid.ofRows
private theorem box36653_11_gram287_run16_eq : (box36653_11_gram287_run8.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120)) = box36653_11_gram287_run16 := by decide +kernel

private def box36653_11_gram287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run16.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261))).map Grid.toRows)
private def box36653_11_gram287_run24 : Option (Grid 11) := box36653_11_gram287_run24Rows.map Grid.ofRows
private theorem box36653_11_gram287_run24_eq : (box36653_11_gram287_run16.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261)) = box36653_11_gram287_run24 := by decide +kernel

private def box36653_11_gram287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run24.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261))).map Grid.toRows)
private def box36653_11_gram287_run32 : Option (Grid 11) := box36653_11_gram287_run32Rows.map Grid.ofRows
private theorem box36653_11_gram287_run32_eq : (box36653_11_gram287_run24.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261)) = box36653_11_gram287_run32 := by decide +kernel

private def box36653_11_gram287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run32.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a685618460323261))).map Grid.toRows)
private def box36653_11_gram287_run40 : Option (Grid 11) := box36653_11_gram287_run40Rows.map Grid.ofRows
private theorem box36653_11_gram287_run40_eq : (box36653_11_gram287_run32.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a685618460323261)) = box36653_11_gram287_run40 := by decide +kernel

private def box36653_11_gram287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run40.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a1856184816260323261))).map Grid.toRows)
private def box36653_11_gram287_run48 : Option (Grid 11) := box36653_11_gram287_run48Rows.map Grid.ofRows
private theorem box36653_11_gram287_run48_eq : (box36653_11_gram287_run40.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a1856184816260323261)) = box36653_11_gram287_run48 := by decide +kernel

private def box36653_11_gram287_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run48.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520))).map Grid.toRows)
private def box36653_11_gram287_run56 : Option (Grid 11) := box36653_11_gram287_run56Rows.map Grid.ofRows
private theorem box36653_11_gram287_run56_eq : (box36653_11_gram287_run48.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520)) = box36653_11_gram287_run56 := by decide +kernel

private def box36653_11_gram287_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run56.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a162816260526132))).map Grid.toRows)
private def box36653_11_gram287_run64 : Option (Grid 11) := box36653_11_gram287_run64Rows.map Grid.ofRows
private theorem box36653_11_gram287_run64_eq : (box36653_11_gram287_run56.bind (run row36653Orientation.signs 8 0x108681a5a18560a46184a083a162816260526132)) = box36653_11_gram287_run64 := by decide +kernel

private def box36653_11_gram287_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram287_run64.bind (run row36653Orientation.signs 2 0x108681a5))).map Grid.toRows)
private def box36653_11_gram287_run72 : Option (Grid 11) := box36653_11_gram287_run72Rows.map Grid.ofRows
private theorem box36653_11_gram287_run72_eq : (box36653_11_gram287_run64.bind (run row36653Orientation.signs 2 0x108681a5)) = box36653_11_gram287_run72 := by decide +kernel

private theorem box36653_11_gram287_run : box36653_11_gram286_left.bind (run row36653Orientation.signs 74 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480538053103210a685a285318082508150) = box36653_11_gram287_run72 :=
  run_from_eq row36653Orientation.signs 8 66 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480538053103210a685a285318082508150 box36653_11_gram287_run0_eq (run_from_eq row36653Orientation.signs 8 58 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480 box36653_11_gram287_run8_eq (run_from_eq row36653Orientation.signs 8 50 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120 box36653_11_gram287_run16_eq (run_from_eq row36653Orientation.signs 8 42 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261 box36653_11_gram287_run24_eq (run_from_eq row36653Orientation.signs 8 34 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261 box36653_11_gram287_run32_eq (run_from_eq row36653Orientation.signs 8 26 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a685618460323261 box36653_11_gram287_run40_eq (run_from_eq row36653Orientation.signs 8 18 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a1856184816260323261 box36653_11_gram287_run48_eq (run_from_eq row36653Orientation.signs 8 10 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520 box36653_11_gram287_run56_eq (run_from_eq row36653Orientation.signs 8 2 0x108681a5a18560a46184a083a162816260526132 box36653_11_gram287_run64_eq (box36653_11_gram287_run72_eq)))))))))

def box36653_11_gram287 : Tree 11 := .close 74 0x108681a5a18560a46184a083a1628162605261324081a361326164a0a680318082306520612031206510a185618481626032326164a0326061203120a68561846032326164a0326065206120a685618460323261405164a0548065206120618460323261405164a054806184405164a054806120a0833260a350a085a052603240515480538053103210a685a285318082508150
private theorem box36653_11_gram287_checked : box36653_11_gram287.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram286_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram287_run (by decide +kernel)

private def box36653_11_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram286_right.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8a685a285a18565824081318082508150))).map Grid.toRows)
private def box36653_11_gram288_run0 : Option (Grid 11) := box36653_11_gram288_run0Rows.map Grid.ofRows
private theorem box36653_11_gram288_run0_eq : (box36653_11_gram286_right.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8a685a285a18565824081318082508150)) = box36653_11_gram288_run0 := by decide +kernel

private def box36653_11_gram288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram288_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8))).map Grid.toRows)
private def box36653_11_gram288_run8 : Option (Grid 11) := box36653_11_gram288_run8Rows.map Grid.ofRows
private theorem box36653_11_gram288_run8_eq : (box36653_11_gram288_run0.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8)) = box36653_11_gram288_run8 := by decide +kernel

private def box36653_11_gram288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram288_run8.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a260323261))).map Grid.toRows)
private def box36653_11_gram288_run16 : Option (Grid 11) := box36653_11_gram288_run16Rows.map Grid.ofRows
private theorem box36653_11_gram288_run16_eq : (box36653_11_gram288_run8.bind (run row36653Orientation.signs 8 0x1083816231626132326161203120618481626032326164a0618461a260323261)) = box36653_11_gram288_run16 := by decide +kernel

private def box36653_11_gram288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram288_run16.bind (run row36653Orientation.signs 8 0x10838162316261323261612031206184))).map Grid.toRows)
private def box36653_11_gram288_run24 : Option (Grid 11) := box36653_11_gram288_run24Rows.map Grid.ofRows
private theorem box36653_11_gram288_run24_eq : (box36653_11_gram288_run16.bind (run row36653Orientation.signs 8 0x10838162316261323261612031206184)) = box36653_11_gram288_run24 := by decide +kernel

private theorem box36653_11_gram288_run : box36653_11_gram286_right.bind (run row36653Orientation.signs 32 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8a685a285a18565824081318082508150) = box36653_11_gram288_run24 :=
  run_from_eq row36653Orientation.signs 8 24 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8a685a285a18565824081318082508150 box36653_11_gram288_run0_eq (run_from_eq row36653Orientation.signs 8 16 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8 box36653_11_gram288_run8_eq (run_from_eq row36653Orientation.signs 8 8 0x1083816231626132326161203120618481626032326164a0618461a260323261 box36653_11_gram288_run16_eq (box36653_11_gram288_run24_eq)))

def box36653_11_gram288 : Tree 11 := .close 32 0x1083816231626132326161203120618481626032326164a0618461a26032326164a0a180a085618461a2a052321064a8a685a285a18565824081318082508150
private theorem box36653_11_gram288_checked : box36653_11_gram288.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram286_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram288_run (by decide +kernel)

def box36653_11_gram286 : Tree 11 := .split 2 0x61202150 5 8 (-112041907122223) box36653_11_gram287 box36653_11_gram288
private theorem box36653_11_gram286_checked : box36653_11_gram286.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram285_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram286_run box36653_11_gram286_left_eq box36653_11_gram286_right_eq box36653_11_gram287_checked box36653_11_gram288_checked

private def box36653_11_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram285_right.bind (run row36653Orientation.signs 3 0x425161202150))).map Grid.toRows)
private def box36653_11_gram289_run0 : Option (Grid 11) := box36653_11_gram289_run0Rows.map Grid.ofRows
private theorem box36653_11_gram289_run0_eq : (box36653_11_gram285_right.bind (run row36653Orientation.signs 3 0x425161202150)) = box36653_11_gram289_run0 := by decide +kernel

private theorem box36653_11_gram289_run : box36653_11_gram285_right.bind (run row36653Orientation.signs 3 0x425161202150) = box36653_11_gram289_run0 :=
  box36653_11_gram289_run0_eq

private def box36653_11_gram289_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram289_run0 0 0 5 8 (-112041907122223) false).map Grid.toRows)
private def box36653_11_gram289_left : Option (Grid 11) := box36653_11_gram289_leftRows.map Grid.ofRows
private theorem box36653_11_gram289_left_eq : splitChild? row36653Orientation.signs box36653_11_gram289_run0 0 0 5 8 (-112041907122223) false = box36653_11_gram289_left := by decide +kernel

private def box36653_11_gram289_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram289_run0 0 0 5 8 (-112041907122223) true).map Grid.toRows)
private def box36653_11_gram289_right : Option (Grid 11) := box36653_11_gram289_rightRows.map Grid.ofRows
private theorem box36653_11_gram289_right_eq : splitChild? row36653Orientation.signs box36653_11_gram289_run0 0 0 5 8 (-112041907122223) true = box36653_11_gram289_right := by decide +kernel

private def box36653_11_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram289_left.bind (run row36653Orientation.signs 8 0x40516184548064a8a68540515480652061206032405154805310321040516580548031808150))).map Grid.toRows)
private def box36653_11_gram290_run0 : Option (Grid 11) := box36653_11_gram290_run0Rows.map Grid.ofRows
private theorem box36653_11_gram290_run0_eq : (box36653_11_gram289_left.bind (run row36653Orientation.signs 8 0x40516184548064a8a68540515480652061206032405154805310321040516580548031808150)) = box36653_11_gram290_run0 := by decide +kernel

private def box36653_11_gram290_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram290_run0.bind (run row36653Orientation.signs 8 0x40516184548064a8a685405154806520612060324051))).map Grid.toRows)
private def box36653_11_gram290_run8 : Option (Grid 11) := box36653_11_gram290_run8Rows.map Grid.ofRows
private theorem box36653_11_gram290_run8_eq : (box36653_11_gram290_run0.bind (run row36653Orientation.signs 8 0x40516184548064a8a685405154806520612060324051)) = box36653_11_gram290_run8 := by decide +kernel

private def box36653_11_gram290_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram290_run8.bind (run row36653Orientation.signs 3 0x405161845480))).map Grid.toRows)
private def box36653_11_gram290_run16 : Option (Grid 11) := box36653_11_gram290_run16Rows.map Grid.ofRows
private theorem box36653_11_gram290_run16_eq : (box36653_11_gram290_run8.bind (run row36653Orientation.signs 3 0x405161845480)) = box36653_11_gram290_run16 := by decide +kernel

private theorem box36653_11_gram290_run : box36653_11_gram289_left.bind (run row36653Orientation.signs 19 0x40516184548064a8a68540515480652061206032405154805310321040516580548031808150) = box36653_11_gram290_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x40516184548064a8a68540515480652061206032405154805310321040516580548031808150 box36653_11_gram290_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x40516184548064a8a685405154806520612060324051 box36653_11_gram290_run8_eq (box36653_11_gram290_run16_eq))

private def box36653_11_gram290_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram290_run16 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram290_left : Option (Grid 11) := box36653_11_gram290_leftRows.map Grid.ofRows
private theorem box36653_11_gram290_left_eq : splitChild? row36653Orientation.signs box36653_11_gram290_run16 0 0 0 8 (62136645636465) false = box36653_11_gram290_left := by decide +kernel

private def box36653_11_gram290_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram290_run16 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram290_right : Option (Grid 11) := box36653_11_gram290_rightRows.map Grid.ofRows
private theorem box36653_11_gram290_right_eq : splitChild? row36653Orientation.signs box36653_11_gram290_run16 0 0 0 8 (62136645636465) true = box36653_11_gram290_right := by decide +kernel

private def box36653_11_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram290_left.bind (run row36653Orientation.signs 8 0x8410408664a281626152605265314286a685a285618464536582423153804380318082508150))).map Grid.toRows)
private def box36653_11_gram291_run0 : Option (Grid 11) := box36653_11_gram291_run0Rows.map Grid.ofRows
private theorem box36653_11_gram291_run0_eq : (box36653_11_gram290_left.bind (run row36653Orientation.signs 8 0x8410408664a281626152605265314286a685a285618464536582423153804380318082508150)) = box36653_11_gram291_run0 := by decide +kernel

private def box36653_11_gram291_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram291_run0.bind (run row36653Orientation.signs 8 0x8410408664a281626152605265314286a685a2856184))).map Grid.toRows)
private def box36653_11_gram291_run8 : Option (Grid 11) := box36653_11_gram291_run8Rows.map Grid.ofRows
private theorem box36653_11_gram291_run8_eq : (box36653_11_gram291_run0.bind (run row36653Orientation.signs 8 0x8410408664a281626152605265314286a685a2856184)) = box36653_11_gram291_run8 := by decide +kernel

private def box36653_11_gram291_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram291_run8.bind (run row36653Orientation.signs 3 0x8410408664a2))).map Grid.toRows)
private def box36653_11_gram291_run16 : Option (Grid 11) := box36653_11_gram291_run16Rows.map Grid.ofRows
private theorem box36653_11_gram291_run16_eq : (box36653_11_gram291_run8.bind (run row36653Orientation.signs 3 0x8410408664a2)) = box36653_11_gram291_run16 := by decide +kernel

private theorem box36653_11_gram291_run : box36653_11_gram290_left.bind (run row36653Orientation.signs 19 0x8410408664a281626152605265314286a685a285618464536582423153804380318082508150) = box36653_11_gram291_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x8410408664a281626152605265314286a685a285618464536582423153804380318082508150 box36653_11_gram291_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x8410408664a281626152605265314286a685a2856184 box36653_11_gram291_run8_eq (box36653_11_gram291_run16_eq))

def box36653_11_gram291 : Tree 11 := .close 19 0x8410408664a281626152605265314286a685a285618464536582423153804380318082508150
private theorem box36653_11_gram291_checked : box36653_11_gram291.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram290_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram291_run (by decide +kernel)

private def box36653_11_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram290_right.bind (run row36653Orientation.signs 8 0x1086618481626052613232616531643132606120618460526431658053804380318082508150))).map Grid.toRows)
private def box36653_11_gram292_run0 : Option (Grid 11) := box36653_11_gram292_run0Rows.map Grid.ofRows
private theorem box36653_11_gram292_run0_eq : (box36653_11_gram290_right.bind (run row36653Orientation.signs 8 0x1086618481626052613232616531643132606120618460526431658053804380318082508150)) = box36653_11_gram292_run0 := by decide +kernel

private def box36653_11_gram292_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram292_run0.bind (run row36653Orientation.signs 8 0x10866184816260526132326165316431326061206184))).map Grid.toRows)
private def box36653_11_gram292_run8 : Option (Grid 11) := box36653_11_gram292_run8Rows.map Grid.ofRows
private theorem box36653_11_gram292_run8_eq : (box36653_11_gram292_run0.bind (run row36653Orientation.signs 8 0x10866184816260526132326165316431326061206184)) = box36653_11_gram292_run8 := by decide +kernel

private def box36653_11_gram292_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram292_run8.bind (run row36653Orientation.signs 3 0x108661848162))).map Grid.toRows)
private def box36653_11_gram292_run16 : Option (Grid 11) := box36653_11_gram292_run16Rows.map Grid.ofRows
private theorem box36653_11_gram292_run16_eq : (box36653_11_gram292_run8.bind (run row36653Orientation.signs 3 0x108661848162)) = box36653_11_gram292_run16 := by decide +kernel

private theorem box36653_11_gram292_run : box36653_11_gram290_right.bind (run row36653Orientation.signs 19 0x1086618481626052613232616531643132606120618460526431658053804380318082508150) = box36653_11_gram292_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x1086618481626052613232616531643132606120618460526431658053804380318082508150 box36653_11_gram292_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x10866184816260526132326165316431326061206184 box36653_11_gram292_run8_eq (box36653_11_gram292_run16_eq))

def box36653_11_gram292 : Tree 11 := .close 19 0x1086618481626052613232616531643132606120618460526431658053804380318082508150
private theorem box36653_11_gram292_checked : box36653_11_gram292.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram290_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram292_run (by decide +kernel)

def box36653_11_gram290 : Tree 11 := .split 19 0x40516184548064a8a68540515480652061206032405154805310321040516580548031808150 0 8 (62136645636465) box36653_11_gram291 box36653_11_gram292
private theorem box36653_11_gram290_checked : box36653_11_gram290.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram289_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram290_run box36653_11_gram290_left_eq box36653_11_gram290_right_eq box36653_11_gram291_checked box36653_11_gram292_checked

private def box36653_11_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram289_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram293_run0 : Option (Grid 11) := box36653_11_gram293_run0Rows.map Grid.ofRows
private theorem box36653_11_gram293_run0_eq : (box36653_11_gram289_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram293_run0 := by decide +kernel

private theorem box36653_11_gram293_run : box36653_11_gram289_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram293_run0 :=
  box36653_11_gram293_run0_eq

private def box36653_11_gram293_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram293_run0 0 0 0 8 (62136645636465) false).map Grid.toRows)
private def box36653_11_gram293_left : Option (Grid 11) := box36653_11_gram293_leftRows.map Grid.ofRows
private theorem box36653_11_gram293_left_eq : splitChild? row36653Orientation.signs box36653_11_gram293_run0 0 0 0 8 (62136645636465) false = box36653_11_gram293_left := by decide +kernel

private def box36653_11_gram293_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram293_run0 0 0 0 8 (62136645636465) true).map Grid.toRows)
private def box36653_11_gram293_right : Option (Grid 11) := box36653_11_gram293_rightRows.map Grid.ofRows
private theorem box36653_11_gram293_right_eq : splitChild? row36653Orientation.signs box36653_11_gram293_run0 0 0 0 8 (62136645636465) true = box36653_11_gram293_right := by decide +kernel

private def box36653_11_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram293_left.bind (run row36653Orientation.signs 8 0x106331626152605232616531618464536582538043803280318082508150))).map Grid.toRows)
private def box36653_11_gram294_run0 : Option (Grid 11) := box36653_11_gram294_run0Rows.map Grid.ofRows
private theorem box36653_11_gram294_run0_eq : (box36653_11_gram293_left.bind (run row36653Orientation.signs 8 0x106331626152605232616531618464536582538043803280318082508150)) = box36653_11_gram294_run0 := by decide +kernel

private def box36653_11_gram294_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram294_run0.bind (run row36653Orientation.signs 7 0x1063316261526052326165316184))).map Grid.toRows)
private def box36653_11_gram294_run8 : Option (Grid 11) := box36653_11_gram294_run8Rows.map Grid.ofRows
private theorem box36653_11_gram294_run8_eq : (box36653_11_gram294_run0.bind (run row36653Orientation.signs 7 0x1063316261526052326165316184)) = box36653_11_gram294_run8 := by decide +kernel

private theorem box36653_11_gram294_run : box36653_11_gram293_left.bind (run row36653Orientation.signs 15 0x106331626152605232616531618464536582538043803280318082508150) = box36653_11_gram294_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x106331626152605232616531618464536582538043803280318082508150 box36653_11_gram294_run0_eq (box36653_11_gram294_run8_eq)

def box36653_11_gram294 : Tree 11 := .close 15 0x106331626152605232616531618464536582538043803280318082508150
private theorem box36653_11_gram294_checked : box36653_11_gram294.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram293_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram294_run (by decide +kernel)

private def box36653_11_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram293_right.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431432143803210428661846453658240814231548053804380318082508150))).map Grid.toRows)
private def box36653_11_gram295_run0 : Option (Grid 11) := box36653_11_gram295_run0Rows.map Grid.ofRows
private theorem box36653_11_gram295_run0_eq : (box36653_11_gram293_right.bind (run row36653Orientation.signs 8 0x10844063816261526052405265315431432143803210428661846453658240814231548053804380318082508150)) = box36653_11_gram295_run0 := by decide +kernel

private def box36653_11_gram295_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram295_run0.bind (run row36653Orientation.signs 8 0x108440638162615260524052653154314321438032104286618464536582))).map Grid.toRows)
private def box36653_11_gram295_run8 : Option (Grid 11) := box36653_11_gram295_run8Rows.map Grid.ofRows
private theorem box36653_11_gram295_run8_eq : (box36653_11_gram295_run0.bind (run row36653Orientation.signs 8 0x108440638162615260524052653154314321438032104286618464536582)) = box36653_11_gram295_run8 := by decide +kernel

private def box36653_11_gram295_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram295_run8.bind (run row36653Orientation.signs 7 0x1084406381626152605240526531))).map Grid.toRows)
private def box36653_11_gram295_run16 : Option (Grid 11) := box36653_11_gram295_run16Rows.map Grid.ofRows
private theorem box36653_11_gram295_run16_eq : (box36653_11_gram295_run8.bind (run row36653Orientation.signs 7 0x1084406381626152605240526531)) = box36653_11_gram295_run16 := by decide +kernel

private theorem box36653_11_gram295_run : box36653_11_gram293_right.bind (run row36653Orientation.signs 23 0x10844063816261526052405265315431432143803210428661846453658240814231548053804380318082508150) = box36653_11_gram295_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x10844063816261526052405265315431432143803210428661846453658240814231548053804380318082508150 box36653_11_gram295_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x108440638162615260524052653154314321438032104286618464536582 box36653_11_gram295_run8_eq (box36653_11_gram295_run16_eq))

def box36653_11_gram295 : Tree 11 := .close 23 0x10844063816261526052405265315431432143803210428661846453658240814231548053804380318082508150
private theorem box36653_11_gram295_checked : box36653_11_gram295.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram293_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram295_run (by decide +kernel)

def box36653_11_gram293 : Tree 11 := .split 3 0x531031808150 0 8 (62136645636465) box36653_11_gram294 box36653_11_gram295
private theorem box36653_11_gram293_checked : box36653_11_gram293.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram289_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram293_run box36653_11_gram293_left_eq box36653_11_gram293_right_eq box36653_11_gram294_checked box36653_11_gram295_checked

def box36653_11_gram289 : Tree 11 := .split 3 0x425161202150 5 8 (-112041907122223) box36653_11_gram290 box36653_11_gram293
private theorem box36653_11_gram289_checked : box36653_11_gram289.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram285_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram289_run box36653_11_gram289_left_eq box36653_11_gram289_right_eq box36653_11_gram290_checked box36653_11_gram293_checked

def box36653_11_gram285 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram286 box36653_11_gram289
private theorem box36653_11_gram285_checked : box36653_11_gram285.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram279_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram285_run box36653_11_gram285_left_eq box36653_11_gram285_right_eq box36653_11_gram286_checked box36653_11_gram289_checked

def box36653_11_gram279 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram280 box36653_11_gram285
private theorem box36653_11_gram279_checked : box36653_11_gram279.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram278_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram279_run box36653_11_gram279_left_eq box36653_11_gram279_right_eq box36653_11_gram280_checked box36653_11_gram285_checked

private def box36653_11_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram278_right.bind (run row36653Orientation.signs 1 0x4380))).map Grid.toRows)
private def box36653_11_gram296_run0 : Option (Grid 11) := box36653_11_gram296_run0Rows.map Grid.ofRows
private theorem box36653_11_gram296_run0_eq : (box36653_11_gram278_right.bind (run row36653Orientation.signs 1 0x4380)) = box36653_11_gram296_run0 := by decide +kernel

private theorem box36653_11_gram296_run : box36653_11_gram278_right.bind (run row36653Orientation.signs 1 0x4380) = box36653_11_gram296_run0 :=
  box36653_11_gram296_run0_eq

private def box36653_11_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram296_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram296_left : Option (Grid 11) := box36653_11_gram296_leftRows.map Grid.ofRows
private theorem box36653_11_gram296_left_eq : splitChild? row36653Orientation.signs box36653_11_gram296_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram296_left := by decide +kernel

private def box36653_11_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram296_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram296_right : Option (Grid 11) := box36653_11_gram296_rightRows.map Grid.ofRows
private theorem box36653_11_gram296_right_eq : splitChild? row36653Orientation.signs box36653_11_gram296_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram296_right := by decide +kernel

private def box36653_11_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram296_left.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a6436052405164315480438064306520612040856184605240516580548031808150))).map Grid.toRows)
private def box36653_11_gram297_run0 : Option (Grid 11) := box36653_11_gram297_run0Rows.map Grid.ofRows
private theorem box36653_11_gram297_run0_eq : (box36653_11_gram296_left.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a6436052405164315480438064306520612040856184605240516580548031808150)) = box36653_11_gram297_run0 := by decide +kernel

private def box36653_11_gram297_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram297_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a64360524051643154804380643065206120))).map Grid.toRows)
private def box36653_11_gram297_run8 : Option (Grid 11) := box36653_11_gram297_run8Rows.map Grid.ofRows
private theorem box36653_11_gram297_run8_eq : (box36653_11_gram297_run0.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a64360524051643154804380643065206120)) = box36653_11_gram297_run8 := by decide +kernel

private def box36653_11_gram297_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram297_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a643))).map Grid.toRows)
private def box36653_11_gram297_run16 : Option (Grid 11) := box36653_11_gram297_run16Rows.map Grid.ofRows
private theorem box36653_11_gram297_run16_eq : (box36653_11_gram297_run8.bind (run row36653Orientation.signs 8 0x80646052405150416480541065a84086a643)) = box36653_11_gram297_run16 := by decide +kernel

private def box36653_11_gram297_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram297_run16.bind (run row36653Orientation.signs 1 0x8064))).map Grid.toRows)
private def box36653_11_gram297_run24 : Option (Grid 11) := box36653_11_gram297_run24Rows.map Grid.ofRows
private theorem box36653_11_gram297_run24_eq : (box36653_11_gram297_run16.bind (run row36653Orientation.signs 1 0x8064)) = box36653_11_gram297_run24 := by decide +kernel

private theorem box36653_11_gram297_run : box36653_11_gram296_left.bind (run row36653Orientation.signs 25 0x80646052405150416480541065a84086a6436052405164315480438064306520612040856184605240516580548031808150) = box36653_11_gram297_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x80646052405150416480541065a84086a6436052405164315480438064306520612040856184605240516580548031808150 box36653_11_gram297_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x80646052405150416480541065a84086a64360524051643154804380643065206120 box36653_11_gram297_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x80646052405150416480541065a84086a643 box36653_11_gram297_run16_eq (box36653_11_gram297_run24_eq)))

def box36653_11_gram297 : Tree 11 := .close 25 0x80646052405150416480541065a84086a6436052405164315480438064306520612040856184605240516580548031808150
private theorem box36653_11_gram297_checked : box36653_11_gram297.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram296_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram297_run (by decide +kernel)

private theorem box36653_11_gram298_run : box36653_11_gram296_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram296_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram296_right

private def box36653_11_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram296_right 0 0 0 5 (186899799350856) false).map Grid.toRows)
private def box36653_11_gram298_left : Option (Grid 11) := box36653_11_gram298_leftRows.map Grid.ofRows
private theorem box36653_11_gram298_left_eq : splitChild? row36653Orientation.signs box36653_11_gram296_right 0 0 0 5 (186899799350856) false = box36653_11_gram298_left := by decide +kernel

private def box36653_11_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram296_right 0 0 0 5 (186899799350856) true).map Grid.toRows)
private def box36653_11_gram298_right : Option (Grid 11) := box36653_11_gram298_rightRows.map Grid.ofRows
private theorem box36653_11_gram298_right_eq : splitChild? row36653Orientation.signs box36653_11_gram296_right 0 0 0 5 (186899799350856) true = box36653_11_gram298_right := by decide +kernel

private def box36653_11_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram298_left.bind (run row36653Orientation.signs 8 0x61206032405154803210408540515480318081502150))).map Grid.toRows)
private def box36653_11_gram299_run0 : Option (Grid 11) := box36653_11_gram299_run0Rows.map Grid.ofRows
private theorem box36653_11_gram299_run0_eq : (box36653_11_gram298_left.bind (run row36653Orientation.signs 8 0x61206032405154803210408540515480318081502150)) = box36653_11_gram299_run0 := by decide +kernel

private def box36653_11_gram299_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram299_run0.bind (run row36653Orientation.signs 3 0x612060324051))).map Grid.toRows)
private def box36653_11_gram299_run8 : Option (Grid 11) := box36653_11_gram299_run8Rows.map Grid.ofRows
private theorem box36653_11_gram299_run8_eq : (box36653_11_gram299_run0.bind (run row36653Orientation.signs 3 0x612060324051)) = box36653_11_gram299_run8 := by decide +kernel

private theorem box36653_11_gram299_run : box36653_11_gram298_left.bind (run row36653Orientation.signs 11 0x61206032405154803210408540515480318081502150) = box36653_11_gram299_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x61206032405154803210408540515480318081502150 box36653_11_gram299_run0_eq (box36653_11_gram299_run8_eq)

private def box36653_11_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram299_run8 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram299_left : Option (Grid 11) := box36653_11_gram299_leftRows.map Grid.ofRows
private theorem box36653_11_gram299_left_eq : splitChild? row36653Orientation.signs box36653_11_gram299_run8 0 0 0 8 (87089276379343) false = box36653_11_gram299_left := by decide +kernel

private def box36653_11_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram299_run8 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram299_right : Option (Grid 11) := box36653_11_gram299_rightRows.map Grid.ofRows
private theorem box36653_11_gram299_right_eq : splitChild? row36653Orientation.signs box36653_11_gram299_run8 0 0 0 8 (87089276379343) true = box36653_11_gram299_right := by decide +kernel

private def box36653_11_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram299_left.bind (run row36653Orientation.signs 8 0x81628142826182306120421042866184816260523261653164316120618460323261643153804380531061846483405154804380318082508150))).map Grid.toRows)
private def box36653_11_gram300_run0 : Option (Grid 11) := box36653_11_gram300_run0Rows.map Grid.ofRows
private theorem box36653_11_gram300_run0_eq : (box36653_11_gram299_left.bind (run row36653Orientation.signs 8 0x81628142826182306120421042866184816260523261653164316120618460323261643153804380531061846483405154804380318082508150)) = box36653_11_gram300_run0 := by decide +kernel

private def box36653_11_gram300_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram300_run0.bind (run row36653Orientation.signs 8 0x816281428261823061204210428661848162605232616531643161206184603232616431538043805310))).map Grid.toRows)
private def box36653_11_gram300_run8 : Option (Grid 11) := box36653_11_gram300_run8Rows.map Grid.ofRows
private theorem box36653_11_gram300_run8_eq : (box36653_11_gram300_run0.bind (run row36653Orientation.signs 8 0x816281428261823061204210428661848162605232616531643161206184603232616431538043805310)) = box36653_11_gram300_run8 := by decide +kernel

private def box36653_11_gram300_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram300_run8.bind (run row36653Orientation.signs 8 0x8162814282618230612042104286618481626052326165316431))).map Grid.toRows)
private def box36653_11_gram300_run16 : Option (Grid 11) := box36653_11_gram300_run16Rows.map Grid.ofRows
private theorem box36653_11_gram300_run16_eq : (box36653_11_gram300_run8.bind (run row36653Orientation.signs 8 0x8162814282618230612042104286618481626052326165316431)) = box36653_11_gram300_run16 := by decide +kernel

private def box36653_11_gram300_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram300_run16.bind (run row36653Orientation.signs 5 0x81628142826182306120))).map Grid.toRows)
private def box36653_11_gram300_run24 : Option (Grid 11) := box36653_11_gram300_run24Rows.map Grid.ofRows
private theorem box36653_11_gram300_run24_eq : (box36653_11_gram300_run16.bind (run row36653Orientation.signs 5 0x81628142826182306120)) = box36653_11_gram300_run24 := by decide +kernel

private theorem box36653_11_gram300_run : box36653_11_gram299_left.bind (run row36653Orientation.signs 29 0x81628142826182306120421042866184816260523261653164316120618460323261643153804380531061846483405154804380318082508150) = box36653_11_gram300_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x81628142826182306120421042866184816260523261653164316120618460323261643153804380531061846483405154804380318082508150 box36653_11_gram300_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x816281428261823061204210428661848162605232616531643161206184603232616431538043805310 box36653_11_gram300_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x8162814282618230612042104286618481626052326165316431 box36653_11_gram300_run16_eq (box36653_11_gram300_run24_eq)))

def box36653_11_gram300 : Tree 11 := .close 29 0x81628142826182306120421042866184816260523261653164316120618460323261643153804380531061846483405154804380318082508150
private theorem box36653_11_gram300_checked : box36653_11_gram300.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram299_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram300_run (by decide +kernel)

private def box36653_11_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram299_right.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065a86184a64360526580438031808150))).map Grid.toRows)
private def box36653_11_gram301_run0 : Option (Grid 11) := box36653_11_gram301_run0Rows.map Grid.ofRows
private theorem box36653_11_gram301_run0_eq : (box36653_11_gram299_right.bind (run row36653Orientation.signs 8 0x504140864063605264316520612065a86184a64360526580438031808150)) = box36653_11_gram301_run0 := by decide +kernel

private def box36653_11_gram301_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram301_run0.bind (run row36653Orientation.signs 7 0x5041408640636052643165206120))).map Grid.toRows)
private def box36653_11_gram301_run8 : Option (Grid 11) := box36653_11_gram301_run8Rows.map Grid.ofRows
private theorem box36653_11_gram301_run8_eq : (box36653_11_gram301_run0.bind (run row36653Orientation.signs 7 0x5041408640636052643165206120)) = box36653_11_gram301_run8 := by decide +kernel

private theorem box36653_11_gram301_run : box36653_11_gram299_right.bind (run row36653Orientation.signs 15 0x504140864063605264316520612065a86184a64360526580438031808150) = box36653_11_gram301_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x504140864063605264316520612065a86184a64360526580438031808150 box36653_11_gram301_run0_eq (box36653_11_gram301_run8_eq)

def box36653_11_gram301 : Tree 11 := .close 15 0x504140864063605264316520612065a86184a64360526580438031808150
private theorem box36653_11_gram301_checked : box36653_11_gram301.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram299_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram301_run (by decide +kernel)

def box36653_11_gram299 : Tree 11 := .split 11 0x61206032405154803210408540515480318081502150 0 8 (87089276379343) box36653_11_gram300 box36653_11_gram301
private theorem box36653_11_gram299_checked : box36653_11_gram299.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram298_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram299_run box36653_11_gram299_left_eq box36653_11_gram299_right_eq box36653_11_gram300_checked box36653_11_gram301_checked

private def box36653_11_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram298_right.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a384605240515480438065205320321040856052405165805480318081502150))).map Grid.toRows)
private def box36653_11_gram302_run0 : Option (Grid 11) := box36653_11_gram302_run0Rows.map Grid.ofRows
private theorem box36653_11_gram302_run0_eq : (box36653_11_gram298_right.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a384605240515480438065205320321040856052405165805480318081502150)) = box36653_11_gram302_run0 := by decide +kernel

private def box36653_11_gram302_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_run0.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a3846052405154804380652053203210))).map Grid.toRows)
private def box36653_11_gram302_run8 : Option (Grid 11) := box36653_11_gram302_run8Rows.map Grid.ofRows
private theorem box36653_11_gram302_run8_eq : (box36653_11_gram302_run0.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a3846052405154804380652053203210)) = box36653_11_gram302_run8 := by decide +kernel

private def box36653_11_gram302_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_run8.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520))).map Grid.toRows)
private def box36653_11_gram302_run16 : Option (Grid 11) := box36653_11_gram302_run16Rows.map Grid.ofRows
private theorem box36653_11_gram302_run16_eq : (box36653_11_gram302_run8.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520)) = box36653_11_gram302_run16 := by decide +kernel

private def box36653_11_gram302_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_run16.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260))).map Grid.toRows)
private def box36653_11_gram302_run24 : Option (Grid 11) := box36653_11_gram302_run24Rows.map Grid.ofRows
private theorem box36653_11_gram302_run24_eq : (box36653_11_gram302_run16.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260)) = box36653_11_gram302_run24 := by decide +kernel

private def box36653_11_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_run24.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320))).map Grid.toRows)
private def box36653_11_gram302_run32 : Option (Grid 11) := box36653_11_gram302_run32Rows.map Grid.ofRows
private theorem box36653_11_gram302_run32_eq : (box36653_11_gram302_run24.bind (run row36653Orientation.signs 8 0x53a8a685a354605240515480438065205320)) = box36653_11_gram302_run32 := by decide +kernel

private def box36653_11_gram302_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_run32.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram302_run40 : Option (Grid 11) := box36653_11_gram302_run40Rows.map Grid.ofRows
private theorem box36653_11_gram302_run40_eq : (box36653_11_gram302_run32.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram302_run40 := by decide +kernel

private theorem box36653_11_gram302_run : box36653_11_gram298_right.bind (run row36653Orientation.signs 41 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a384605240515480438065205320321040856052405165805480318081502150) = box36653_11_gram302_run40 :=
  run_from_eq row36653Orientation.signs 8 33 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a384605240515480438065205320321040856052405165805480318081502150 box36653_11_gram302_run0_eq (run_from_eq row36653Orientation.signs 8 25 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a3846052405154804380652053203210 box36653_11_gram302_run8_eq (run_from_eq row36653Orientation.signs 8 17 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520 box36653_11_gram302_run16_eq (run_from_eq row36653Orientation.signs 8 9 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260 box36653_11_gram302_run24_eq (run_from_eq row36653Orientation.signs 8 1 0x53a8a685a354605240515480438065205320 box36653_11_gram302_run32_eq (box36653_11_gram302_run40_eq)))))

private def box36653_11_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram302_run40 0 0 0 8 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram302_left : Option (Grid 11) := box36653_11_gram302_leftRows.map Grid.ofRows
private theorem box36653_11_gram302_left_eq : splitChild? row36653Orientation.signs box36653_11_gram302_run40 0 0 0 8 (87089276379343) false = box36653_11_gram302_left := by decide +kernel

private def box36653_11_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram302_run40 0 0 0 8 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram302_right : Option (Grid 11) := box36653_11_gram302_rightRows.map Grid.ofRows
private theorem box36653_11_gram302_right_eq : splitChild? row36653Orientation.signs box36653_11_gram302_run40 0 0 0 8 (87089276379343) true = box36653_11_gram302_right := by decide +kernel

private def box36653_11_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_left.bind (run row36653Orientation.signs 8 0x5041408640636453605265a8a64354804380))).map Grid.toRows)
private def box36653_11_gram303_run0 : Option (Grid 11) := box36653_11_gram303_run0Rows.map Grid.ofRows
private theorem box36653_11_gram303_run0_eq : (box36653_11_gram302_left.bind (run row36653Orientation.signs 8 0x5041408640636453605265a8a64354804380)) = box36653_11_gram303_run0 := by decide +kernel

private def box36653_11_gram303_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram303_run0.bind (run row36653Orientation.signs 1 0x5041))).map Grid.toRows)
private def box36653_11_gram303_run8 : Option (Grid 11) := box36653_11_gram303_run8Rows.map Grid.ofRows
private theorem box36653_11_gram303_run8_eq : (box36653_11_gram303_run0.bind (run row36653Orientation.signs 1 0x5041)) = box36653_11_gram303_run8 := by decide +kernel

private theorem box36653_11_gram303_run : box36653_11_gram302_left.bind (run row36653Orientation.signs 9 0x5041408640636453605265a8a64354804380) = box36653_11_gram303_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x5041408640636453605265a8a64354804380 box36653_11_gram303_run0_eq (box36653_11_gram303_run8_eq)

def box36653_11_gram303 : Tree 11 := .close 9 0x5041408640636453605265a8a64354804380
private theorem box36653_11_gram303_checked : box36653_11_gram303.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram302_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram303_run (by decide +kernel)

private def box36653_11_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram302_right.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a64360524051543165804380318081506520))).map Grid.toRows)
private def box36653_11_gram304_run0 : Option (Grid 11) := box36653_11_gram304_run0Rows.map Grid.ofRows
private theorem box36653_11_gram304_run0_eq : (box36653_11_gram302_right.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a64360524051543165804380318081506520)) = box36653_11_gram304_run0 := by decide +kernel

private def box36653_11_gram304_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram304_run0.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a643))).map Grid.toRows)
private def box36653_11_gram304_run8 : Option (Grid 11) := box36653_11_gram304_run8Rows.map Grid.ofRows
private theorem box36653_11_gram304_run8_eq : (box36653_11_gram304_run0.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a643)) = box36653_11_gram304_run8 := by decide +kernel

private def box36653_11_gram304_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram304_run8.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410))).map Grid.toRows)
private def box36653_11_gram304_run16 : Option (Grid 11) := box36653_11_gram304_run16Rows.map Grid.ofRows
private theorem box36653_11_gram304_run16_eq : (box36653_11_gram304_run8.bind (run row36653Orientation.signs 8 0x64314380618031806150654081406430652061205410)) = box36653_11_gram304_run16 := by decide +kernel

private def box36653_11_gram304_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram304_run16.bind (run row36653Orientation.signs 3 0x643143806180))).map Grid.toRows)
private def box36653_11_gram304_run24 : Option (Grid 11) := box36653_11_gram304_run24Rows.map Grid.ofRows
private theorem box36653_11_gram304_run24_eq : (box36653_11_gram304_run16.bind (run row36653Orientation.signs 3 0x643143806180)) = box36653_11_gram304_run24 := by decide +kernel

private theorem box36653_11_gram304_run : box36653_11_gram302_right.bind (run row36653Orientation.signs 27 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a64360524051543165804380318081506520) = box36653_11_gram304_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a64360524051543165804380318081506520 box36653_11_gram304_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a643 box36653_11_gram304_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x64314380618031806150654081406430652061205410 box36653_11_gram304_run16_eq (box36653_11_gram304_run24_eq)))

def box36653_11_gram304 : Tree 11 := .close 27 0x64314380618031806150654081406430652061205410431065a8408660a4a054a0836453a64360524051543165804380318081506520
private theorem box36653_11_gram304_checked : box36653_11_gram304.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram302_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram304_run (by decide +kernel)

def box36653_11_gram302 : Tree 11 := .split 41 0x53a8a685a354605240515480438065205320312053a8a35460524051548043803260652053a8a35460524051548043806520a384605240515480438065205320321040856052405165805480318081502150 0 8 (87089276379343) box36653_11_gram303 box36653_11_gram304
private theorem box36653_11_gram302_checked : box36653_11_gram302.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram298_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram302_run box36653_11_gram302_left_eq box36653_11_gram302_right_eq box36653_11_gram303_checked box36653_11_gram304_checked

def box36653_11_gram298 : Tree 11 := .split 0 0x0 0 5 (186899799350856) box36653_11_gram299 box36653_11_gram302
private theorem box36653_11_gram298_checked : box36653_11_gram298.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram296_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram298_run box36653_11_gram298_left_eq box36653_11_gram298_right_eq box36653_11_gram299_checked box36653_11_gram302_checked

def box36653_11_gram296 : Tree 11 := .split 1 0x4380 5 8 (-124518222493662) box36653_11_gram297 box36653_11_gram298
private theorem box36653_11_gram296_checked : box36653_11_gram296.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram278_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram296_run box36653_11_gram296_left_eq box36653_11_gram296_right_eq box36653_11_gram297_checked box36653_11_gram298_checked

def box36653_11_gram278 : Tree 11 := .split 1 0x2150 0 8 (74612961007904) box36653_11_gram279 box36653_11_gram296
theorem box36653_11_gram278_checked : box36653_11_gram278.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram252_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram278_run box36653_11_gram278_left_eq box36653_11_gram278_right_eq box36653_11_gram279_checked box36653_11_gram296_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
