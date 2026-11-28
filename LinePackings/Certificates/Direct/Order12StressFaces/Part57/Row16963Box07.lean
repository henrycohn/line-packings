module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part57.Row16963Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 16963 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box16963_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row16963Pattern row16963Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box16963_7_start : Option (Grid 12) := box16963_7_startRows.map Grid.ofRows
private theorem box16963_7_start_eq : (some (angleStart row16963Pattern row16963Cuts (208959985835573, 209329421742506))) = box16963_7_start := by decide +kernel

private def box16963_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_start.bind (run row16963Orientation.signs 8 0xa74240212140a2b5b2a56542a0414021))).map Grid.toRows)
private def box16963_7_gram0_run0 : Option (Grid 12) := box16963_7_gram0_run0Rows.map Grid.ofRows
private theorem box16963_7_gram0_run0_eq : (box16963_7_start.bind (run row16963Orientation.signs 8 0xa74240212140a2b5b2a56542a0414021)) = box16963_7_gram0_run0 := by decide +kernel

private theorem box16963_7_gram0_run : box16963_7_start.bind (run row16963Orientation.signs 8 0xa74240212140a2b5b2a56542a0414021) = box16963_7_gram0_run0 :=
  box16963_7_gram0_run0_eq

private def box16963_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram0_run0 0 0 0 4 (70628218400458) false).map Grid.toRows)
private def box16963_7_gram0_left : Option (Grid 12) := box16963_7_gram0_leftRows.map Grid.ofRows
private theorem box16963_7_gram0_left_eq : splitChild? row16963Orientation.signs box16963_7_gram0_run0 0 0 0 4 (70628218400458) false = box16963_7_gram0_left := by decide +kernel

private def box16963_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram0_run0 0 0 0 4 (70628218400458) true).map Grid.toRows)
private def box16963_7_gram0_right : Option (Grid 12) := box16963_7_gram0_rightRows.map Grid.ofRows
private theorem box16963_7_gram0_right_eq : splitChild? row16963Orientation.signs box16963_7_gram0_run0 0 0 0 4 (70628218400458) true = box16963_7_gram0_right := by decide +kernel

private def box16963_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064))).map Grid.toRows)
private def box16963_7_gram1_run0 : Option (Grid 12) := box16963_7_gram1_run0Rows.map Grid.ofRows
private theorem box16963_7_gram1_run0_eq : (box16963_7_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064)) = box16963_7_gram1_run0 := by decide +kernel

private theorem box16963_7_gram1_run : box16963_7_gram0_left.bind (run row16963Orientation.signs 4 0xa096607270427064) = box16963_7_gram1_run0 :=
  box16963_7_gram1_run0_eq

private def box16963_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram1_run0 0 0 0 4 (49703290329584) false).map Grid.toRows)
private def box16963_7_gram1_left : Option (Grid 12) := box16963_7_gram1_leftRows.map Grid.ofRows
private theorem box16963_7_gram1_left_eq : splitChild? row16963Orientation.signs box16963_7_gram1_run0 0 0 0 4 (49703290329584) false = box16963_7_gram1_left := by decide +kernel

private def box16963_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram1_run0 0 0 0 4 (49703290329584) true).map Grid.toRows)
private def box16963_7_gram1_right : Option (Grid 12) := box16963_7_gram1_rightRows.map Grid.ofRows
private theorem box16963_7_gram1_right_eq : splitChild? row16963Orientation.signs box16963_7_gram1_run0 0 0 0 4 (49703290329584) true = box16963_7_gram1_right := by decide +kernel

private def box16963_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram1_left.bind (run row16963Orientation.signs 13 0xa2b5b2a5a2b5b2a5a2b5b2a561a7b097a276a794946060727042))).map Grid.toRows)
private def box16963_7_gram2_run0 : Option (Grid 12) := box16963_7_gram2_run0Rows.map Grid.ofRows
private theorem box16963_7_gram2_run0_eq : (box16963_7_gram1_left.bind (run row16963Orientation.signs 13 0xa2b5b2a5a2b5b2a5a2b5b2a561a7b097a276a794946060727042)) = box16963_7_gram2_run0 := by decide +kernel

private theorem box16963_7_gram2_run : box16963_7_gram1_left.bind (run row16963Orientation.signs 13 0xa2b5b2a5a2b5b2a5a2b5b2a561a7b097a276a794946060727042) = box16963_7_gram2_run0 :=
  box16963_7_gram2_run0_eq

private def box16963_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram2_run0 0 0 0 4 (39240826294147) false).map Grid.toRows)
private def box16963_7_gram2_left : Option (Grid 12) := box16963_7_gram2_leftRows.map Grid.ofRows
private theorem box16963_7_gram2_left_eq : splitChild? row16963Orientation.signs box16963_7_gram2_run0 0 0 0 4 (39240826294147) false = box16963_7_gram2_left := by decide +kernel

private def box16963_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram2_run0 0 0 0 4 (39240826294147) true).map Grid.toRows)
private def box16963_7_gram2_right : Option (Grid 12) := box16963_7_gram2_rightRows.map Grid.ofRows
private theorem box16963_7_gram2_right_eq : splitChild? row16963Orientation.signs box16963_7_gram2_run0 0 0 0 4 (39240826294147) true = box16963_7_gram2_right := by decide +kernel

private def box16963_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram2_left.bind (run row16963Orientation.signs 32 0x92a4a2549254954254bab4a554a2b490b0a6a276a2b5b2a5a794b042b49094609260a640a2409240b2a5a0949043b042b4909460a240a094904360727042a04194604310))).map Grid.toRows)
private def box16963_7_gram3_run0 : Option (Grid 12) := box16963_7_gram3_run0Rows.map Grid.ofRows
private theorem box16963_7_gram3_run0_eq : (box16963_7_gram2_left.bind (run row16963Orientation.signs 32 0x92a4a2549254954254bab4a554a2b490b0a6a276a2b5b2a5a794b042b49094609260a640a2409240b2a5a0949043b042b4909460a240a094904360727042a04194604310)) = box16963_7_gram3_run0 := by decide +kernel

private def box16963_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram3_run0.bind (run row16963Orientation.signs 2 0x92a4a254))).map Grid.toRows)
private def box16963_7_gram3_run32 : Option (Grid 12) := box16963_7_gram3_run32Rows.map Grid.ofRows
private theorem box16963_7_gram3_run32_eq : (box16963_7_gram3_run0.bind (run row16963Orientation.signs 2 0x92a4a254)) = box16963_7_gram3_run32 := by decide +kernel

private theorem box16963_7_gram3_run : box16963_7_gram2_left.bind (run row16963Orientation.signs 34 0x92a4a2549254954254bab4a554a2b490b0a6a276a2b5b2a5a794b042b49094609260a640a2409240b2a5a0949043b042b4909460a240a094904360727042a04194604310) = box16963_7_gram3_run32 :=
  run_from_eq row16963Orientation.signs 32 2 0x92a4a2549254954254bab4a554a2b490b0a6a276a2b5b2a5a794b042b49094609260a640a2409240b2a5a0949043b042b4909460a240a094904360727042a04194604310 box16963_7_gram3_run0_eq (box16963_7_gram3_run32_eq)

def box16963_7_gram3 : Tree 12 := .close 34 0x92a4a2549254954254bab4a554a2b490b0a6a276a2b5b2a5a794b042b49094609260a640a2409240b2a5a0949043b042b4909460a240a094904360727042a04194604310
private theorem box16963_7_gram3_checked : box16963_7_gram3.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box16963_7_gram3_run (by decide +kernel)

private def box16963_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram2_right.bind (run row16963Orientation.signs 32 0xa9429432924092ba32b8a2b5b2a5a2439043b3428271a321b4909460b0a6a2b5b2a5a394a294a09471649043b042b49094609260a3409240a1406140a094904360726142b0427042324021404310))).map Grid.toRows)
private def box16963_7_gram4_run0 : Option (Grid 12) := box16963_7_gram4_run0Rows.map Grid.ofRows
private theorem box16963_7_gram4_run0_eq : (box16963_7_gram2_right.bind (run row16963Orientation.signs 32 0xa9429432924092ba32b8a2b5b2a5a2439043b3428271a321b4909460b0a6a2b5b2a5a394a294a09471649043b042b49094609260a3409240a1406140a094904360726142b0427042324021404310)) = box16963_7_gram4_run0 := by decide +kernel

private def box16963_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram4_run0.bind (run row16963Orientation.signs 7 0xa9429432924092ba32b8a2b5b2a5))).map Grid.toRows)
private def box16963_7_gram4_run32 : Option (Grid 12) := box16963_7_gram4_run32Rows.map Grid.ofRows
private theorem box16963_7_gram4_run32_eq : (box16963_7_gram4_run0.bind (run row16963Orientation.signs 7 0xa9429432924092ba32b8a2b5b2a5)) = box16963_7_gram4_run32 := by decide +kernel

private theorem box16963_7_gram4_run : box16963_7_gram2_right.bind (run row16963Orientation.signs 39 0xa9429432924092ba32b8a2b5b2a5a2439043b3428271a321b4909460b0a6a2b5b2a5a394a294a09471649043b042b49094609260a3409240a1406140a094904360726142b0427042324021404310) = box16963_7_gram4_run32 :=
  run_from_eq row16963Orientation.signs 32 7 0xa9429432924092ba32b8a2b5b2a5a2439043b3428271a321b4909460b0a6a2b5b2a5a394a294a09471649043b042b49094609260a3409240a1406140a094904360726142b0427042324021404310 box16963_7_gram4_run0_eq (box16963_7_gram4_run32_eq)

def box16963_7_gram4 : Tree 12 := .close 39 0xa9429432924092ba32b8a2b5b2a5a2439043b3428271a321b4909460b0a6a2b5b2a5a394a294a09471649043b042b49094609260a3409240a1406140a094904360726142b0427042324021404310
private theorem box16963_7_gram4_checked : box16963_7_gram4.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box16963_7_gram4_run (by decide +kernel)

def box16963_7_gram2 : Tree 12 := .split 13 0xa2b5b2a5a2b5b2a5a2b5b2a561a7b097a276a794946060727042 0 4 (39240826294147) box16963_7_gram3 box16963_7_gram4
private theorem box16963_7_gram2_checked : box16963_7_gram2.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box16963_7_gram2_run box16963_7_gram2_left_eq box16963_7_gram2_right_eq box16963_7_gram3_checked box16963_7_gram4_checked

private def box16963_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram1_right.bind (run row16963Orientation.signs 16 0x9043946090439460518771649043614294605120617260727042a34121404310))).map Grid.toRows)
private def box16963_7_gram5_run0 : Option (Grid 12) := box16963_7_gram5_run0Rows.map Grid.ofRows
private theorem box16963_7_gram5_run0_eq : (box16963_7_gram1_right.bind (run row16963Orientation.signs 16 0x9043946090439460518771649043614294605120617260727042a34121404310)) = box16963_7_gram5_run0 := by decide +kernel

private theorem box16963_7_gram5_run : box16963_7_gram1_right.bind (run row16963Orientation.signs 16 0x9043946090439460518771649043614294605120617260727042a34121404310) = box16963_7_gram5_run0 :=
  box16963_7_gram5_run0_eq

private def box16963_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram5_run0 0 0 0 4 (60165754365021) false).map Grid.toRows)
private def box16963_7_gram5_left : Option (Grid 12) := box16963_7_gram5_leftRows.map Grid.ofRows
private theorem box16963_7_gram5_left_eq : splitChild? row16963Orientation.signs box16963_7_gram5_run0 0 0 0 4 (60165754365021) false = box16963_7_gram5_left := by decide +kernel

private def box16963_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram5_run0 0 0 0 4 (60165754365021) true).map Grid.toRows)
private def box16963_7_gram5_right : Option (Grid 12) := box16963_7_gram5_rightRows.map Grid.ofRows
private theorem box16963_7_gram5_right_eq : splitChild? row16963Orientation.signs box16963_7_gram5_run0 0 0 0 4 (60165754365021) true = box16963_7_gram5_right := by decide +kernel

private def box16963_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram5_left.bind (run row16963Orientation.signs 32 0xa25454a3a243538254328271a321a140532053875076a2b5b2a5a394a2438132827153219460a340a094716490436582518273426142813282719460324021404310))).map Grid.toRows)
private def box16963_7_gram6_run0 : Option (Grid 12) := box16963_7_gram6_run0Rows.map Grid.ofRows
private theorem box16963_7_gram6_run0_eq : (box16963_7_gram5_left.bind (run row16963Orientation.signs 32 0xa25454a3a243538254328271a321a140532053875076a2b5b2a5a394a2438132827153219460a340a094716490436582518273426142813282719460324021404310)) = box16963_7_gram6_run0 := by decide +kernel

private def box16963_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram6_run0.bind (run row16963Orientation.signs 1 0xa254))).map Grid.toRows)
private def box16963_7_gram6_run32 : Option (Grid 12) := box16963_7_gram6_run32Rows.map Grid.ofRows
private theorem box16963_7_gram6_run32_eq : (box16963_7_gram6_run0.bind (run row16963Orientation.signs 1 0xa254)) = box16963_7_gram6_run32 := by decide +kernel

private theorem box16963_7_gram6_run : box16963_7_gram5_left.bind (run row16963Orientation.signs 33 0xa25454a3a243538254328271a321a140532053875076a2b5b2a5a394a2438132827153219460a340a094716490436582518273426142813282719460324021404310) = box16963_7_gram6_run32 :=
  run_from_eq row16963Orientation.signs 32 1 0xa25454a3a243538254328271a321a140532053875076a2b5b2a5a394a2438132827153219460a340a094716490436582518273426142813282719460324021404310 box16963_7_gram6_run0_eq (box16963_7_gram6_run32_eq)

def box16963_7_gram6 : Tree 12 := .close 33 0xa25454a3a243538254328271a321a140532053875076a2b5b2a5a394a2438132827153219460a340a094716490436582518273426142813282719460324021404310
private theorem box16963_7_gram6_checked : box16963_7_gram6.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box16963_7_gram6_run (by decide +kernel)

private def box16963_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram5_right.bind (run row16963Orientation.signs 14 0x42a5a2435432a34053205387a0949043734253219460324021404310))).map Grid.toRows)
private def box16963_7_gram7_run0 : Option (Grid 12) := box16963_7_gram7_run0Rows.map Grid.ofRows
private theorem box16963_7_gram7_run0_eq : (box16963_7_gram5_right.bind (run row16963Orientation.signs 14 0x42a5a2435432a34053205387a0949043734253219460324021404310)) = box16963_7_gram7_run0 := by decide +kernel

private theorem box16963_7_gram7_run : box16963_7_gram5_right.bind (run row16963Orientation.signs 14 0x42a5a2435432a34053205387a0949043734253219460324021404310) = box16963_7_gram7_run0 :=
  box16963_7_gram7_run0_eq

def box16963_7_gram7 : Tree 12 := .close 14 0x42a5a2435432a34053205387a0949043734253219460324021404310
private theorem box16963_7_gram7_checked : box16963_7_gram7.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box16963_7_gram7_run (by decide +kernel)

def box16963_7_gram5 : Tree 12 := .split 16 0x9043946090439460518771649043614294605120617260727042a34121404310 0 4 (60165754365021) box16963_7_gram6 box16963_7_gram7
private theorem box16963_7_gram5_checked : box16963_7_gram5.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box16963_7_gram5_run box16963_7_gram5_left_eq box16963_7_gram5_right_eq box16963_7_gram6_checked box16963_7_gram7_checked

def box16963_7_gram1 : Tree 12 := .split 4 0xa096607270427064 0 4 (49703290329584) box16963_7_gram2 box16963_7_gram5
private theorem box16963_7_gram1_checked : box16963_7_gram1.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box16963_7_gram1_run box16963_7_gram1_left_eq box16963_7_gram1_right_eq box16963_7_gram2_checked box16963_7_gram5_checked

private def box16963_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram0_right.bind (run row16963Orientation.signs 12 0x716461424021214040212140706461726042504240212140))).map Grid.toRows)
private def box16963_7_gram8_run0 : Option (Grid 12) := box16963_7_gram8_run0Rows.map Grid.ofRows
private theorem box16963_7_gram8_run0_eq : (box16963_7_gram0_right.bind (run row16963Orientation.signs 12 0x716461424021214040212140706461726042504240212140)) = box16963_7_gram8_run0 := by decide +kernel

private theorem box16963_7_gram8_run : box16963_7_gram0_right.bind (run row16963Orientation.signs 12 0x716461424021214040212140706461726042504240212140) = box16963_7_gram8_run0 :=
  box16963_7_gram8_run0_eq

private def box16963_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram8_run0 0 0 0 4 (85195556557629) false).map Grid.toRows)
private def box16963_7_gram8_left : Option (Grid 12) := box16963_7_gram8_leftRows.map Grid.ofRows
private theorem box16963_7_gram8_left_eq : splitChild? row16963Orientation.signs box16963_7_gram8_run0 0 0 0 4 (85195556557629) false = box16963_7_gram8_left := by decide +kernel

private def box16963_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row16963Orientation.signs box16963_7_gram8_run0 0 0 0 4 (85195556557629) true).map Grid.toRows)
private def box16963_7_gram8_right : Option (Grid 12) := box16963_7_gram8_rightRows.map Grid.ofRows
private theorem box16963_7_gram8_right_eq : splitChild? row16963Orientation.signs box16963_7_gram8_run0 0 0 0 4 (85195556557629) true = box16963_7_gram8_right := by decide +kernel

private def box16963_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram8_left.bind (run row16963Orientation.signs 32 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182b1427532543254bab4a5b2a5a2545382543281328271538281328271946053205120b0975387b186716460727342614270428132827153403240214054204310))).map Grid.toRows)
private def box16963_7_gram9_run0 : Option (Grid 12) := box16963_7_gram9_run0Rows.map Grid.ofRows
private theorem box16963_7_gram9_run0_eq : (box16963_7_gram8_left.bind (run row16963Orientation.signs 32 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182b1427532543254bab4a5b2a5a2545382543281328271538281328271946053205120b0975387b186716460727342614270428132827153403240214054204310)) = box16963_7_gram9_run0 := by decide +kernel

private def box16963_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram9_run0.bind (run row16963Orientation.signs 29 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182))).map Grid.toRows)
private def box16963_7_gram9_run32 : Option (Grid 12) := box16963_7_gram9_run32Rows.map Grid.ofRows
private theorem box16963_7_gram9_run32_eq : (box16963_7_gram9_run0.bind (run row16963Orientation.signs 29 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182)) = box16963_7_gram9_run32 := by decide +kernel

private theorem box16963_7_gram9_run : box16963_7_gram8_left.bind (run row16963Orientation.signs 61 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182b1427532543254bab4a5b2a5a2545382543281328271538281328271946053205120b0975387b186716460727342614270428132827153403240214054204310) = box16963_7_gram9_run32 :=
  run_from_eq row16963Orientation.signs 32 29 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182b1427532543254bab4a5b2a5a2545382543281328271538281328271946053205120b0975387b186716460727342614270428132827153403240214054204310 box16963_7_gram9_run0_eq (box16963_7_gram9_run32_eq)

def box16963_7_gram9 : Tree 12 := .close 61 0xb5a6a674a742b690a7b5a2b5b2a5b065a794b674504365825382a742b781b2818271b690657097609460b640b4a5b175a254b054904350435182b1427532543254bab4a5b2a5a2545382543281328271538281328271946053205120b0975387b186716460727342614270428132827153403240214054204310
private theorem box16963_7_gram9_checked : box16963_7_gram9.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box16963_7_gram9_run (by decide +kernel)

private def box16963_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram8_right.bind (run row16963Orientation.signs 32 0x705275325032327170312130538773853285736475835382756273428271657063403240214053204310321053875076736471646582614270428132827140216340534032402140542043103210))).map Grid.toRows)
private def box16963_7_gram10_run0 : Option (Grid 12) := box16963_7_gram10_run0Rows.map Grid.ofRows
private theorem box16963_7_gram10_run0_eq : (box16963_7_gram8_right.bind (run row16963Orientation.signs 32 0x705275325032327170312130538773853285736475835382756273428271657063403240214053204310321053875076736471646582614270428132827140216340534032402140542043103210)) = box16963_7_gram10_run0 := by decide +kernel

private def box16963_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box16963_7_gram10_run0.bind (run row16963Orientation.signs 7 0x7052753250323271703121305387))).map Grid.toRows)
private def box16963_7_gram10_run32 : Option (Grid 12) := box16963_7_gram10_run32Rows.map Grid.ofRows
private theorem box16963_7_gram10_run32_eq : (box16963_7_gram10_run0.bind (run row16963Orientation.signs 7 0x7052753250323271703121305387)) = box16963_7_gram10_run32 := by decide +kernel

private theorem box16963_7_gram10_run : box16963_7_gram8_right.bind (run row16963Orientation.signs 39 0x705275325032327170312130538773853285736475835382756273428271657063403240214053204310321053875076736471646582614270428132827140216340534032402140542043103210) = box16963_7_gram10_run32 :=
  run_from_eq row16963Orientation.signs 32 7 0x705275325032327170312130538773853285736475835382756273428271657063403240214053204310321053875076736471646582614270428132827140216340534032402140542043103210 box16963_7_gram10_run0_eq (box16963_7_gram10_run32_eq)

def box16963_7_gram10 : Tree 12 := .close 39 0x705275325032327170312130538773853285736475835382756273428271657063403240214053204310321053875076736471646582614270428132827140216340534032402140542043103210
private theorem box16963_7_gram10_checked : box16963_7_gram10.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box16963_7_gram10_run (by decide +kernel)

def box16963_7_gram8 : Tree 12 := .split 12 0x716461424021214040212140706461726042504240212140 0 4 (85195556557629) box16963_7_gram9 box16963_7_gram10
private theorem box16963_7_gram8_checked : box16963_7_gram8.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box16963_7_gram8_run box16963_7_gram8_left_eq box16963_7_gram8_right_eq box16963_7_gram9_checked box16963_7_gram10_checked

def box16963_7_gram0 : Tree 12 := .split 8 0xa74240212140a2b5b2a56542a0414021 0 4 (70628218400458) box16963_7_gram1 box16963_7_gram8
private theorem box16963_7_gram0_checked : box16963_7_gram0.checkToFrom row16963Orientation.signs (fun _ => false) box16963_7_start = true :=
  Tree.checkToFrom_split_eq box16963_7_gram0_run box16963_7_gram0_left_eq box16963_7_gram0_right_eq box16963_7_gram1_checked box16963_7_gram8_checked

def box16963_7 : CoherenceTree 12 := .box box16963_7_gram0

theorem box16963_7_checked : box16963_7.withAngles row16963Pattern row16963Orientation.signs row16963Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row16963Pattern) (s := row16963Orientation.signs) (cuts := row16963Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box16963_7_gram0)
    box16963_7_start_eq box16963_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
