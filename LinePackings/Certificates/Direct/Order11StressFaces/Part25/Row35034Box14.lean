module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35034Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35034 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35034_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35034Pattern row35034Cuts (200235844854287, 200665709920282)))).map Grid.toRows)
private def box35034_14_start : Option (Grid 11) := box35034_14_startRows.map Grid.ofRows
private theorem box35034_14_start_eq : (some (angleStart row35034Pattern row35034Cuts (200235844854287, 200665709920282))) = box35034_14_start := by decide +kernel

private def box35034_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_start.bind (run row35034Orientation.signs 7 0x32102150a4815021a15243909140))).map Grid.toRows)
private def box35034_14_gram0_run0 : Option (Grid 11) := box35034_14_gram0_run0Rows.map Grid.ofRows
private theorem box35034_14_gram0_run0_eq : (box35034_14_start.bind (run row35034Orientation.signs 7 0x32102150a4815021a15243909140)) = box35034_14_gram0_run0 := by decide +kernel

private theorem box35034_14_gram0_run : box35034_14_start.bind (run row35034Orientation.signs 7 0x32102150a4815021a15243909140) = box35034_14_gram0_run0 :=
  box35034_14_gram0_run0_eq

private def box35034_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram0_run0 0 0 1 7 (-102039267064658) false).map Grid.toRows)
private def box35034_14_gram0_left : Option (Grid 11) := box35034_14_gram0_leftRows.map Grid.ofRows
private theorem box35034_14_gram0_left_eq : splitChild? row35034Orientation.signs box35034_14_gram0_run0 0 0 1 7 (-102039267064658) false = box35034_14_gram0_left := by decide +kernel

private def box35034_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram0_run0 0 0 1 7 (-102039267064658) true).map Grid.toRows)
private def box35034_14_gram0_right : Option (Grid 11) := box35034_14_gram0_rightRows.map Grid.ofRows
private theorem box35034_14_gram0_right_eq : splitChild? row35034Orientation.signs box35034_14_gram0_run0 0 0 1 7 (-102039267064658) true = box35034_14_gram0_right := by decide +kernel

private def box35034_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351))).map Grid.toRows)
private def box35034_14_gram1_run0 : Option (Grid 11) := box35034_14_gram1_run0Rows.map Grid.ofRows
private theorem box35034_14_gram1_run0_eq : (box35034_14_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351)) = box35034_14_gram1_run0 := by decide +kernel

private theorem box35034_14_gram1_run : box35034_14_gram0_left.bind (run row35034Orientation.signs 4 0x9174a78182717351) = box35034_14_gram1_run0 :=
  box35034_14_gram1_run0_eq

private def box35034_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram1_run0 0 0 3 7 (83299127996895) false).map Grid.toRows)
private def box35034_14_gram1_left : Option (Grid 11) := box35034_14_gram1_leftRows.map Grid.ofRows
private theorem box35034_14_gram1_left_eq : splitChild? row35034Orientation.signs box35034_14_gram1_run0 0 0 3 7 (83299127996895) false = box35034_14_gram1_left := by decide +kernel

private def box35034_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram1_run0 0 0 3 7 (83299127996895) true).map Grid.toRows)
private def box35034_14_gram1_right : Option (Grid 11) := box35034_14_gram1_rightRows.map Grid.ofRows
private theorem box35034_14_gram1_right_eq : splitChild? row35034Orientation.signs box35034_14_gram1_run0 0 0 3 7 (83299127996895) true = box35034_14_gram1_right := by decide +kernel

private theorem box35034_14_gram2_run : box35034_14_gram1_left.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram1_left :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram1_left

private def box35034_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram1_left 0 0 1 7 (-151352488492470) false).map Grid.toRows)
private def box35034_14_gram2_left : Option (Grid 11) := box35034_14_gram2_leftRows.map Grid.ofRows
private theorem box35034_14_gram2_left_eq : splitChild? row35034Orientation.signs box35034_14_gram1_left 0 0 1 7 (-151352488492470) false = box35034_14_gram2_left := by decide +kernel

private def box35034_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram1_left 0 0 1 7 (-151352488492470) true).map Grid.toRows)
private def box35034_14_gram2_right : Option (Grid 11) := box35034_14_gram2_rightRows.map Grid.ofRows
private theorem box35034_14_gram2_right_eq : splitChild? row35034Orientation.signs box35034_14_gram1_left 0 0 1 7 (-151352488492470) true = box35034_14_gram2_right := by decide +kernel

private def box35034_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram2_left.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a75197402130a175a7815471827132717041))).map Grid.toRows)
private def box35034_14_gram3_run0 : Option (Grid 11) := box35034_14_gram3_run0Rows.map Grid.ofRows
private theorem box35034_14_gram3_run0_eq : (box35034_14_gram2_left.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a75197402130a175a7815471827132717041)) = box35034_14_gram3_run0 := by decide +kernel

private def box35034_14_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run0.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a751))).map Grid.toRows)
private def box35034_14_gram3_run8 : Option (Grid 11) := box35034_14_gram3_run8Rows.map Grid.ofRows
private theorem box35034_14_gram3_run8_eq : (box35034_14_gram3_run0.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a751)) = box35034_14_gram3_run8 := by decide +kernel

private def box35034_14_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run8.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a7517321))).map Grid.toRows)
private def box35034_14_gram3_run16 : Option (Grid 11) := box35034_14_gram3_run16Rows.map Grid.ofRows
private theorem box35034_14_gram3_run16_eq : (box35034_14_gram3_run8.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a7517321)) = box35034_14_gram3_run16 := by decide +kernel

private def box35034_14_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run16.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273))).map Grid.toRows)
private def box35034_14_gram3_run24 : Option (Grid 11) := box35034_14_gram3_run24Rows.map Grid.ofRows
private theorem box35034_14_gram3_run24_eq : (box35034_14_gram3_run16.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273)) = box35034_14_gram3_run24 := by decide +kernel

private def box35034_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run24.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321))).map Grid.toRows)
private def box35034_14_gram3_run32 : Option (Grid 11) := box35034_14_gram3_run32Rows.map Grid.ofRows
private theorem box35034_14_gram3_run32_eq : (box35034_14_gram3_run24.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321)) = box35034_14_gram3_run32 := by decide +kernel

private def box35034_14_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run32.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296))).map Grid.toRows)
private def box35034_14_gram3_run40 : Option (Grid 11) := box35034_14_gram3_run40Rows.map Grid.ofRows
private theorem box35034_14_gram3_run40_eq : (box35034_14_gram3_run32.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296)) = box35034_14_gram3_run40 := by decide +kernel

private def box35034_14_gram3_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run40.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a1))).map Grid.toRows)
private def box35034_14_gram3_run48 : Option (Grid 11) := box35034_14_gram3_run48Rows.map Grid.ofRows
private theorem box35034_14_gram3_run48_eq : (box35034_14_gram3_run40.bind (run row35034Orientation.signs 8 0xa296a175917492a1a921a7219740a296a175925392a1)) = box35034_14_gram3_run48 := by decide +kernel

private def box35034_14_gram3_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_run48.bind (run row35034Orientation.signs 3 0xa296a1759174))).map Grid.toRows)
private def box35034_14_gram3_run56 : Option (Grid 11) := box35034_14_gram3_run56Rows.map Grid.ofRows
private theorem box35034_14_gram3_run56_eq : (box35034_14_gram3_run48.bind (run row35034Orientation.signs 3 0xa296a1759174)) = box35034_14_gram3_run56 := by decide +kernel

private theorem box35034_14_gram3_run : box35034_14_gram2_left.bind (run row35034Orientation.signs 59 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a75197402130a175a7815471827132717041) = box35034_14_gram3_run56 :=
  run_from_eq row35034Orientation.signs 8 51 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a75197402130a175a7815471827132717041 box35034_14_gram3_run0_eq (run_from_eq row35034Orientation.signs 8 43 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a751 box35034_14_gram3_run8_eq (run_from_eq row35034Orientation.signs 8 35 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a7517321 box35034_14_gram3_run16_eq (run_from_eq row35034Orientation.signs 8 27 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273 box35034_14_gram3_run24_eq (run_from_eq row35034Orientation.signs 8 19 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321 box35034_14_gram3_run32_eq (run_from_eq row35034Orientation.signs 8 11 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296 box35034_14_gram3_run40_eq (run_from_eq row35034Orientation.signs 8 3 0xa296a175917492a1a921a7219740a296a175925392a1 box35034_14_gram3_run48_eq (box35034_14_gram3_run56_eq)))))))

private def box35034_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram3_run56 0 0 3 7 (35845928779068) false).map Grid.toRows)
private def box35034_14_gram3_left : Option (Grid 11) := box35034_14_gram3_leftRows.map Grid.ofRows
private theorem box35034_14_gram3_left_eq : splitChild? row35034Orientation.signs box35034_14_gram3_run56 0 0 3 7 (35845928779068) false = box35034_14_gram3_left := by decide +kernel

private def box35034_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram3_run56 0 0 3 7 (35845928779068) true).map Grid.toRows)
private def box35034_14_gram3_right : Option (Grid 11) := box35034_14_gram3_rightRows.map Grid.ofRows
private theorem box35034_14_gram3_right_eq : splitChild? row35034Orientation.signs box35034_14_gram3_run56 0 0 3 7 (35845928779068) true = box35034_14_gram3_right := by decide +kernel

private def box35034_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_left.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540a296957352739073507392a17031a921))).map Grid.toRows)
private def box35034_14_gram4_run0 : Option (Grid 11) := box35034_14_gram4_run0Rows.map Grid.ofRows
private theorem box35034_14_gram4_run0_eq : (box35034_14_gram3_left.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540a296957352739073507392a17031a921)) = box35034_14_gram4_run0 := by decide +kernel

private def box35034_14_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram4_run0.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540))).map Grid.toRows)
private def box35034_14_gram4_run8 : Option (Grid 11) := box35034_14_gram4_run8Rows.map Grid.ofRows
private theorem box35034_14_gram4_run8_eq : (box35034_14_gram4_run0.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540)) = box35034_14_gram4_run8 := by decide +kernel

private def box35034_14_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram4_run8.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273))).map Grid.toRows)
private def box35034_14_gram4_run16 : Option (Grid 11) := box35034_14_gram4_run16Rows.map Grid.ofRows
private theorem box35034_14_gram4_run16_eq : (box35034_14_gram4_run8.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273)) = box35034_14_gram4_run16 := by decide +kernel

private def box35034_14_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram4_run16.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a9525321))).map Grid.toRows)
private def box35034_14_gram4_run24 : Option (Grid 11) := box35034_14_gram4_run24Rows.map Grid.ofRows
private theorem box35034_14_gram4_run24_eq : (box35034_14_gram4_run16.bind (run row35034Orientation.signs 8 0x7541549095a6719591759174719395736573975395a265a276929562a9525321)) = box35034_14_gram4_run24 := by decide +kernel

private def box35034_14_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram4_run24.bind (run row35034Orientation.signs 8 0x7541549095a671959175917471939573))).map Grid.toRows)
private def box35034_14_gram4_run32 : Option (Grid 11) := box35034_14_gram4_run32Rows.map Grid.ofRows
private theorem box35034_14_gram4_run32_eq : (box35034_14_gram4_run24.bind (run row35034Orientation.signs 8 0x7541549095a671959175917471939573)) = box35034_14_gram4_run32 := by decide +kernel

private theorem box35034_14_gram4_run : box35034_14_gram3_left.bind (run row35034Orientation.signs 40 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540a296957352739073507392a17031a921) = box35034_14_gram4_run32 :=
  run_from_eq row35034Orientation.signs 8 32 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540a296957352739073507392a17031a921 box35034_14_gram4_run0_eq (run_from_eq row35034Orientation.signs 8 24 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540 box35034_14_gram4_run8_eq (run_from_eq row35034Orientation.signs 8 16 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273 box35034_14_gram4_run16_eq (run_from_eq row35034Orientation.signs 8 8 0x7541549095a6719591759174719395736573975395a265a276929562a9525321 box35034_14_gram4_run24_eq (box35034_14_gram4_run32_eq))))

def box35034_14_gram4 : Tree 11 := .close 40 0x7541549095a6719591759174719395736573975395a265a276929562a952532197406397a29692a59174957392735273907365a27692a9526352532197409540a296957352739073507392a17031a921
private theorem box35034_14_gram4_checked : box35034_14_gram4.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram4_run (by decide +kernel)

private def box35034_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box35034_14_gram5_run0 : Option (Grid 11) := box35034_14_gram5_run0Rows.map Grid.ofRows
private theorem box35034_14_gram5_run0_eq : (box35034_14_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271)) = box35034_14_gram5_run0 := by decide +kernel

private theorem box35034_14_gram5_run : box35034_14_gram3_right.bind (run row35034Orientation.signs 3 0x321021733271) = box35034_14_gram5_run0 :=
  box35034_14_gram5_run0_eq

def box35034_14_gram5 : Tree 11 := .close 3 0x321021733271
private theorem box35034_14_gram5_checked : box35034_14_gram5.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram3_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram5_run (by decide +kernel)

def box35034_14_gram3 : Tree 11 := .split 59 0xa296a175917492a1a921a7219740a296a175925392a17041a921a7215321954021303210a296a175925392a140515041a921a7215321954021303210a17592535471a7219273954021303210a1757193a281a75173215321502121303210a17595749174a75197402130a175a7815471827132717041 3 7 (35845928779068) box35034_14_gram4 box35034_14_gram5
private theorem box35034_14_gram3_checked : box35034_14_gram3.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram3_run box35034_14_gram3_left_eq box35034_14_gram3_right_eq box35034_14_gram4_checked box35034_14_gram5_checked

private def box35034_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741))).map Grid.toRows)
private def box35034_14_gram6_run0 : Option (Grid 11) := box35034_14_gram6_run0Rows.map Grid.ofRows
private theorem box35034_14_gram6_run0_eq : (box35034_14_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741)) = box35034_14_gram6_run0 := by decide +kernel

private theorem box35034_14_gram6_run : box35034_14_gram2_right.bind (run row35034Orientation.signs 3 0x957454719741) = box35034_14_gram6_run0 :=
  box35034_14_gram6_run0_eq

private def box35034_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram6_run0 0 0 3 7 (43355976102964) false).map Grid.toRows)
private def box35034_14_gram6_left : Option (Grid 11) := box35034_14_gram6_leftRows.map Grid.ofRows
private theorem box35034_14_gram6_left_eq : splitChild? row35034Orientation.signs box35034_14_gram6_run0 0 0 3 7 (43355976102964) false = box35034_14_gram6_left := by decide +kernel

private def box35034_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram6_run0 0 0 3 7 (43355976102964) true).map Grid.toRows)
private def box35034_14_gram6_right : Option (Grid 11) := box35034_14_gram6_rightRows.map Grid.ofRows
private theorem box35034_14_gram6_right_eq : splitChild? row35034Orientation.signs box35034_14_gram6_run0 0 0 3 7 (43355976102964) true = box35034_14_gram6_right := by decide +kernel

private theorem box35034_14_gram7_run : box35034_14_gram6_left.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram6_left :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram6_left

private def box35034_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram6_left 0 0 1 7 (-126695877778564) false).map Grid.toRows)
private def box35034_14_gram7_left : Option (Grid 11) := box35034_14_gram7_leftRows.map Grid.ofRows
private theorem box35034_14_gram7_left_eq : splitChild? row35034Orientation.signs box35034_14_gram6_left 0 0 1 7 (-126695877778564) false = box35034_14_gram7_left := by decide +kernel

private def box35034_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram6_left 0 0 1 7 (-126695877778564) true).map Grid.toRows)
private def box35034_14_gram7_right : Option (Grid 11) := box35034_14_gram7_rightRows.map Grid.ofRows
private theorem box35034_14_gram7_right_eq : splitChild? row35034Orientation.signs box35034_14_gram6_left 0 0 1 7 (-126695877778564) true = box35034_14_gram7_right := by decide +kernel

private def box35034_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram7_left.bind (run row35034Orientation.signs 6 0xa481a4515041a175a7815471))).map Grid.toRows)
private def box35034_14_gram8_run0 : Option (Grid 11) := box35034_14_gram8_run0Rows.map Grid.ofRows
private theorem box35034_14_gram8_run0_eq : (box35034_14_gram7_left.bind (run row35034Orientation.signs 6 0xa481a4515041a175a7815471)) = box35034_14_gram8_run0 := by decide +kernel

private theorem box35034_14_gram8_run : box35034_14_gram7_left.bind (run row35034Orientation.signs 6 0xa481a4515041a175a7815471) = box35034_14_gram8_run0 :=
  box35034_14_gram8_run0_eq

private def box35034_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram8_run0 0 0 3 7 (23384400155999) false).map Grid.toRows)
private def box35034_14_gram8_left : Option (Grid 11) := box35034_14_gram8_leftRows.map Grid.ofRows
private theorem box35034_14_gram8_left_eq : splitChild? row35034Orientation.signs box35034_14_gram8_run0 0 0 3 7 (23384400155999) false = box35034_14_gram8_left := by decide +kernel

private def box35034_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram8_run0 0 0 3 7 (23384400155999) true).map Grid.toRows)
private def box35034_14_gram8_right : Option (Grid 11) := box35034_14_gram8_rightRows.map Grid.ofRows
private theorem box35034_14_gram8_right_eq : splitChild? row35034Orientation.signs box35034_14_gram8_run0 0 0 3 7 (23384400155999) true = box35034_14_gram8_right := by decide +kernel

private def box35034_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram8_left.bind (run row35034Orientation.signs 8 0xa05297405273907340319740321021735371437170314350))).map Grid.toRows)
private def box35034_14_gram9_run0 : Option (Grid 11) := box35034_14_gram9_run0Rows.map Grid.ofRows
private theorem box35034_14_gram9_run0_eq : (box35034_14_gram8_left.bind (run row35034Orientation.signs 8 0xa05297405273907340319740321021735371437170314350)) = box35034_14_gram9_run0 := by decide +kernel

private def box35034_14_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram9_run0.bind (run row35034Orientation.signs 4 0xa052974052739073))).map Grid.toRows)
private def box35034_14_gram9_run8 : Option (Grid 11) := box35034_14_gram9_run8Rows.map Grid.ofRows
private theorem box35034_14_gram9_run8_eq : (box35034_14_gram9_run0.bind (run row35034Orientation.signs 4 0xa052974052739073)) = box35034_14_gram9_run8 := by decide +kernel

private theorem box35034_14_gram9_run : box35034_14_gram8_left.bind (run row35034Orientation.signs 12 0xa05297405273907340319740321021735371437170314350) = box35034_14_gram9_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0xa05297405273907340319740321021735371437170314350 box35034_14_gram9_run0_eq (box35034_14_gram9_run8_eq)

private def box35034_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram9_run8 0 0 1 7 (-139024183135517) false).map Grid.toRows)
private def box35034_14_gram9_left : Option (Grid 11) := box35034_14_gram9_leftRows.map Grid.ofRows
private theorem box35034_14_gram9_left_eq : splitChild? row35034Orientation.signs box35034_14_gram9_run8 0 0 1 7 (-139024183135517) false = box35034_14_gram9_left := by decide +kernel

private def box35034_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram9_run8 0 0 1 7 (-139024183135517) true).map Grid.toRows)
private def box35034_14_gram9_right : Option (Grid 11) := box35034_14_gram9_rightRows.map Grid.ofRows
private theorem box35034_14_gram9_right_eq : splitChild? row35034Orientation.signs box35034_14_gram9_run8 0 0 1 7 (-139024183135517) true = box35034_14_gram9_right := by decide +kernel

private def box35034_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram9_left.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a17580735073a7815471537143713271a7517031))).map Grid.toRows)
private def box35034_14_gram10_run0 : Option (Grid 11) := box35034_14_gram10_run0Rows.map Grid.ofRows
private theorem box35034_14_gram10_run0_eq : (box35034_14_gram9_left.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a17580735073a7815471537143713271a7517031)) = box35034_14_gram10_run0 := by decide +kernel

private def box35034_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram10_run0.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a1758073))).map Grid.toRows)
private def box35034_14_gram10_run8 : Option (Grid 11) := box35034_14_gram10_run8Rows.map Grid.ofRows
private theorem box35034_14_gram10_run8_eq : (box35034_14_gram10_run0.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a1758073)) = box35034_14_gram10_run8 := by decide +kernel

private def box35034_14_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram10_run8.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052))).map Grid.toRows)
private def box35034_14_gram10_run16 : Option (Grid 11) := box35034_14_gram10_run16Rows.map Grid.ofRows
private theorem box35034_14_gram10_run16_eq : (box35034_14_gram10_run8.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052)) = box35034_14_gram10_run16 := by decide +kernel

private def box35034_14_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram10_run16.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a940))).map Grid.toRows)
private def box35034_14_gram10_run24 : Option (Grid 11) := box35034_14_gram10_run24Rows.map Grid.ofRows
private theorem box35034_14_gram10_run24_eq : (box35034_14_gram10_run16.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a940)) = box35034_14_gram10_run24 := by decide +kernel

private def box35034_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram10_run24.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083))).map Grid.toRows)
private def box35034_14_gram10_run32 : Option (Grid 11) := box35034_14_gram10_run32Rows.map Grid.ofRows
private theorem box35034_14_gram10_run32_eq : (box35034_14_gram10_run24.bind (run row35034Orientation.signs 8 0xa741a72121a0a490a940a29692a5a175a054a083)) = box35034_14_gram10_run32 := by decide +kernel

private def box35034_14_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram10_run32.bind (run row35034Orientation.signs 2 0xa741a721))).map Grid.toRows)
private def box35034_14_gram10_run40 : Option (Grid 11) := box35034_14_gram10_run40Rows.map Grid.ofRows
private theorem box35034_14_gram10_run40_eq : (box35034_14_gram10_run32.bind (run row35034Orientation.signs 2 0xa741a721)) = box35034_14_gram10_run40 := by decide +kernel

private theorem box35034_14_gram10_run : box35034_14_gram9_left.bind (run row35034Orientation.signs 42 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a17580735073a7815471537143713271a7517031) = box35034_14_gram10_run40 :=
  run_from_eq row35034Orientation.signs 8 34 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a17580735073a7815471537143713271a7517031 box35034_14_gram10_run0_eq (run_from_eq row35034Orientation.signs 8 26 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a1758073 box35034_14_gram10_run8_eq (run_from_eq row35034Orientation.signs 8 18 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052 box35034_14_gram10_run16_eq (run_from_eq row35034Orientation.signs 8 10 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a940 box35034_14_gram10_run24_eq (run_from_eq row35034Orientation.signs 8 2 0xa741a72121a0a490a940a29692a5a175a054a083 box35034_14_gram10_run32_eq (box35034_14_gram10_run40_eq)))))

def box35034_14_gram10 : Tree 11 := .close 42 0xa741a72121a0a490a940a29692a5a175a054a083a35292a1a271a741a3415021a490a94095402197a0849273527391739073a052a48153414031502132709740a17580735073a7815471537143713271a7517031
private theorem box35034_14_gram10_checked : box35034_14_gram10.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram10_run (by decide +kernel)

private def box35034_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram9_right.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740a08490738073547153714371a7517031))).map Grid.toRows)
private def box35034_14_gram11_run0 : Option (Grid 11) := box35034_14_gram11_run0Rows.map Grid.ofRows
private theorem box35034_14_gram11_run0_eq : (box35034_14_gram9_right.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740a08490738073547153714371a7517031)) = box35034_14_gram11_run0 := by decide +kernel

private def box35034_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram11_run0.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740))).map Grid.toRows)
private def box35034_14_gram11_run8 : Option (Grid 11) := box35034_14_gram11_run8Rows.map Grid.ofRows
private theorem box35034_14_gram11_run8_eq : (box35034_14_gram11_run0.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740)) = box35034_14_gram11_run8 := by decide +kernel

private def box35034_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram11_run8.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a0849273))).map Grid.toRows)
private def box35034_14_gram11_run16 : Option (Grid 11) := box35034_14_gram11_run16Rows.map Grid.ofRows
private theorem box35034_14_gram11_run16_eq : (box35034_14_gram11_run8.bind (run row35034Orientation.signs 8 0xa781a741a490a175a054a052a741a490a296a175a0849273)) = box35034_14_gram11_run16 := by decide +kernel

private def box35034_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram11_run16.bind (run row35034Orientation.signs 4 0xa781a741a490a175))).map Grid.toRows)
private def box35034_14_gram11_run24 : Option (Grid 11) := box35034_14_gram11_run24Rows.map Grid.ofRows
private theorem box35034_14_gram11_run24_eq : (box35034_14_gram11_run16.bind (run row35034Orientation.signs 4 0xa781a741a490a175)) = box35034_14_gram11_run24 := by decide +kernel

private theorem box35034_14_gram11_run : box35034_14_gram9_right.bind (run row35034Orientation.signs 28 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740a08490738073547153714371a7517031) = box35034_14_gram11_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740a08490738073547153714371a7517031 box35034_14_gram11_run0_eq (run_from_eq row35034Orientation.signs 8 12 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740 box35034_14_gram11_run8_eq (run_from_eq row35034Orientation.signs 8 4 0xa781a741a490a175a054a052a741a490a296a175a0849273 box35034_14_gram11_run16_eq (box35034_14_gram11_run24_eq)))

def box35034_14_gram11 : Tree 11 := .close 28 0xa781a741a490a175a054a052a741a490a296a175a08492735273a74150414031a4903270a9409740a08490738073547153714371a7517031
private theorem box35034_14_gram11_checked : box35034_14_gram11.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram11_run (by decide +kernel)

def box35034_14_gram9 : Tree 11 := .split 12 0xa05297405273907340319740321021735371437170314350 1 7 (-139024183135517) box35034_14_gram10 box35034_14_gram11
private theorem box35034_14_gram9_checked : box35034_14_gram9.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram9_run box35034_14_gram9_left_eq box35034_14_gram9_right_eq box35034_14_gram10_checked box35034_14_gram11_checked

private def box35034_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram8_right.bind (run row35034Orientation.signs 8 0x984097409073403197408540957380734371327170314350))).map Grid.toRows)
private def box35034_14_gram12_run0 : Option (Grid 11) := box35034_14_gram12_run0Rows.map Grid.ofRows
private theorem box35034_14_gram12_run0_eq : (box35034_14_gram8_right.bind (run row35034Orientation.signs 8 0x984097409073403197408540957380734371327170314350)) = box35034_14_gram12_run0 := by decide +kernel

private def box35034_14_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram12_run0.bind (run row35034Orientation.signs 4 0x9840974090734031))).map Grid.toRows)
private def box35034_14_gram12_run8 : Option (Grid 11) := box35034_14_gram12_run8Rows.map Grid.ofRows
private theorem box35034_14_gram12_run8_eq : (box35034_14_gram12_run0.bind (run row35034Orientation.signs 4 0x9840974090734031)) = box35034_14_gram12_run8 := by decide +kernel

private theorem box35034_14_gram12_run : box35034_14_gram8_right.bind (run row35034Orientation.signs 12 0x984097409073403197408540957380734371327170314350) = box35034_14_gram12_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0x984097409073403197408540957380734371327170314350 box35034_14_gram12_run0_eq (box35034_14_gram12_run8_eq)

private def box35034_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram12_run8 0 0 1 7 (-139024183135517) false).map Grid.toRows)
private def box35034_14_gram12_left : Option (Grid 11) := box35034_14_gram12_leftRows.map Grid.ofRows
private theorem box35034_14_gram12_left_eq : splitChild? row35034Orientation.signs box35034_14_gram12_run8 0 0 1 7 (-139024183135517) false = box35034_14_gram12_left := by decide +kernel

private def box35034_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram12_run8 0 0 1 7 (-139024183135517) true).map Grid.toRows)
private def box35034_14_gram12_right : Option (Grid 11) := box35034_14_gram12_rightRows.map Grid.ofRows
private theorem box35034_14_gram12_right_eq : splitChild? row35034Orientation.signs box35034_14_gram12_run8 0 0 1 7 (-139024183135517) true = box35034_14_gram12_right := by decide +kernel

private def box35034_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram12_left.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540a1758073a781a97154714371a7517031))).map Grid.toRows)
private def box35034_14_gram13_run0 : Option (Grid 11) := box35034_14_gram13_run0Rows.map Grid.ofRows
private theorem box35034_14_gram13_run0_eq : (box35034_14_gram12_left.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540a1758073a781a97154714371a7517031)) = box35034_14_gram13_run0 := by decide +kernel

private def box35034_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram13_run0.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540))).map Grid.toRows)
private def box35034_14_gram13_run8 : Option (Grid 11) := box35034_14_gram13_run8Rows.map Grid.ofRows
private theorem box35034_14_gram13_run8_eq : (box35034_14_gram13_run0.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540)) = box35034_14_gram13_run8 := by decide +kernel

private def box35034_14_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram13_run8.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052))).map Grid.toRows)
private def box35034_14_gram13_run16 : Option (Grid 11) := box35034_14_gram13_run16Rows.map Grid.ofRows
private theorem box35034_14_gram13_run16_eq : (box35034_14_gram13_run8.bind (run row35034Orientation.signs 8 0xa793a983a783a341a490a9409740a398a097a785987385739073a052)) = box35034_14_gram13_run16 := by decide +kernel

private def box35034_14_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram13_run16.bind (run row35034Orientation.signs 6 0xa793a983a783a341a490a940))).map Grid.toRows)
private def box35034_14_gram13_run24 : Option (Grid 11) := box35034_14_gram13_run24Rows.map Grid.ofRows
private theorem box35034_14_gram13_run24_eq : (box35034_14_gram13_run16.bind (run row35034Orientation.signs 6 0xa793a983a783a341a490a940)) = box35034_14_gram13_run24 := by decide +kernel

private theorem box35034_14_gram13_run : box35034_14_gram12_left.bind (run row35034Orientation.signs 30 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540a1758073a781a97154714371a7517031) = box35034_14_gram13_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540a1758073a781a97154714371a7517031 box35034_14_gram13_run0_eq (run_from_eq row35034Orientation.signs 8 14 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540 box35034_14_gram13_run8_eq (run_from_eq row35034Orientation.signs 8 6 0xa793a983a783a341a490a9409740a398a097a785987385739073a052 box35034_14_gram13_run16_eq (box35034_14_gram13_run24_eq)))

def box35034_14_gram13 : Tree 11 := .close 30 0xa793a983a783a341a490a9409740a398a097a785987385739073a052a0517051854153415041403197408540a1758073a781a97154714371a7517031
private theorem box35034_14_gram13_checked : box35034_14_gram13.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram13_run (by decide +kernel)

private def box35034_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram12_right.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a78585739173907385715471537143717031))).map Grid.toRows)
private def box35034_14_gram14_run0 : Option (Grid 11) := box35034_14_gram14_run0Rows.map Grid.ofRows
private theorem box35034_14_gram14_run0_eq : (box35034_14_gram12_right.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a78585739173907385715471537143717031)) = box35034_14_gram14_run0 := by decide +kernel

private def box35034_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram14_run0.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a785))).map Grid.toRows)
private def box35034_14_gram14_run8 : Option (Grid 11) := box35034_14_gram14_run8Rows.map Grid.ofRows
private theorem box35034_14_gram14_run8_eq : (box35034_14_gram14_run0.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a785)) = box35034_14_gram14_run8 := by decide +kernel

private def box35034_14_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram14_run8.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253))).map Grid.toRows)
private def box35034_14_gram14_run16 : Option (Grid 11) := box35034_14_gram14_run16Rows.map Grid.ofRows
private theorem box35034_14_gram14_run16_eq : (box35034_14_gram14_run8.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253)) = box35034_14_gram14_run16 := by decide +kernel

private def box35034_14_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram14_run16.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296))).map Grid.toRows)
private def box35034_14_gram14_run24 : Option (Grid 11) := box35034_14_gram14_run24Rows.map Grid.ofRows
private theorem box35034_14_gram14_run24_eq : (box35034_14_gram14_run16.bind (run row35034Orientation.signs 8 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296)) = box35034_14_gram14_run24 := by decide +kernel

private def box35034_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram14_run24.bind (run row35034Orientation.signs 7 0x81a991a8a19798a5a175a793a983))).map Grid.toRows)
private def box35034_14_gram14_run32 : Option (Grid 11) := box35034_14_gram14_run32Rows.map Grid.ofRows
private theorem box35034_14_gram14_run32_eq : (box35034_14_gram14_run24.bind (run row35034Orientation.signs 7 0x81a991a8a19798a5a175a793a983)) = box35034_14_gram14_run32 := by decide +kernel

private theorem box35034_14_gram14_run : box35034_14_gram12_right.bind (run row35034Orientation.signs 39 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a78585739173907385715471537143717031) = box35034_14_gram14_run32 :=
  run_from_eq row35034Orientation.signs 8 31 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a78585739173907385715471537143717031 box35034_14_gram14_run0_eq (run_from_eq row35034Orientation.signs 8 23 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a785 box35034_14_gram14_run8_eq (run_from_eq row35034Orientation.signs 8 15 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253 box35034_14_gram14_run16_eq (run_from_eq row35034Orientation.signs 8 7 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296 box35034_14_gram14_run24_eq (box35034_14_gram14_run32_eq))))

def box35034_14_gram14 : Tree 11 := .close 39 0x81a991a8a19798a5a175a793a983987391738173a35297409540a398a296a7858175987385739273527390739253a971854153414031327097409540a78585739173907385715471537143717031
private theorem box35034_14_gram14_checked : box35034_14_gram14.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram14_run (by decide +kernel)

def box35034_14_gram12 : Tree 11 := .split 12 0x984097409073403197408540957380734371327170314350 1 7 (-139024183135517) box35034_14_gram13 box35034_14_gram14
private theorem box35034_14_gram12_checked : box35034_14_gram12.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram12_run box35034_14_gram12_left_eq box35034_14_gram12_right_eq box35034_14_gram13_checked box35034_14_gram14_checked

def box35034_14_gram8 : Tree 11 := .split 6 0xa481a4515041a175a7815471 3 7 (23384400155999) box35034_14_gram9 box35034_14_gram12
private theorem box35034_14_gram8_checked : box35034_14_gram8.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram8_run box35034_14_gram8_left_eq box35034_14_gram8_right_eq box35034_14_gram9_checked box35034_14_gram12_checked

private def box35034_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram7_right.bind (run row35034Orientation.signs 4 0x8541a47543755471))).map Grid.toRows)
private def box35034_14_gram15_run0 : Option (Grid 11) := box35034_14_gram15_run0Rows.map Grid.ofRows
private theorem box35034_14_gram15_run0_eq : (box35034_14_gram7_right.bind (run row35034Orientation.signs 4 0x8541a47543755471)) = box35034_14_gram15_run0 := by decide +kernel

private theorem box35034_14_gram15_run : box35034_14_gram7_right.bind (run row35034Orientation.signs 4 0x8541a47543755471) = box35034_14_gram15_run0 :=
  box35034_14_gram15_run0_eq

private def box35034_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram15_run0 0 0 3 7 (23384400155999) false).map Grid.toRows)
private def box35034_14_gram15_left : Option (Grid 11) := box35034_14_gram15_leftRows.map Grid.ofRows
private theorem box35034_14_gram15_left_eq : splitChild? row35034Orientation.signs box35034_14_gram15_run0 0 0 3 7 (23384400155999) false = box35034_14_gram15_left := by decide +kernel

private def box35034_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram15_run0 0 0 3 7 (23384400155999) true).map Grid.toRows)
private def box35034_14_gram15_right : Option (Grid 11) := box35034_14_gram15_rightRows.map Grid.ofRows
private theorem box35034_14_gram15_right_eq : splitChild? row35034Orientation.signs box35034_14_gram15_run0 0 0 3 7 (23384400155999) true = box35034_14_gram15_right := by decide +kernel

private def box35034_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram15_left.bind (run row35034Orientation.signs 8 0xa052857352735341504140313270987343717031))).map Grid.toRows)
private def box35034_14_gram16_run0 : Option (Grid 11) := box35034_14_gram16_run0Rows.map Grid.ofRows
private theorem box35034_14_gram16_run0_eq : (box35034_14_gram15_left.bind (run row35034Orientation.signs 8 0xa052857352735341504140313270987343717031)) = box35034_14_gram16_run0 := by decide +kernel

private def box35034_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram16_run0.bind (run row35034Orientation.signs 2 0xa0528573))).map Grid.toRows)
private def box35034_14_gram16_run8 : Option (Grid 11) := box35034_14_gram16_run8Rows.map Grid.ofRows
private theorem box35034_14_gram16_run8_eq : (box35034_14_gram16_run0.bind (run row35034Orientation.signs 2 0xa0528573)) = box35034_14_gram16_run8 := by decide +kernel

private theorem box35034_14_gram16_run : box35034_14_gram15_left.bind (run row35034Orientation.signs 10 0xa052857352735341504140313270987343717031) = box35034_14_gram16_run8 :=
  run_from_eq row35034Orientation.signs 8 2 0xa052857352735341504140313270987343717031 box35034_14_gram16_run0_eq (box35034_14_gram16_run8_eq)

private def box35034_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram16_run8 0 0 1 7 (-114367572421611) false).map Grid.toRows)
private def box35034_14_gram16_left : Option (Grid 11) := box35034_14_gram16_leftRows.map Grid.ofRows
private theorem box35034_14_gram16_left_eq : splitChild? row35034Orientation.signs box35034_14_gram16_run8 0 0 1 7 (-114367572421611) false = box35034_14_gram16_left := by decide +kernel

private def box35034_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram16_run8 0 0 1 7 (-114367572421611) true).map Grid.toRows)
private def box35034_14_gram16_right : Option (Grid 11) := box35034_14_gram16_rightRows.map Grid.ofRows
private theorem box35034_14_gram16_right_eq : splitChild? row35034Orientation.signs box35034_14_gram16_run8 0 0 1 7 (-114367572421611) true = box35034_14_gram16_right := by decide +kernel

private def box35034_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram16_left.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175a08480739143a7818571547143717031))).map Grid.toRows)
private def box35034_14_gram17_run0 : Option (Grid 11) := box35034_14_gram17_run0Rows.map Grid.ofRows
private theorem box35034_14_gram17_run0_eq : (box35034_14_gram16_left.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175a08480739143a7818571547143717031)) = box35034_14_gram17_run0 := by decide +kernel

private def box35034_14_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram17_run0.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175))).map Grid.toRows)
private def box35034_14_gram17_run8 : Option (Grid 11) := box35034_14_gram17_run8Rows.map Grid.ofRows
private theorem box35034_14_gram17_run8_eq : (box35034_14_gram17_run0.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175)) = box35034_14_gram17_run8 := by decide +kernel

private def box35034_14_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram17_run8.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a481534150414031))).map Grid.toRows)
private def box35034_14_gram17_run16 : Option (Grid 11) := box35034_14_gram17_run16Rows.map Grid.ofRows
private theorem box35034_14_gram17_run16_eq : (box35034_14_gram17_run8.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a481534150414031)) = box35034_14_gram17_run16 := by decide +kernel

private def box35034_14_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram17_run16.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a29692735273))).map Grid.toRows)
private def box35034_14_gram17_run24 : Option (Grid 11) := box35034_14_gram17_run24Rows.map Grid.ofRows
private theorem box35034_14_gram17_run24_eq : (box35034_14_gram17_run16.bind (run row35034Orientation.signs 8 0x905454939053956292a692a565a2a952a9409540a29692735273)) = box35034_14_gram17_run24 := by decide +kernel

private def box35034_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram17_run24.bind (run row35034Orientation.signs 5 0x905454939053956292a6))).map Grid.toRows)
private def box35034_14_gram17_run32 : Option (Grid 11) := box35034_14_gram17_run32Rows.map Grid.ofRows
private theorem box35034_14_gram17_run32_eq : (box35034_14_gram17_run24.bind (run row35034Orientation.signs 5 0x905454939053956292a6)) = box35034_14_gram17_run32 := by decide +kernel

private theorem box35034_14_gram17_run : box35034_14_gram16_left.bind (run row35034Orientation.signs 37 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175a08480739143a7818571547143717031) = box35034_14_gram17_run32 :=
  run_from_eq row35034Orientation.signs 8 29 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175a08480739143a7818571547143717031 box35034_14_gram17_run0_eq (run_from_eq row35034Orientation.signs 8 21 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175 box35034_14_gram17_run8_eq (run_from_eq row35034Orientation.signs 8 13 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a481534150414031 box35034_14_gram17_run16_eq (run_from_eq row35034Orientation.signs 8 5 0x905454939053956292a692a565a2a952a9409540a29692735273 box35034_14_gram17_run24_eq (box35034_14_gram17_run32_eq))))

def box35034_14_gram17 : Tree 11 := .close 37 0x905454939053956292a692a565a2a952a9409540a2969273527390739253a052a981a4815341504140313270a940984097409540a485a475a175a08480739143a7818571547143717031
private theorem box35034_14_gram17_checked : box35034_14_gram17.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram17_run (by decide +kernel)

private def box35034_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram16_right.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540a485a084807350738571547143717031))).map Grid.toRows)
private def box35034_14_gram18_run0 : Option (Grid 11) := box35034_14_gram18_run0Rows.map Grid.ofRows
private theorem box35034_14_gram18_run0_eq : (box35034_14_gram16_right.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540a485a084807350738571547143717031)) = box35034_14_gram18_run0 := by decide +kernel

private def box35034_14_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram18_run0.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540))).map Grid.toRows)
private def box35034_14_gram18_run8 : Option (Grid 11) := box35034_14_gram18_run8Rows.map Grid.ofRows
private theorem box35034_14_gram18_run8_eq : (box35034_14_gram18_run0.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540)) = box35034_14_gram18_run8 := by decide +kernel

private def box35034_14_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram18_run8.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084))).map Grid.toRows)
private def box35034_14_gram18_run16 : Option (Grid 11) := box35034_14_gram18_run16Rows.map Grid.ofRows
private theorem box35034_14_gram18_run16_eq : (box35034_14_gram18_run8.bind (run row35034Orientation.signs 8 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084)) = box35034_14_gram18_run16 := by decide +kernel

private def box35034_14_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram18_run16.bind (run row35034Orientation.signs 7 0x659365a2956263523250a29692a5))).map Grid.toRows)
private def box35034_14_gram18_run24 : Option (Grid 11) := box35034_14_gram18_run24Rows.map Grid.ofRows
private theorem box35034_14_gram18_run24_eq : (box35034_14_gram18_run16.bind (run row35034Orientation.signs 7 0x659365a2956263523250a29692a5)) = box35034_14_gram18_run24 := by decide +kernel

private theorem box35034_14_gram18_run : box35034_14_gram16_right.bind (run row35034Orientation.signs 31 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540a485a084807350738571547143717031) = box35034_14_gram18_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540a485a084807350738571547143717031 box35034_14_gram18_run0_eq (run_from_eq row35034Orientation.signs 8 15 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540 box35034_14_gram18_run8_eq (run_from_eq row35034Orientation.signs 8 7 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084 box35034_14_gram18_run16_eq (box35034_14_gram18_run24_eq)))

def box35034_14_gram18 : Tree 11 := .close 31 0x659365a2956263523250a29692a55273925365a23250a9409540a296a084527392535341504140313270a9409540a485a084807350738571547143717031
private theorem box35034_14_gram18_checked : box35034_14_gram18.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram18_run (by decide +kernel)

def box35034_14_gram16 : Tree 11 := .split 10 0xa052857352735341504140313270987343717031 1 7 (-114367572421611) box35034_14_gram17 box35034_14_gram18
private theorem box35034_14_gram16_checked : box35034_14_gram16.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram16_run box35034_14_gram16_left_eq box35034_14_gram16_right_eq box35034_14_gram17_checked box35034_14_gram18_checked

private def box35034_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram15_right.bind (run row35034Orientation.signs 8 0xa78585735273917353414031437553413270817343717031))).map Grid.toRows)
private def box35034_14_gram19_run0 : Option (Grid 11) := box35034_14_gram19_run0Rows.map Grid.ofRows
private theorem box35034_14_gram19_run0_eq : (box35034_14_gram15_right.bind (run row35034Orientation.signs 8 0xa78585735273917353414031437553413270817343717031)) = box35034_14_gram19_run0 := by decide +kernel

private def box35034_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram19_run0.bind (run row35034Orientation.signs 4 0xa785857352739173))).map Grid.toRows)
private def box35034_14_gram19_run8 : Option (Grid 11) := box35034_14_gram19_run8Rows.map Grid.ofRows
private theorem box35034_14_gram19_run8_eq : (box35034_14_gram19_run0.bind (run row35034Orientation.signs 4 0xa785857352739173)) = box35034_14_gram19_run8 := by decide +kernel

private theorem box35034_14_gram19_run : box35034_14_gram15_right.bind (run row35034Orientation.signs 12 0xa78585735273917353414031437553413270817343717031) = box35034_14_gram19_run8 :=
  run_from_eq row35034Orientation.signs 8 4 0xa78585735273917353414031437553413270817343717031 box35034_14_gram19_run0_eq (box35034_14_gram19_run8_eq)

private def box35034_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram19_run8 0 0 1 7 (-114367572421611) false).map Grid.toRows)
private def box35034_14_gram19_left : Option (Grid 11) := box35034_14_gram19_leftRows.map Grid.ofRows
private theorem box35034_14_gram19_left_eq : splitChild? row35034Orientation.signs box35034_14_gram19_run8 0 0 1 7 (-114367572421611) false = box35034_14_gram19_left := by decide +kernel

private def box35034_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram19_run8 0 0 1 7 (-114367572421611) true).map Grid.toRows)
private def box35034_14_gram19_right : Option (Grid 11) := box35034_14_gram19_rightRows.map Grid.ofRows
private theorem box35034_14_gram19_right_eq : splitChild? row35034Orientation.signs box35034_14_gram19_run8 0 0 1 7 (-114367572421611) true = box35034_14_gram19_right := by decide +kernel

private def box35034_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram19_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540a175817380739143a781547143717031))).map Grid.toRows)
private def box35034_14_gram20_run0 : Option (Grid 11) := box35034_14_gram20_run0Rows.map Grid.ofRows
private theorem box35034_14_gram20_run0_eq : (box35034_14_gram19_left.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540a175817380739143a781547143717031)) = box35034_14_gram20_run0 := by decide +kernel

private def box35034_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram20_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540))).map Grid.toRows)
private def box35034_14_gram20_run8 : Option (Grid 11) := box35034_14_gram20_run8Rows.map Grid.ofRows
private theorem box35034_14_gram20_run8_eq : (box35034_14_gram20_run0.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540)) = box35034_14_gram20_run8 := by decide +kernel

private def box35034_14_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram20_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a29692738273527321739073))).map Grid.toRows)
private def box35034_14_gram20_run16 : Option (Grid 11) := box35034_14_gram20_run16Rows.map Grid.ofRows
private theorem box35034_14_gram20_run16_eq : (box35034_14_gram20_run8.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840954092a6a29692738273527321739073)) = box35034_14_gram20_run16 := by decide +kernel

private def box35034_14_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram20_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840))).map Grid.toRows)
private def box35034_14_gram20_run24 : Option (Grid 11) := box35034_14_gram20_run24Rows.map Grid.ofRows
private theorem box35034_14_gram20_run24_eq : (box35034_14_gram20_run16.bind (run row35034Orientation.signs 8 0x92a6a29692a5a9835273a352a28153419840)) = box35034_14_gram20_run24 := by decide +kernel

private def box35034_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram20_run24.bind (run row35034Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box35034_14_gram20_run32 : Option (Grid 11) := box35034_14_gram20_run32Rows.map Grid.ofRows
private theorem box35034_14_gram20_run32_eq : (box35034_14_gram20_run24.bind (run row35034Orientation.signs 1 0x92a6)) = box35034_14_gram20_run32 := by decide +kernel

private theorem box35034_14_gram20_run : box35034_14_gram19_left.bind (run row35034Orientation.signs 33 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540a175817380739143a781547143717031) = box35034_14_gram20_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540a175817380739143a781547143717031 box35034_14_gram20_run0_eq (run_from_eq row35034Orientation.signs 8 17 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540 box35034_14_gram20_run8_eq (run_from_eq row35034Orientation.signs 8 9 0x92a6a29692a5a9835273a352a28153419840954092a6a29692738273527321739073 box35034_14_gram20_run16_eq (run_from_eq row35034Orientation.signs 8 1 0x92a6a29692a5a9835273a352a28153419840 box35034_14_gram20_run24_eq (box35034_14_gram20_run32_eq))))

def box35034_14_gram20 : Tree 11 := .close 33 0x92a6a29692a5a9835273a352a28153419840954092a6a296927382735273217390739253a971847150414031327097409540a175817380739143a781547143717031
private theorem box35034_14_gram20_checked : box35034_14_gram20.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram20_run (by decide +kernel)

private def box35034_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram19_right.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540a1758073507391438471547143717031))).map Grid.toRows)
private def box35034_14_gram21_run0 : Option (Grid 11) := box35034_14_gram21_run0Rows.map Grid.ofRows
private theorem box35034_14_gram21_run0_eq : (box35034_14_gram19_right.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540a1758073507391438471547143717031)) = box35034_14_gram21_run0 := by decide +kernel

private def box35034_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram21_run0.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540))).map Grid.toRows)
private def box35034_14_gram21_run8 : Option (Grid 11) := box35034_14_gram21_run8Rows.map Grid.ofRows
private theorem box35034_14_gram21_run8_eq : (box35034_14_gram21_run0.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540)) = box35034_14_gram21_run8 := by decide +kernel

private def box35034_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram21_run8.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a296437590835273))).map Grid.toRows)
private def box35034_14_gram21_run16 : Option (Grid 11) := box35034_14_gram21_run16Rows.map Grid.ofRows
private theorem box35034_14_gram21_run16_eq : (box35034_14_gram21_run8.bind (run row35034Orientation.signs 8 0xa397a387a793a983a783a35253419740a296437590835273)) = box35034_14_gram21_run16 := by decide +kernel

private def box35034_14_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram21_run16.bind (run row35034Orientation.signs 4 0xa397a387a793a983))).map Grid.toRows)
private def box35034_14_gram21_run24 : Option (Grid 11) := box35034_14_gram21_run24Rows.map Grid.ofRows
private theorem box35034_14_gram21_run24_eq : (box35034_14_gram21_run16.bind (run row35034Orientation.signs 4 0xa397a387a793a983)) = box35034_14_gram21_run24 := by decide +kernel

private theorem box35034_14_gram21_run : box35034_14_gram19_right.bind (run row35034Orientation.signs 28 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540a1758073507391438471547143717031) = box35034_14_gram21_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540a1758073507391438471547143717031 box35034_14_gram21_run0_eq (run_from_eq row35034Orientation.signs 8 12 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540 box35034_14_gram21_run8_eq (run_from_eq row35034Orientation.signs 8 4 0xa397a387a793a983a783a35253419740a296437590835273 box35034_14_gram21_run16_eq (box35034_14_gram21_run24_eq)))

def box35034_14_gram21 : Tree 11 := .close 28 0xa397a387a793a983a783a35253419740a2964375908352739253a971534140313270984097409540a1758073507391438471547143717031
private theorem box35034_14_gram21_checked : box35034_14_gram21.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram21_run (by decide +kernel)

def box35034_14_gram19 : Tree 11 := .split 12 0xa78585735273917353414031437553413270817343717031 1 7 (-114367572421611) box35034_14_gram20 box35034_14_gram21
private theorem box35034_14_gram19_checked : box35034_14_gram19.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram19_run box35034_14_gram19_left_eq box35034_14_gram19_right_eq box35034_14_gram20_checked box35034_14_gram21_checked

def box35034_14_gram15 : Tree 11 := .split 4 0x8541a47543755471 3 7 (23384400155999) box35034_14_gram16 box35034_14_gram19
private theorem box35034_14_gram15_checked : box35034_14_gram15.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram15_run box35034_14_gram15_left_eq box35034_14_gram15_right_eq box35034_14_gram16_checked box35034_14_gram19_checked

def box35034_14_gram7 : Tree 11 := .split 0 0x0 1 7 (-126695877778564) box35034_14_gram8 box35034_14_gram15
private theorem box35034_14_gram7_checked : box35034_14_gram7.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram7_run box35034_14_gram7_left_eq box35034_14_gram7_right_eq box35034_14_gram8_checked box35034_14_gram15_checked

private def box35034_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram6_right.bind (run row35034Orientation.signs 3 0x502195732173))).map Grid.toRows)
private def box35034_14_gram22_run0 : Option (Grid 11) := box35034_14_gram22_run0Rows.map Grid.ofRows
private theorem box35034_14_gram22_run0_eq : (box35034_14_gram6_right.bind (run row35034Orientation.signs 3 0x502195732173)) = box35034_14_gram22_run0 := by decide +kernel

private theorem box35034_14_gram22_run : box35034_14_gram6_right.bind (run row35034Orientation.signs 3 0x502195732173) = box35034_14_gram22_run0 :=
  box35034_14_gram22_run0_eq

private def box35034_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram22_run0 0 0 1 7 (-126695877778564) false).map Grid.toRows)
private def box35034_14_gram22_left : Option (Grid 11) := box35034_14_gram22_leftRows.map Grid.ofRows
private theorem box35034_14_gram22_left_eq : splitChild? row35034Orientation.signs box35034_14_gram22_run0 0 0 1 7 (-126695877778564) false = box35034_14_gram22_left := by decide +kernel

private def box35034_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram22_run0 0 0 1 7 (-126695877778564) true).map Grid.toRows)
private def box35034_14_gram22_right : Option (Grid 11) := box35034_14_gram22_rightRows.map Grid.ofRows
private theorem box35034_14_gram22_right_eq : splitChild? row35034Orientation.signs box35034_14_gram22_run0 0 0 1 7 (-126695877778564) true = box35034_14_gram22_right := by decide +kernel

private def box35034_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram22_left.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a17591749173217380735073a781547143718271327170313210))).map Grid.toRows)
private def box35034_14_gram23_run0 : Option (Grid 11) := box35034_14_gram23_run0Rows.map Grid.ofRows
private theorem box35034_14_gram23_run0_eq : (box35034_14_gram22_left.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a17591749173217380735073a781547143718271327170313210)) = box35034_14_gram23_run0 := by decide +kernel

private def box35034_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run0.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a1759174917321738073))).map Grid.toRows)
private def box35034_14_gram23_run8 : Option (Grid 11) := box35034_14_gram23_run8Rows.map Grid.ofRows
private theorem box35034_14_gram23_run8_eq : (box35034_14_gram23_run0.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a1759174917321738073)) = box35034_14_gram23_run8 := by decide +kernel

private def box35034_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run8.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540))).map Grid.toRows)
private def box35034_14_gram23_run16 : Option (Grid 11) := box35034_14_gram23_run16Rows.map Grid.ofRows
private theorem box35034_14_gram23_run16_eq : (box35034_14_gram23_run8.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540)) = box35034_14_gram23_run16 := by decide +kernel

private def box35034_14_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run16.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a2814251))).map Grid.toRows)
private def box35034_14_gram23_run24 : Option (Grid 11) := box35034_14_gram23_run24Rows.map Grid.ofRows
private theorem box35034_14_gram23_run24_eq : (box35034_14_gram23_run16.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a2814251)) = box35034_14_gram23_run24 := by decide +kernel

private def box35034_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run24.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130))).map Grid.toRows)
private def box35034_14_gram23_run32 : Option (Grid 11) := box35034_14_gram23_run32Rows.map Grid.ofRows
private theorem box35034_14_gram23_run32_eq : (box35034_14_gram23_run24.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130)) = box35034_14_gram23_run32 := by decide +kernel

private def box35034_14_gram23_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run32.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273))).map Grid.toRows)
private def box35034_14_gram23_run40 : Option (Grid 11) := box35034_14_gram23_run40Rows.map Grid.ofRows
private theorem box35034_14_gram23_run40_eq : (box35034_14_gram23_run32.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273)) = box35034_14_gram23_run40 := by decide +kernel

private def box35034_14_gram23_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run40.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a3215321502197402130))).map Grid.toRows)
private def box35034_14_gram23_run48 : Option (Grid 11) := box35034_14_gram23_run48Rows.map Grid.ofRows
private theorem box35034_14_gram23_run48_eq : (box35034_14_gram23_run40.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a3215321502197402130)) = box35034_14_gram23_run48 := by decide +kernel

private def box35034_14_gram23_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run48.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273))).map Grid.toRows)
private def box35034_14_gram23_run56 : Option (Grid 11) := box35034_14_gram23_run56Rows.map Grid.ofRows
private theorem box35034_14_gram23_run56_eq : (box35034_14_gram23_run48.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273)) = box35034_14_gram23_run56 := by decide +kernel

private def box35034_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run56.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a28153219540213032105287))).map Grid.toRows)
private def box35034_14_gram23_run64 : Option (Grid 11) := box35034_14_gram23_run64Rows.map Grid.ofRows
private theorem box35034_14_gram23_run64_eq : (box35034_14_gram23_run56.bind (run row35034Orientation.signs 8 0x5296925395a265a2a952a28153219540213032105287)) = box35034_14_gram23_run64 := by decide +kernel

private def box35034_14_gram23_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram23_run64.bind (run row35034Orientation.signs 3 0x5296925395a2))).map Grid.toRows)
private def box35034_14_gram23_run72 : Option (Grid 11) := box35034_14_gram23_run72Rows.map Grid.ofRows
private theorem box35034_14_gram23_run72_eq : (box35034_14_gram23_run64.bind (run row35034Orientation.signs 3 0x5296925395a2)) = box35034_14_gram23_run72 := by decide +kernel

private theorem box35034_14_gram23_run : box35034_14_gram22_left.bind (run row35034Orientation.signs 75 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a17591749173217380735073a781547143718271327170313210) = box35034_14_gram23_run72 :=
  run_from_eq row35034Orientation.signs 8 67 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a17591749173217380735073a781547143718271327170313210 box35034_14_gram23_run0_eq (run_from_eq row35034Orientation.signs 8 59 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a1759174917321738073 box35034_14_gram23_run8_eq (run_from_eq row35034Orientation.signs 8 51 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540 box35034_14_gram23_run16_eq (run_from_eq row35034Orientation.signs 8 43 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a2814251 box35034_14_gram23_run24_eq (run_from_eq row35034Orientation.signs 8 35 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130 box35034_14_gram23_run32_eq (run_from_eq row35034Orientation.signs 8 27 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273 box35034_14_gram23_run40_eq (run_from_eq row35034Orientation.signs 8 19 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a3215321502197402130 box35034_14_gram23_run48_eq (run_from_eq row35034Orientation.signs 8 11 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273 box35034_14_gram23_run56_eq (run_from_eq row35034Orientation.signs 8 3 0x5296925395a265a2a952a28153219540213032105287 box35034_14_gram23_run64_eq (box35034_14_gram23_run72_eq)))))))))

def box35034_14_gram23 : Tree 11 := .close 75 0x5296925395a265a2a952a2815321954021303210528792a6a2968193a9839873857392738273a152a2814031a321532150219740213032105287a29681939873857392738273705343524031a9215321435097402130321052878573827350739253a281425140518541403153215021435098409540854021303210a17591749173217380735073a781547143718271327170313210
private theorem box35034_14_gram23_checked : box35034_14_gram23.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram23_run (by decide +kernel)

private def box35034_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram22_right.bind (run row35034Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box35034_14_gram24_run0 : Option (Grid 11) := box35034_14_gram24_run0Rows.map Grid.ofRows
private theorem box35034_14_gram24_run0_eq : (box35034_14_gram22_right.bind (run row35034Orientation.signs 2 0x85415471)) = box35034_14_gram24_run0 := by decide +kernel

private theorem box35034_14_gram24_run : box35034_14_gram22_right.bind (run row35034Orientation.signs 2 0x85415471) = box35034_14_gram24_run0 :=
  box35034_14_gram24_run0_eq

private def box35034_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram24_run0 0 0 3 7 (63327552049929) false).map Grid.toRows)
private def box35034_14_gram24_left : Option (Grid 11) := box35034_14_gram24_leftRows.map Grid.ofRows
private theorem box35034_14_gram24_left_eq : splitChild? row35034Orientation.signs box35034_14_gram24_run0 0 0 3 7 (63327552049929) false = box35034_14_gram24_left := by decide +kernel

private def box35034_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram24_run0 0 0 3 7 (63327552049929) true).map Grid.toRows)
private def box35034_14_gram24_right : Option (Grid 11) := box35034_14_gram24_rightRows.map Grid.ofRows
private theorem box35034_14_gram24_right_eq : splitChild? row35034Orientation.signs box35034_14_gram24_run0 0 0 3 7 (63327552049929) true = box35034_14_gram24_right := by decide +kernel

private def box35034_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram24_left.bind (run row35034Orientation.signs 8 0x21809740a1758273917340313210a78543758573534121808273437198403210437580737031))).map Grid.toRows)
private def box35034_14_gram25_run0 : Option (Grid 11) := box35034_14_gram25_run0Rows.map Grid.ofRows
private theorem box35034_14_gram25_run0_eq : (box35034_14_gram24_left.bind (run row35034Orientation.signs 8 0x21809740a1758273917340313210a78543758573534121808273437198403210437580737031)) = box35034_14_gram25_run0 := by decide +kernel

private def box35034_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram25_run0.bind (run row35034Orientation.signs 8 0x21809740a1758273917340313210a785437585735341))).map Grid.toRows)
private def box35034_14_gram25_run8 : Option (Grid 11) := box35034_14_gram25_run8Rows.map Grid.ofRows
private theorem box35034_14_gram25_run8_eq : (box35034_14_gram25_run0.bind (run row35034Orientation.signs 8 0x21809740a1758273917340313210a785437585735341)) = box35034_14_gram25_run8 := by decide +kernel

private def box35034_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram25_run8.bind (run row35034Orientation.signs 3 0x21809740a175))).map Grid.toRows)
private def box35034_14_gram25_run16 : Option (Grid 11) := box35034_14_gram25_run16Rows.map Grid.ofRows
private theorem box35034_14_gram25_run16_eq : (box35034_14_gram25_run8.bind (run row35034Orientation.signs 3 0x21809740a175)) = box35034_14_gram25_run16 := by decide +kernel

private theorem box35034_14_gram25_run : box35034_14_gram24_left.bind (run row35034Orientation.signs 19 0x21809740a1758273917340313210a78543758573534121808273437198403210437580737031) = box35034_14_gram25_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x21809740a1758273917340313210a78543758573534121808273437198403210437580737031 box35034_14_gram25_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x21809740a1758273917340313210a785437585735341 box35034_14_gram25_run8_eq (box35034_14_gram25_run16_eq))

private def box35034_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram25_run16 0 0 1 7 (-114367572421611) false).map Grid.toRows)
private def box35034_14_gram25_left : Option (Grid 11) := box35034_14_gram25_leftRows.map Grid.ofRows
private theorem box35034_14_gram25_left_eq : splitChild? row35034Orientation.signs box35034_14_gram25_run16 0 0 1 7 (-114367572421611) false = box35034_14_gram25_left := by decide +kernel

private def box35034_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram25_run16 0 0 1 7 (-114367572421611) true).map Grid.toRows)
private def box35034_14_gram25_right : Option (Grid 11) := box35034_14_gram25_rightRows.map Grid.ofRows
private theorem box35034_14_gram25_right_eq : splitChild? row35034Orientation.signs box35034_14_gram25_run16 0 0 1 7 (-114367572421611) true = box35034_14_gram25_right := by decide +kernel

private def box35034_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram25_left.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a175827391738173217390739143a78154714371327170313210))).map Grid.toRows)
private def box35034_14_gram26_run0 : Option (Grid 11) := box35034_14_gram26_run0Rows.map Grid.ofRows
private theorem box35034_14_gram26_run0_eq : (box35034_14_gram25_left.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a175827391738173217390739143a78154714371327170313210)) = box35034_14_gram26_run0 := by decide +kernel

private def box35034_14_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run0.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a1758273917381732173))).map Grid.toRows)
private def box35034_14_gram26_run8 : Option (Grid 11) := box35034_14_gram26_run8Rows.map Grid.ofRows
private theorem box35034_14_gram26_run8_eq : (box35034_14_gram26_run0.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a1758273917381732173)) = box35034_14_gram26_run8 := by decide +kernel

private def box35034_14_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run8.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031))).map Grid.toRows)
private def box35034_14_gram26_run16 : Option (Grid 11) := box35034_14_gram26_run16Rows.map Grid.ofRows
private theorem box35034_14_gram26_run16_eq : (box35034_14_gram26_run8.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031)) = box35034_14_gram26_run16 := by decide +kernel

private def box35034_14_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run16.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a2969873))).map Grid.toRows)
private def box35034_14_gram26_run24 : Option (Grid 11) := box35034_14_gram26_run24Rows.map Grid.ofRows
private theorem box35034_14_gram26_run24_eq : (box35034_14_gram26_run16.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a2969873)) = box35034_14_gram26_run24 := by decide +kernel

private def box35034_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run24.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352))).map Grid.toRows)
private def box35034_14_gram26_run32 : Option (Grid 11) := box35034_14_gram26_run32Rows.map Grid.ofRows
private theorem box35034_14_gram26_run32_eq : (box35034_14_gram26_run24.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352)) = box35034_14_gram26_run32 := by decide +kernel

private def box35034_14_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run32.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6))).map Grid.toRows)
private def box35034_14_gram26_run40 : Option (Grid 11) := box35034_14_gram26_run40Rows.map Grid.ofRows
private theorem box35034_14_gram26_run40_eq : (box35034_14_gram26_run32.bind (run row35034Orientation.signs 8 0xa192a962a152a281827121303210329792a6)) = box35034_14_gram26_run40 := by decide +kernel

private def box35034_14_gram26_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram26_run40.bind (run row35034Orientation.signs 1 0xa192))).map Grid.toRows)
private def box35034_14_gram26_run48 : Option (Grid 11) := box35034_14_gram26_run48Rows.map Grid.ofRows
private theorem box35034_14_gram26_run48_eq : (box35034_14_gram26_run40.bind (run row35034Orientation.signs 1 0xa192)) = box35034_14_gram26_run48 := by decide +kernel

private theorem box35034_14_gram26_run : box35034_14_gram25_left.bind (run row35034Orientation.signs 49 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a175827391738173217390739143a78154714371327170313210) = box35034_14_gram26_run48 :=
  run_from_eq row35034Orientation.signs 8 41 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a175827391738173217390739143a78154714371327170313210 box35034_14_gram26_run0_eq (run_from_eq row35034Orientation.signs 8 33 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a1758273917381732173 box35034_14_gram26_run8_eq (run_from_eq row35034Orientation.signs 8 25 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031 box35034_14_gram26_run16_eq (run_from_eq row35034Orientation.signs 8 17 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a2969873 box35034_14_gram26_run24_eq (run_from_eq row35034Orientation.signs 8 9 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352 box35034_14_gram26_run32_eq (run_from_eq row35034Orientation.signs 8 1 0xa192a962a152a281827121303210329792a6 box35034_14_gram26_run40_eq (box35034_14_gram26_run48_eq))))))

def box35034_14_gram26 : Tree 11 := .close 49 0xa192a962a152a281827121303210329792a6a296a175a793a983987392739173a352a281974021303210a39892a6a29698739273827352739073a281a97153414031974021303210a175827391738173217390739143a78154714371327170313210
private theorem box35034_14_gram26_checked : box35034_14_gram26.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram26_run (by decide +kernel)

private def box35034_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram25_right.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a971854153415041403132709740a175817390739143547143717031))).map Grid.toRows)
private def box35034_14_gram27_run0 : Option (Grid 11) := box35034_14_gram27_run0Rows.map Grid.ofRows
private theorem box35034_14_gram27_run0_eq : (box35034_14_gram25_right.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a971854153415041403132709740a175817390739143547143717031)) = box35034_14_gram27_run0 := by decide +kernel

private def box35034_14_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram27_run0.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a97185415341504140313270))).map Grid.toRows)
private def box35034_14_gram27_run8 : Option (Grid 11) := box35034_14_gram27_run8Rows.map Grid.ofRows
private theorem box35034_14_gram27_run8_eq : (box35034_14_gram27_run0.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a97185415341504140313270)) = box35034_14_gram27_run8 := by decide +kernel

private def box35034_14_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram27_run8.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a1758573927382735273))).map Grid.toRows)
private def box35034_14_gram27_run16 : Option (Grid 11) := box35034_14_gram27_run16Rows.map Grid.ofRows
private theorem box35034_14_gram27_run16_eq : (box35034_14_gram27_run8.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a1758573927382735273)) = box35034_14_gram27_run16 := by decide +kernel

private def box35034_14_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram27_run16.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6))).map Grid.toRows)
private def box35034_14_gram27_run24 : Option (Grid 11) := box35034_14_gram27_run24Rows.map Grid.ofRows
private theorem box35034_14_gram27_run24_eq : (box35034_14_gram27_run16.bind (run row35034Orientation.signs 8 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6)) = box35034_14_gram27_run24 := by decide +kernel

private def box35034_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram27_run24.bind (run row35034Orientation.signs 6 0xa2969265a983987395739253))).map Grid.toRows)
private def box35034_14_gram27_run32 : Option (Grid 11) := box35034_14_gram27_run32Rows.map Grid.ofRows
private theorem box35034_14_gram27_run32_eq : (box35034_14_gram27_run24.bind (run row35034Orientation.signs 6 0xa2969265a983987395739253)) = box35034_14_gram27_run32 := by decide +kernel

private theorem box35034_14_gram27_run : box35034_14_gram25_right.bind (run row35034Orientation.signs 38 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a971854153415041403132709740a175817390739143547143717031) = box35034_14_gram27_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a971854153415041403132709740a175817390739143547143717031 box35034_14_gram27_run0_eq (run_from_eq row35034Orientation.signs 8 22 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a97185415341504140313270 box35034_14_gram27_run8_eq (run_from_eq row35034Orientation.signs 8 14 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a1758573927382735273 box35034_14_gram27_run16_eq (run_from_eq row35034Orientation.signs 8 6 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6 box35034_14_gram27_run24_eq (box35034_14_gram27_run32_eq))))

def box35034_14_gram27 : Tree 11 := .close 38 0xa2969265a98398739573925395a265a2a952a352a2819740954092a6a296a285a375a17585739273827352732173a781a971854153415041403132709740a175817390739143547143717031
private theorem box35034_14_gram27_checked : box35034_14_gram27.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram27_run (by decide +kernel)

def box35034_14_gram25 : Tree 11 := .split 19 0x21809740a1758273917340313210a78543758573534121808273437198403210437580737031 1 7 (-114367572421611) box35034_14_gram26 box35034_14_gram27
private theorem box35034_14_gram25_checked : box35034_14_gram25.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram25_run box35034_14_gram25_left_eq box35034_14_gram25_right_eq box35034_14_gram26_checked box35034_14_gram27_checked

private def box35034_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram24_right.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a175827321303210819398402130321091732173807332717031))).map Grid.toRows)
private def box35034_14_gram28_run0 : Option (Grid 11) := box35034_14_gram28_run0Rows.map Grid.ofRows
private theorem box35034_14_gram28_run0_eq : (box35034_14_gram24_right.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a175827321303210819398402130321091732173807332717031)) = box35034_14_gram28_run0 := by decide +kernel

private def box35034_14_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram28_run0.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a1758273213032108193))).map Grid.toRows)
private def box35034_14_gram28_run8 : Option (Grid 11) := box35034_14_gram28_run8Rows.map Grid.ofRows
private theorem box35034_14_gram28_run8_eq : (box35034_14_gram28_run0.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a1758273213032108193)) = box35034_14_gram28_run8 := by decide +kernel

private def box35034_14_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram28_run8.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021))).map Grid.toRows)
private def box35034_14_gram28_run16 : Option (Grid 11) := box35034_14_gram28_run16Rows.map Grid.ofRows
private theorem box35034_14_gram28_run16_eq : (box35034_14_gram28_run8.bind (run row35034Orientation.signs 8 0xa785a17585738273a152a781a28132108273a152a2815021)) = box35034_14_gram28_run16 := by decide +kernel

private def box35034_14_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram28_run16.bind (run row35034Orientation.signs 4 0xa785a17585738273))).map Grid.toRows)
private def box35034_14_gram28_run24 : Option (Grid 11) := box35034_14_gram28_run24Rows.map Grid.ofRows
private theorem box35034_14_gram28_run24_eq : (box35034_14_gram28_run16.bind (run row35034Orientation.signs 4 0xa785a17585738273)) = box35034_14_gram28_run24 := by decide +kernel

private theorem box35034_14_gram28_run : box35034_14_gram24_right.bind (run row35034Orientation.signs 28 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a175827321303210819398402130321091732173807332717031) = box35034_14_gram28_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a175827321303210819398402130321091732173807332717031 box35034_14_gram28_run0_eq (run_from_eq row35034Orientation.signs 8 12 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a1758273213032108193 box35034_14_gram28_run8_eq (run_from_eq row35034Orientation.signs 8 4 0xa785a17585738273a152a781a28132108273a152a2815021 box35034_14_gram28_run16_eq (box35034_14_gram28_run24_eq)))

private def box35034_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram28_run24 0 0 1 7 (-114367572421611) false).map Grid.toRows)
private def box35034_14_gram28_left : Option (Grid 11) := box35034_14_gram28_leftRows.map Grid.ofRows
private theorem box35034_14_gram28_left_eq : splitChild? row35034Orientation.signs box35034_14_gram28_run24 0 0 1 7 (-114367572421611) false = box35034_14_gram28_left := by decide +kernel

private def box35034_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram28_run24 0 0 1 7 (-114367572421611) true).map Grid.toRows)
private def box35034_14_gram28_right : Option (Grid 11) := box35034_14_gram28_rightRows.map Grid.ofRows
private theorem box35034_14_gram28_right_eq : splitChild? row35034Orientation.signs box35034_14_gram28_run24 0 0 1 7 (-114367572421611) true = box35034_14_gram28_right := by decide +kernel

private def box35034_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram28_left.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a17591748193827391732173a781547132717031))).map Grid.toRows)
private def box35034_14_gram29_run0 : Option (Grid 11) := box35034_14_gram29_run0Rows.map Grid.ofRows
private theorem box35034_14_gram29_run0_eq : (box35034_14_gram28_left.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a17591748193827391732173a781547132717031)) = box35034_14_gram29_run0 := by decide +kernel

private def box35034_14_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram29_run0.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a1759174))).map Grid.toRows)
private def box35034_14_gram29_run8 : Option (Grid 11) := box35034_14_gram29_run8Rows.map Grid.ofRows
private theorem box35034_14_gram29_run8_eq : (box35034_14_gram29_run0.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a1759174)) = box35034_14_gram29_run8 := by decide +kernel

private def box35034_14_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram29_run8.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273))).map Grid.toRows)
private def box35034_14_gram29_run16 : Option (Grid 11) := box35034_14_gram29_run16Rows.map Grid.ofRows
private theorem box35034_14_gram29_run16_eq : (box35034_14_gram29_run8.bind (run row35034Orientation.signs 8 0xa962a952a28152712130321092a6a296819392738273)) = box35034_14_gram29_run16 := by decide +kernel

private def box35034_14_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram29_run16.bind (run row35034Orientation.signs 3 0xa962a952a281))).map Grid.toRows)
private def box35034_14_gram29_run24 : Option (Grid 11) := box35034_14_gram29_run24Rows.map Grid.ofRows
private theorem box35034_14_gram29_run24_eq : (box35034_14_gram29_run16.bind (run row35034Orientation.signs 3 0xa962a952a281)) = box35034_14_gram29_run24 := by decide +kernel

private theorem box35034_14_gram29_run : box35034_14_gram28_left.bind (run row35034Orientation.signs 27 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a17591748193827391732173a781547132717031) = box35034_14_gram29_run24 :=
  run_from_eq row35034Orientation.signs 8 19 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a17591748193827391732173a781547132717031 box35034_14_gram29_run0_eq (run_from_eq row35034Orientation.signs 8 11 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a1759174 box35034_14_gram29_run8_eq (run_from_eq row35034Orientation.signs 8 3 0xa962a952a28152712130321092a6a296819392738273 box35034_14_gram29_run16_eq (box35034_14_gram29_run24_eq)))

def box35034_14_gram29 : Tree 11 := .close 27 0xa962a952a28152712130321092a6a296819392738273a281a9719740954021303210a17591748193827391732173a781547132717031
private theorem box35034_14_gram29_checked : box35034_14_gram29.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram29_run (by decide +kernel)

private def box35034_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram28_right.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a1758173a152a781a2818471547143717031))).map Grid.toRows)
private def box35034_14_gram30_run0 : Option (Grid 11) := box35034_14_gram30_run0Rows.map Grid.ofRows
private theorem box35034_14_gram30_run0_eq : (box35034_14_gram28_right.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a1758173a152a781a2818471547143717031)) = box35034_14_gram30_run0 := by decide +kernel

private def box35034_14_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram30_run0.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a175))).map Grid.toRows)
private def box35034_14_gram30_run8 : Option (Grid 11) := box35034_14_gram30_run8Rows.map Grid.ofRows
private theorem box35034_14_gram30_run8_eq : (box35034_14_gram30_run0.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a175)) = box35034_14_gram30_run8 := by decide +kernel

private def box35034_14_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram30_run8.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175))).map Grid.toRows)
private def box35034_14_gram30_run16 : Option (Grid 11) := box35034_14_gram30_run16Rows.map Grid.ofRows
private theorem box35034_14_gram30_run16_eq : (box35034_14_gram30_run8.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175)) = box35034_14_gram30_run16 := by decide +kernel

private def box35034_14_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram30_run16.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a175))).map Grid.toRows)
private def box35034_14_gram30_run24 : Option (Grid 11) := box35034_14_gram30_run24Rows.map Grid.ofRows
private theorem box35034_14_gram30_run24_eq : (box35034_14_gram30_run16.bind (run row35034Orientation.signs 8 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a175)) = box35034_14_gram30_run24 := by decide +kernel

private def box35034_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram30_run24.bind (run row35034Orientation.signs 7 0x92a592655273925395a265a2a962))).map Grid.toRows)
private def box35034_14_gram30_run32 : Option (Grid 11) := box35034_14_gram30_run32Rows.map Grid.ofRows
private theorem box35034_14_gram30_run32_eq : (box35034_14_gram30_run24.bind (run row35034Orientation.signs 7 0x92a592655273925395a265a2a962)) = box35034_14_gram30_run32 := by decide +kernel

private theorem box35034_14_gram30_run : box35034_14_gram28_right.bind (run row35034Orientation.signs 39 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a1758173a152a781a2818471547143717031) = box35034_14_gram30_run32 :=
  run_from_eq row35034Orientation.signs 8 31 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a1758173a152a781a2818471547143717031 box35034_14_gram30_run0_eq (run_from_eq row35034Orientation.signs 8 23 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a175 box35034_14_gram30_run8_eq (run_from_eq row35034Orientation.signs 8 15 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175 box35034_14_gram30_run16_eq (run_from_eq row35034Orientation.signs 8 7 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a175 box35034_14_gram30_run24_eq (box35034_14_gram30_run32_eq))))

def box35034_14_gram30 : Tree 11 := .close 39 0x92a592655273925395a265a2a962a952a28195402130329792a6a296a17592739073a781a281a9719740a785a175857352735073a781854153414031a1758173a152a781a2818471547143717031
private theorem box35034_14_gram30_checked : box35034_14_gram30.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram30_run (by decide +kernel)

def box35034_14_gram28 : Tree 11 := .split 28 0xa785a17585738273a152a781a28132108273a152a2815021435021303210a175827321303210819398402130321091732173807332717031 1 7 (-114367572421611) box35034_14_gram29 box35034_14_gram30
private theorem box35034_14_gram28_checked : box35034_14_gram28.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram28_run box35034_14_gram28_left_eq box35034_14_gram28_right_eq box35034_14_gram29_checked box35034_14_gram30_checked

def box35034_14_gram24 : Tree 11 := .split 2 0x85415471 3 7 (63327552049929) box35034_14_gram25 box35034_14_gram28
private theorem box35034_14_gram24_checked : box35034_14_gram24.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram24_run box35034_14_gram24_left_eq box35034_14_gram24_right_eq box35034_14_gram25_checked box35034_14_gram28_checked

def box35034_14_gram22 : Tree 11 := .split 3 0x502195732173 1 7 (-126695877778564) box35034_14_gram23 box35034_14_gram24
private theorem box35034_14_gram22_checked : box35034_14_gram22.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram22_run box35034_14_gram22_left_eq box35034_14_gram22_right_eq box35034_14_gram23_checked box35034_14_gram24_checked

def box35034_14_gram6 : Tree 11 := .split 3 0x957454719741 3 7 (43355976102964) box35034_14_gram7 box35034_14_gram22
private theorem box35034_14_gram6_checked : box35034_14_gram6.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram6_run box35034_14_gram6_left_eq box35034_14_gram6_right_eq box35034_14_gram7_checked box35034_14_gram22_checked

def box35034_14_gram2 : Tree 11 := .split 0 0x0 1 7 (-151352488492470) box35034_14_gram3 box35034_14_gram6
private theorem box35034_14_gram2_checked : box35034_14_gram2.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram2_run box35034_14_gram2_left_eq box35034_14_gram2_right_eq box35034_14_gram3_checked box35034_14_gram6_checked

private def box35034_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram1_right.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a17595742173807371533271973170317130))).map Grid.toRows)
private def box35034_14_gram31_run0 : Option (Grid 11) := box35034_14_gram31_run0Rows.map Grid.ofRows
private theorem box35034_14_gram31_run0_eq : (box35034_14_gram1_right.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a17595742173807371533271973170317130)) = box35034_14_gram31_run0 := by decide +kernel

private def box35034_14_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run0.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a175))).map Grid.toRows)
private def box35034_14_gram31_run8 : Option (Grid 11) := box35034_14_gram31_run8Rows.map Grid.ofRows
private theorem box35034_14_gram31_run8_eq : (box35034_14_gram31_run0.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a175)) = box35034_14_gram31_run8 := by decide +kernel

private def box35034_14_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run8.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a281703185217321532198402130321081938273))).map Grid.toRows)
private def box35034_14_gram31_run16 : Option (Grid 11) := box35034_14_gram31_run16Rows.map Grid.ofRows
private theorem box35034_14_gram31_run16_eq : (box35034_14_gram31_run8.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a281703185217321532198402130321081938273)) = box35034_14_gram31_run16 := by decide +kernel

private def box35034_14_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run16.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031))).map Grid.toRows)
private def box35034_14_gram31_run24 : Option (Grid 11) := box35034_14_gram31_run24Rows.map Grid.ofRows
private theorem box35034_14_gram31_run24_eq : (box35034_14_gram31_run16.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031)) = box35034_14_gram31_run24 := by decide +kernel

private def box35034_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run24.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573))).map Grid.toRows)
private def box35034_14_gram31_run32 : Option (Grid 11) := box35034_14_gram31_run32Rows.map Grid.ofRows
private theorem box35034_14_gram31_run32_eq : (box35034_14_gram31_run24.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573)) = box35034_14_gram31_run32 := by decide +kernel

private def box35034_14_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run32.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a97154719741703185217321))).map Grid.toRows)
private def box35034_14_gram31_run40 : Option (Grid 11) := box35034_14_gram31_run40Rows.map Grid.ofRows
private theorem box35034_14_gram31_run40_eq : (box35034_14_gram31_run32.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a97154719741703185217321)) = box35034_14_gram31_run40 := by decide +kernel

private def box35034_14_gram31_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run40.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032))).map Grid.toRows)
private def box35034_14_gram31_run48 : Option (Grid 11) := box35034_14_gram31_run48Rows.map Grid.ofRows
private theorem box35034_14_gram31_run48_eq : (box35034_14_gram31_run40.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032)) = box35034_14_gram31_run48 := by decide +kernel

private def box35034_14_gram31_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run48.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a175))).map Grid.toRows)
private def box35034_14_gram31_run56 : Option (Grid 11) := box35034_14_gram31_run56Rows.map Grid.ofRows
private theorem box35034_14_gram31_run56_eq : (box35034_14_gram31_run48.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a175)) = box35034_14_gram31_run56 := by decide +kernel

private def box35034_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run56.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a97152718521))).map Grid.toRows)
private def box35034_14_gram31_run64 : Option (Grid 11) := box35034_14_gram31_run64Rows.map Grid.ofRows
private theorem box35034_14_gram31_run64_eq : (box35034_14_gram31_run56.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a97152718521)) = box35034_14_gram31_run64 := by decide +kernel

private def box35034_14_gram31_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run64.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573))).map Grid.toRows)
private def box35034_14_gram31_run72 : Option (Grid 11) := box35034_14_gram31_run72Rows.map Grid.ofRows
private theorem box35034_14_gram31_run72_eq : (box35034_14_gram31_run64.bind (run row35034Orientation.signs 8 0x715252a992a795a692a652a6a296a795a78592839573)) = box35034_14_gram31_run72 := by decide +kernel

private def box35034_14_gram31_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram31_run72.bind (run row35034Orientation.signs 3 0x715252a992a7))).map Grid.toRows)
private def box35034_14_gram31_run80 : Option (Grid 11) := box35034_14_gram31_run80Rows.map Grid.ofRows
private theorem box35034_14_gram31_run80_eq : (box35034_14_gram31_run72.bind (run row35034Orientation.signs 3 0x715252a992a7)) = box35034_14_gram31_run80 := by decide +kernel

private theorem box35034_14_gram31_run : box35034_14_gram1_right.bind (run row35034Orientation.signs 83 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a17595742173807371533271973170317130) = box35034_14_gram31_run80 :=
  run_from_eq row35034Orientation.signs 8 75 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a17595742173807371533271973170317130 box35034_14_gram31_run0_eq (run_from_eq row35034Orientation.signs 8 67 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a175 box35034_14_gram31_run8_eq (run_from_eq row35034Orientation.signs 8 59 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a281703185217321532198402130321081938273 box35034_14_gram31_run16_eq (run_from_eq row35034Orientation.signs 8 51 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031 box35034_14_gram31_run24_eq (run_from_eq row35034Orientation.signs 8 43 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573 box35034_14_gram31_run32_eq (run_from_eq row35034Orientation.signs 8 35 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a97154719741703185217321 box35034_14_gram31_run40_eq (run_from_eq row35034Orientation.signs 8 27 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032 box35034_14_gram31_run48_eq (run_from_eq row35034Orientation.signs 8 19 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a175 box35034_14_gram31_run56_eq (run_from_eq row35034Orientation.signs 8 11 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a97152718521 box35034_14_gram31_run64_eq (run_from_eq row35034Orientation.signs 8 3 0x715252a992a795a692a652a6a296a795a78592839573 box35034_14_gram31_run72_eq (box35034_14_gram31_run80_eq))))))))))

def box35034_14_gram31 : Tree 11 := .close 83 0x715252a992a795a692a652a6a296a795a78592839573827365a26592a962a281a9715271852173219740954021303210a296a785a17592839573827391735073813271327032a7814081a9715471974170318521732153215021984021303210a78581938573827391738073a15271327032a2817031852173215321984021303210819382739173807371327321984021303210a17595742173807371533271973170317130
private theorem box35034_14_gram31_checked : box35034_14_gram31.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram31_run (by decide +kernel)

def box35034_14_gram1 : Tree 11 := .split 4 0x9174a78182717351 3 7 (83299127996895) box35034_14_gram2 box35034_14_gram31
private theorem box35034_14_gram1_checked : box35034_14_gram1.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram1_run box35034_14_gram1_left_eq box35034_14_gram1_right_eq box35034_14_gram2_checked box35034_14_gram31_checked

private def box35034_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram0_right.bind (run row35034Orientation.signs 2 0x95415471))).map Grid.toRows)
private def box35034_14_gram32_run0 : Option (Grid 11) := box35034_14_gram32_run0Rows.map Grid.ofRows
private theorem box35034_14_gram32_run0_eq : (box35034_14_gram0_right.bind (run row35034Orientation.signs 2 0x95415471)) = box35034_14_gram32_run0 := by decide +kernel

private theorem box35034_14_gram32_run : box35034_14_gram0_right.bind (run row35034Orientation.signs 2 0x95415471) = box35034_14_gram32_run0 :=
  box35034_14_gram32_run0_eq

private def box35034_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram32_run0 0 0 3 7 (102039267064658) false).map Grid.toRows)
private def box35034_14_gram32_left : Option (Grid 11) := box35034_14_gram32_leftRows.map Grid.ofRows
private theorem box35034_14_gram32_left_eq : splitChild? row35034Orientation.signs box35034_14_gram32_run0 0 0 3 7 (102039267064658) false = box35034_14_gram32_left := by decide +kernel

private def box35034_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram32_run0 0 0 3 7 (102039267064658) true).map Grid.toRows)
private def box35034_14_gram32_right : Option (Grid 11) := box35034_14_gram32_rightRows.map Grid.ofRows
private theorem box35034_14_gram32_right_eq : splitChild? row35034Orientation.signs box35034_14_gram32_run0 0 0 3 7 (102039267064658) true = box35034_14_gram32_right := by decide +kernel

private theorem box35034_14_gram33_run : box35034_14_gram32_left.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram32_left :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram32_left

private def box35034_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram32_left 0 0 1 7 (-52726045636846) false).map Grid.toRows)
private def box35034_14_gram33_left : Option (Grid 11) := box35034_14_gram33_leftRows.map Grid.ofRows
private theorem box35034_14_gram33_left_eq : splitChild? row35034Orientation.signs box35034_14_gram32_left 0 0 1 7 (-52726045636846) false = box35034_14_gram33_left := by decide +kernel

private def box35034_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram32_left 0 0 1 7 (-52726045636846) true).map Grid.toRows)
private def box35034_14_gram33_right : Option (Grid 11) := box35034_14_gram33_rightRows.map Grid.ofRows
private theorem box35034_14_gram33_right_eq : splitChild? row35034Orientation.signs box35034_14_gram32_left 0 0 1 7 (-52726045636846) true = box35034_14_gram33_right := by decide +kernel

private def box35034_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram33_left.bind (run row35034Orientation.signs 1 0x8541))).map Grid.toRows)
private def box35034_14_gram34_run0 : Option (Grid 11) := box35034_14_gram34_run0Rows.map Grid.ofRows
private theorem box35034_14_gram34_run0_eq : (box35034_14_gram33_left.bind (run row35034Orientation.signs 1 0x8541)) = box35034_14_gram34_run0 := by decide +kernel

private theorem box35034_14_gram34_run : box35034_14_gram33_left.bind (run row35034Orientation.signs 1 0x8541) = box35034_14_gram34_run0 :=
  box35034_14_gram34_run0_eq

private def box35034_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram34_run0 0 0 3 7 (52726045636846) false).map Grid.toRows)
private def box35034_14_gram34_left : Option (Grid 11) := box35034_14_gram34_leftRows.map Grid.ofRows
private theorem box35034_14_gram34_left_eq : splitChild? row35034Orientation.signs box35034_14_gram34_run0 0 0 3 7 (52726045636846) false = box35034_14_gram34_left := by decide +kernel

private def box35034_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram34_run0 0 0 3 7 (52726045636846) true).map Grid.toRows)
private def box35034_14_gram34_right : Option (Grid 11) := box35034_14_gram34_rightRows.map Grid.ofRows
private theorem box35034_14_gram34_right_eq : splitChild? row35034Orientation.signs box35034_14_gram34_run0 0 0 3 7 (52726045636846) true = box35034_14_gram34_right := by decide +kernel

private def box35034_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram34_left.bind (run row35034Orientation.signs 1 0x4375))).map Grid.toRows)
private def box35034_14_gram35_run0 : Option (Grid 11) := box35034_14_gram35_run0Rows.map Grid.ofRows
private theorem box35034_14_gram35_run0_eq : (box35034_14_gram34_left.bind (run row35034Orientation.signs 1 0x4375)) = box35034_14_gram35_run0 := by decide +kernel

private theorem box35034_14_gram35_run : box35034_14_gram34_left.bind (run row35034Orientation.signs 1 0x4375) = box35034_14_gram35_run0 :=
  box35034_14_gram35_run0_eq

private def box35034_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram35_run0 0 0 1 7 (-77382656350752) false).map Grid.toRows)
private def box35034_14_gram35_left : Option (Grid 11) := box35034_14_gram35_leftRows.map Grid.ofRows
private theorem box35034_14_gram35_left_eq : splitChild? row35034Orientation.signs box35034_14_gram35_run0 0 0 1 7 (-77382656350752) false = box35034_14_gram35_left := by decide +kernel

private def box35034_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram35_run0 0 0 1 7 (-77382656350752) true).map Grid.toRows)
private def box35034_14_gram35_right : Option (Grid 11) := box35034_14_gram35_rightRows.map Grid.ofRows
private theorem box35034_14_gram35_right_eq : splitChild? row35034Orientation.signs box35034_14_gram35_run0 0 0 1 7 (-77382656350752) true = box35034_14_gram35_right := by decide +kernel

private def box35034_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram35_left.bind (run row35034Orientation.signs 2 0xa7815471))).map Grid.toRows)
private def box35034_14_gram36_run0 : Option (Grid 11) := box35034_14_gram36_run0Rows.map Grid.ofRows
private theorem box35034_14_gram36_run0_eq : (box35034_14_gram35_left.bind (run row35034Orientation.signs 2 0xa7815471)) = box35034_14_gram36_run0 := by decide +kernel

private theorem box35034_14_gram36_run : box35034_14_gram35_left.bind (run row35034Orientation.signs 2 0xa7815471) = box35034_14_gram36_run0 :=
  box35034_14_gram36_run0_eq

private def box35034_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram36_run0 0 0 3 7 (28069434922940) false).map Grid.toRows)
private def box35034_14_gram36_left : Option (Grid 11) := box35034_14_gram36_leftRows.map Grid.ofRows
private theorem box35034_14_gram36_left_eq : splitChild? row35034Orientation.signs box35034_14_gram36_run0 0 0 3 7 (28069434922940) false = box35034_14_gram36_left := by decide +kernel

private def box35034_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram36_run0 0 0 3 7 (28069434922940) true).map Grid.toRows)
private def box35034_14_gram36_right : Option (Grid 11) := box35034_14_gram36_rightRows.map Grid.ofRows
private theorem box35034_14_gram36_right_eq : splitChild? row35034Orientation.signs box35034_14_gram36_run0 0 0 3 7 (28069434922940) true = box35034_14_gram36_right := by decide +kernel

private def box35034_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram36_left.bind (run row35034Orientation.signs 8 0x5273a05232502130a475527350414031327043717031))).map Grid.toRows)
private def box35034_14_gram37_run0 : Option (Grid 11) := box35034_14_gram37_run0Rows.map Grid.ofRows
private theorem box35034_14_gram37_run0_eq : (box35034_14_gram36_left.bind (run row35034Orientation.signs 8 0x5273a05232502130a475527350414031327043717031)) = box35034_14_gram37_run0 := by decide +kernel

private def box35034_14_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram37_run0.bind (run row35034Orientation.signs 3 0x5273a0523250))).map Grid.toRows)
private def box35034_14_gram37_run8 : Option (Grid 11) := box35034_14_gram37_run8Rows.map Grid.ofRows
private theorem box35034_14_gram37_run8_eq : (box35034_14_gram37_run0.bind (run row35034Orientation.signs 3 0x5273a0523250)) = box35034_14_gram37_run8 := by decide +kernel

private theorem box35034_14_gram37_run : box35034_14_gram36_left.bind (run row35034Orientation.signs 11 0x5273a05232502130a475527350414031327043717031) = box35034_14_gram37_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x5273a05232502130a475527350414031327043717031 box35034_14_gram37_run0_eq (box35034_14_gram37_run8_eq)

private def box35034_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram37_run8 0 0 1 7 (-89710961707705) false).map Grid.toRows)
private def box35034_14_gram37_left : Option (Grid 11) := box35034_14_gram37_leftRows.map Grid.ofRows
private theorem box35034_14_gram37_left_eq : splitChild? row35034Orientation.signs box35034_14_gram37_run8 0 0 1 7 (-89710961707705) false = box35034_14_gram37_left := by decide +kernel

private def box35034_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram37_run8 0 0 1 7 (-89710961707705) true).map Grid.toRows)
private def box35034_14_gram37_right : Option (Grid 11) := box35034_14_gram37_rightRows.map Grid.ofRows
private theorem box35034_14_gram37_right_eq : splitChild? row35034Orientation.signs box35034_14_gram37_run8 0 0 1 7 (-89710961707705) true = box35034_14_gram37_right := by decide +kernel

private def box35034_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram37_left.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a475527381738073a78185715471537143717031))).map Grid.toRows)
private def box35034_14_gram38_run0 : Option (Grid 11) := box35034_14_gram38_run0Rows.map Grid.ofRows
private theorem box35034_14_gram38_run0_eq : (box35034_14_gram37_left.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a475527381738073a78185715471537143717031)) = box35034_14_gram38_run0 := by decide +kernel

private def box35034_14_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram38_run0.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a4755273))).map Grid.toRows)
private def box35034_14_gram38_run8 : Option (Grid 11) := box35034_14_gram38_run8Rows.map Grid.ofRows
private theorem box35034_14_gram38_run8_eq : (box35034_14_gram38_run0.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a4755273)) = box35034_14_gram38_run8 := by decide +kernel

private def box35034_14_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram38_run8.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a481))).map Grid.toRows)
private def box35034_14_gram38_run16 : Option (Grid 11) := box35034_14_gram38_run16Rows.map Grid.ofRows
private theorem box35034_14_gram38_run16_eq : (box35034_14_gram38_run8.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a481)) = box35034_14_gram38_run16 := by decide +kernel

private def box35034_14_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram38_run16.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540))).map Grid.toRows)
private def box35034_14_gram38_run24 : Option (Grid 11) := box35034_14_gram38_run24Rows.map Grid.ofRows
private theorem box35034_14_gram38_run24_eq : (box35034_14_gram38_run16.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540)) = box35034_14_gram38_run24 := by decide +kernel

private def box35034_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram38_run24.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a9523250))).map Grid.toRows)
private def box35034_14_gram38_run32 : Option (Grid 11) := box35034_14_gram38_run32Rows.map Grid.ofRows
private theorem box35034_14_gram38_run32_eq : (box35034_14_gram38_run24.bind (run row35034Orientation.signs 8 0x92a692655273925365a26592a9523250)) = box35034_14_gram38_run32 := by decide +kernel

private theorem box35034_14_gram38_run : box35034_14_gram37_left.bind (run row35034Orientation.signs 40 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a475527381738073a78185715471537143717031) = box35034_14_gram38_run32 :=
  run_from_eq row35034Orientation.signs 8 32 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a475527381738073a78185715471537143717031 box35034_14_gram38_run0_eq (run_from_eq row35034Orientation.signs 8 24 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a4755273 box35034_14_gram38_run8_eq (run_from_eq row35034Orientation.signs 8 16 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a481 box35034_14_gram38_run16_eq (run_from_eq row35034Orientation.signs 8 8 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540 box35034_14_gram38_run24_eq (box35034_14_gram38_run32_eq))))

def box35034_14_gram38 : Tree 11 := .close 40 0x92a692655273925365a26592a95232509540a2965273925390533250a9409540a485a475a084857352739053a052a48185715341504140319540a785a475527381738073a78185715471537143717031
private theorem box35034_14_gram38_checked : box35034_14_gram38.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram38_run (by decide +kernel)

private def box35034_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram37_right.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210a475a084817321738073547143717031))).map Grid.toRows)
private def box35034_14_gram39_run0 : Option (Grid 11) := box35034_14_gram39_run0Rows.map Grid.ofRows
private theorem box35034_14_gram39_run0_eq : (box35034_14_gram37_right.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210a475a084817321738073547143717031)) = box35034_14_gram39_run0 := by decide +kernel

private def box35034_14_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram39_run0.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210))).map Grid.toRows)
private def box35034_14_gram39_run8 : Option (Grid 11) := box35034_14_gram39_run8Rows.map Grid.ofRows
private theorem box35034_14_gram39_run8_eq : (box35034_14_gram39_run0.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210)) = box35034_14_gram39_run8 := by decide +kernel

private def box35034_14_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram39_run8.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a08452739253))).map Grid.toRows)
private def box35034_14_gram39_run16 : Option (Grid 11) := box35034_14_gram39_run16Rows.map Grid.ofRows
private theorem box35034_14_gram39_run16_eq : (box35034_14_gram39_run8.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952a950925032509540a296a08452739253)) = box35034_14_gram39_run16 := by decide +kernel

private def box35034_14_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram39_run16.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952))).map Grid.toRows)
private def box35034_14_gram39_run24 : Option (Grid 11) := box35034_14_gram39_run24Rows.map Grid.ofRows
private theorem box35034_14_gram39_run24_eq : (box35034_14_gram39_run16.bind (run row35034Orientation.signs 8 0x926565a2659292a6a29652739253a952)) = box35034_14_gram39_run24 := by decide +kernel

private theorem box35034_14_gram39_run : box35034_14_gram37_right.bind (run row35034Orientation.signs 32 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210a475a084817321738073547143717031) = box35034_14_gram39_run24 :=
  run_from_eq row35034Orientation.signs 8 24 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210a475a084817321738073547143717031 box35034_14_gram39_run0_eq (run_from_eq row35034Orientation.signs 8 16 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210 box35034_14_gram39_run8_eq (run_from_eq row35034Orientation.signs 8 8 0x926565a2659292a6a29652739253a952a950925032509540a296a08452739253 box35034_14_gram39_run16_eq (box35034_14_gram39_run24_eq)))

def box35034_14_gram39 : Tree 11 := .close 32 0x926565a2659292a6a29652739253a952a950925032509540a296a0845273925390538471534150414031a94095403210a475a084817321738073547143717031
private theorem box35034_14_gram39_checked : box35034_14_gram39.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram39_run (by decide +kernel)

def box35034_14_gram37 : Tree 11 := .split 11 0x5273a05232502130a475527350414031327043717031 1 7 (-89710961707705) box35034_14_gram38 box35034_14_gram39
private theorem box35034_14_gram37_checked : box35034_14_gram37.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram37_run box35034_14_gram37_left_eq box35034_14_gram37_right_eq box35034_14_gram38_checked box35034_14_gram39_checked

private def box35034_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram36_right.bind (run row35034Orientation.signs 8 0xa4759540a7858573a0525341327043717031))).map Grid.toRows)
private def box35034_14_gram40_run0 : Option (Grid 11) := box35034_14_gram40_run0Rows.map Grid.ofRows
private theorem box35034_14_gram40_run0_eq : (box35034_14_gram36_right.bind (run row35034Orientation.signs 8 0xa4759540a7858573a0525341327043717031)) = box35034_14_gram40_run0 := by decide +kernel

private def box35034_14_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram40_run0.bind (run row35034Orientation.signs 1 0xa475))).map Grid.toRows)
private def box35034_14_gram40_run8 : Option (Grid 11) := box35034_14_gram40_run8Rows.map Grid.ofRows
private theorem box35034_14_gram40_run8_eq : (box35034_14_gram40_run0.bind (run row35034Orientation.signs 1 0xa475)) = box35034_14_gram40_run8 := by decide +kernel

private theorem box35034_14_gram40_run : box35034_14_gram36_right.bind (run row35034Orientation.signs 9 0xa4759540a7858573a0525341327043717031) = box35034_14_gram40_run8 :=
  run_from_eq row35034Orientation.signs 8 1 0xa4759540a7858573a0525341327043717031 box35034_14_gram40_run0_eq (box35034_14_gram40_run8_eq)

private def box35034_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram40_run8 0 0 1 7 (-89710961707705) false).map Grid.toRows)
private def box35034_14_gram40_left : Option (Grid 11) := box35034_14_gram40_leftRows.map Grid.ofRows
private theorem box35034_14_gram40_left_eq : splitChild? row35034Orientation.signs box35034_14_gram40_run8 0 0 1 7 (-89710961707705) false = box35034_14_gram40_left := by decide +kernel

private def box35034_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram40_run8 0 0 1 7 (-89710961707705) true).map Grid.toRows)
private def box35034_14_gram40_right : Option (Grid 11) := box35034_14_gram40_rightRows.map Grid.ofRows
private theorem box35034_14_gram40_right_eq : splitChild? row35034Orientation.signs box35034_14_gram40_run8 0 0 1 7 (-89710961707705) true = box35034_14_gram40_right := by decide +kernel

private def box35034_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram40_left.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073507397539143a7815471537143717031))).map Grid.toRows)
private def box35034_14_gram41_run0 : Option (Grid 11) := box35034_14_gram41_run0Rows.map Grid.ofRows
private theorem box35034_14_gram41_run0_eq : (box35034_14_gram40_left.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073507397539143a7815471537143717031)) = box35034_14_gram41_run0 := by decide +kernel

private def box35034_14_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram41_run0.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073))).map Grid.toRows)
private def box35034_14_gram41_run8 : Option (Grid 11) := box35034_14_gram41_run8Rows.map Grid.ofRows
private theorem box35034_14_gram41_run8_eq : (box35034_14_gram41_run0.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073)) = box35034_14_gram41_run8 := by decide +kernel

private def box35034_14_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram41_run8.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a97153415041403132709740))).map Grid.toRows)
private def box35034_14_gram41_run16 : Option (Grid 11) := box35034_14_gram41_run16Rows.map Grid.ofRows
private theorem box35034_14_gram41_run16_eq : (box35034_14_gram41_run8.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a97153415041403132709740)) = box35034_14_gram41_run16 := by decide +kernel

private def box35034_14_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram41_run16.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a2965273))).map Grid.toRows)
private def box35034_14_gram41_run24 : Option (Grid 11) := box35034_14_gram41_run24Rows.map Grid.ofRows
private theorem box35034_14_gram41_run24_eq : (box35034_14_gram41_run16.bind (run row35034Orientation.signs 8 0x85a282a1a296a175a9838273a7539253a352325098409540a2965273)) = box35034_14_gram41_run24 := by decide +kernel

private def box35034_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram41_run24.bind (run row35034Orientation.signs 6 0x85a282a1a296a175a9838273))).map Grid.toRows)
private def box35034_14_gram41_run32 : Option (Grid 11) := box35034_14_gram41_run32Rows.map Grid.ofRows
private theorem box35034_14_gram41_run32_eq : (box35034_14_gram41_run24.bind (run row35034Orientation.signs 6 0x85a282a1a296a175a9838273)) = box35034_14_gram41_run32 := by decide +kernel

private theorem box35034_14_gram41_run : box35034_14_gram40_left.bind (run row35034Orientation.signs 38 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073507397539143a7815471537143717031) = box35034_14_gram41_run32 :=
  run_from_eq row35034Orientation.signs 8 30 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073507397539143a7815471537143717031 box35034_14_gram41_run0_eq (run_from_eq row35034Orientation.signs 8 22 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073 box35034_14_gram41_run8_eq (run_from_eq row35034Orientation.signs 8 14 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a97153415041403132709740 box35034_14_gram41_run16_eq (run_from_eq row35034Orientation.signs 8 6 0x85a282a1a296a175a9838273a7539253a352325098409540a2965273 box35034_14_gram41_run24_eq (box35034_14_gram41_run32_eq))))

def box35034_14_gram41 : Tree 11 := .close 38 0x85a282a1a296a175a9838273a7539253a352325098409540a296527392539053a971534150414031327097409540a785a17585735273817321738073507397539143a7815471537143717031
private theorem box35034_14_gram41_checked : box35034_14_gram41.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram41_run (by decide +kernel)

private def box35034_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram40_right.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485a475a084527380735073547143717031))).map Grid.toRows)
private def box35034_14_gram42_run0 : Option (Grid 11) := box35034_14_gram42_run0Rows.map Grid.ofRows
private theorem box35034_14_gram42_run0_eq : (box35034_14_gram40_right.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485a475a084527380735073547143717031)) = box35034_14_gram42_run0 := by decide +kernel

private def box35034_14_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram42_run0.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485))).map Grid.toRows)
private def box35034_14_gram42_run8 : Option (Grid 11) := box35034_14_gram42_run8Rows.map Grid.ofRows
private theorem box35034_14_gram42_run8_eq : (box35034_14_gram42_run0.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485)) = box35034_14_gram42_run8 := by decide +kernel

private def box35034_14_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram42_run8.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a29685735273))).map Grid.toRows)
private def box35034_14_gram42_run16 : Option (Grid 11) := box35034_14_gram42_run16Rows.map Grid.ofRows
private theorem box35034_14_gram42_run16_eq : (box35034_14_gram42_run8.bind (run row35034Orientation.signs 8 0x52a8a29682a5a983827352739253a352325098409540a29685735273)) = box35034_14_gram42_run16 := by decide +kernel

private def box35034_14_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram42_run16.bind (run row35034Orientation.signs 6 0x52a8a29682a5a98382735273))).map Grid.toRows)
private def box35034_14_gram42_run24 : Option (Grid 11) := box35034_14_gram42_run24Rows.map Grid.ofRows
private theorem box35034_14_gram42_run24_eq : (box35034_14_gram42_run16.bind (run row35034Orientation.signs 6 0x52a8a29682a5a98382735273)) = box35034_14_gram42_run24 := by decide +kernel

private theorem box35034_14_gram42_run : box35034_14_gram40_right.bind (run row35034Orientation.signs 30 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485a475a084527380735073547143717031) = box35034_14_gram42_run24 :=
  run_from_eq row35034Orientation.signs 8 22 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485a475a084527380735073547143717031 box35034_14_gram42_run0_eq (run_from_eq row35034Orientation.signs 8 14 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485 box35034_14_gram42_run8_eq (run_from_eq row35034Orientation.signs 8 6 0x52a8a29682a5a983827352739253a352325098409540a29685735273 box35034_14_gram42_run16_eq (box35034_14_gram42_run24_eq)))

def box35034_14_gram42 : Tree 11 := .close 30 0x52a8a29682a5a983827352739253a352325098409540a2968573527392535341504140313270a9409540a485a475a084527380735073547143717031
private theorem box35034_14_gram42_checked : box35034_14_gram42.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram42_run (by decide +kernel)

def box35034_14_gram40 : Tree 11 := .split 9 0xa4759540a7858573a0525341327043717031 1 7 (-89710961707705) box35034_14_gram41 box35034_14_gram42
private theorem box35034_14_gram40_checked : box35034_14_gram40.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram40_run box35034_14_gram40_left_eq box35034_14_gram40_right_eq box35034_14_gram41_checked box35034_14_gram42_checked

def box35034_14_gram36 : Tree 11 := .split 2 0xa7815471 3 7 (28069434922940) box35034_14_gram37 box35034_14_gram40
private theorem box35034_14_gram36_checked : box35034_14_gram36.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram36_run box35034_14_gram36_left_eq box35034_14_gram36_right_eq box35034_14_gram37_checked box35034_14_gram40_checked

private def box35034_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram35_right.bind (run row35034Orientation.signs 8 0x21733210a475a781213021733270a785857154717031))).map Grid.toRows)
private def box35034_14_gram43_run0 : Option (Grid 11) := box35034_14_gram43_run0Rows.map Grid.ofRows
private theorem box35034_14_gram43_run0_eq : (box35034_14_gram35_right.bind (run row35034Orientation.signs 8 0x21733210a475a781213021733270a785857154717031)) = box35034_14_gram43_run0 := by decide +kernel

private def box35034_14_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram43_run0.bind (run row35034Orientation.signs 3 0x21733210a475))).map Grid.toRows)
private def box35034_14_gram43_run8 : Option (Grid 11) := box35034_14_gram43_run8Rows.map Grid.ofRows
private theorem box35034_14_gram43_run8_eq : (box35034_14_gram43_run0.bind (run row35034Orientation.signs 3 0x21733210a475)) = box35034_14_gram43_run8 := by decide +kernel

private theorem box35034_14_gram43_run : box35034_14_gram35_right.bind (run row35034Orientation.signs 11 0x21733210a475a781213021733270a785857154717031) = box35034_14_gram43_run8 :=
  run_from_eq row35034Orientation.signs 8 3 0x21733210a475a781213021733270a785857154717031 box35034_14_gram43_run0_eq (box35034_14_gram43_run8_eq)

private def box35034_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram43_run8 0 0 3 7 (28069434922940) false).map Grid.toRows)
private def box35034_14_gram43_left : Option (Grid 11) := box35034_14_gram43_leftRows.map Grid.ofRows
private theorem box35034_14_gram43_left_eq : splitChild? row35034Orientation.signs box35034_14_gram43_run8 0 0 3 7 (28069434922940) false = box35034_14_gram43_left := by decide +kernel

private def box35034_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram43_run8 0 0 3 7 (28069434922940) true).map Grid.toRows)
private def box35034_14_gram43_right : Option (Grid 11) := box35034_14_gram43_rightRows.map Grid.ofRows
private theorem box35034_14_gram43_right_eq : splitChild? row35034Orientation.signs box35034_14_gram43_run8 0 0 3 7 (28069434922940) true = box35034_14_gram43_right := by decide +kernel

private def box35034_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram43_left.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173217380735073a0524371703121303210))).map Grid.toRows)
private def box35034_14_gram44_run0 : Option (Grid 11) := box35034_14_gram44_run0Rows.map Grid.ofRows
private theorem box35034_14_gram44_run0_eq : (box35034_14_gram43_left.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173217380735073a0524371703121303210)) = box35034_14_gram44_run0 := by decide +kernel

private def box35034_14_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run0.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173))).map Grid.toRows)
private def box35034_14_gram44_run8 : Option (Grid 11) := box35034_14_gram44_run8Rows.map Grid.ofRows
private theorem box35034_14_gram44_run8_eq : (box35034_14_gram44_run0.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173)) = box35034_14_gram44_run8 := by decide +kernel

private def box35034_14_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run8.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a08452732173905353415041))).map Grid.toRows)
private def box35034_14_gram44_run16 : Option (Grid 11) := box35034_14_gram44_run16Rows.map Grid.ofRows
private theorem box35034_14_gram44_run16_eq : (box35034_14_gram44_run8.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a08452732173905353415041)) = box35034_14_gram44_run16 := by decide +kernel

private def box35034_14_gram44_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run16.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a9509540))).map Grid.toRows)
private def box35034_14_gram44_run24 : Option (Grid 11) := box35034_14_gram44_run24Rows.map Grid.ofRows
private theorem box35034_14_gram44_run24_eq : (box35034_14_gram44_run16.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a9509540)) = box35034_14_gram44_run24 := by decide +kernel

private def box35034_14_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run24.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a15298402130))).map Grid.toRows)
private def box35034_14_gram44_run32 : Option (Grid 11) := box35034_14_gram44_run32Rows.map Grid.ofRows
private theorem box35034_14_gram44_run32_eq : (box35034_14_gram44_run24.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a15298402130)) = box35034_14_gram44_run32 := by decide +kernel

private def box35034_14_gram44_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run32.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a296))).map Grid.toRows)
private def box35034_14_gram44_run40 : Option (Grid 11) := box35034_14_gram44_run40Rows.map Grid.ofRows
private theorem box35034_14_gram44_run40_eq : (box35034_14_gram44_run32.bind (run row35034Orientation.signs 8 0xa983a372a962a352a781a28182712130321092a6a296)) = box35034_14_gram44_run40 := by decide +kernel

private def box35034_14_gram44_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram44_run40.bind (run row35034Orientation.signs 3 0xa983a372a962))).map Grid.toRows)
private def box35034_14_gram44_run48 : Option (Grid 11) := box35034_14_gram44_run48Rows.map Grid.ofRows
private theorem box35034_14_gram44_run48_eq : (box35034_14_gram44_run40.bind (run row35034Orientation.signs 3 0xa983a372a962)) = box35034_14_gram44_run48 := by decide +kernel

private theorem box35034_14_gram44_run : box35034_14_gram43_left.bind (run row35034Orientation.signs 51 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173217380735073a0524371703121303210) = box35034_14_gram44_run48 :=
  run_from_eq row35034Orientation.signs 8 43 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173217380735073a0524371703121303210 box35034_14_gram44_run0_eq (run_from_eq row35034Orientation.signs 8 35 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173 box35034_14_gram44_run8_eq (run_from_eq row35034Orientation.signs 8 27 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a08452732173905353415041 box35034_14_gram44_run16_eq (run_from_eq row35034Orientation.signs 8 19 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a9509540 box35034_14_gram44_run24_eq (run_from_eq row35034Orientation.signs 8 11 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a15298402130 box35034_14_gram44_run32_eq (run_from_eq row35034Orientation.signs 8 3 0xa983a372a962a352a781a28182712130321092a6a296 box35034_14_gram44_run40_eq (box35034_14_gram44_run48_eq))))))

def box35034_14_gram44 : Tree 11 := .close 51 0xa983a372a962a352a781a28182712130321092a6a29682a5a98321739253a352a152984021303210a2965273217392539053a950954021303210a084527321739053534150414031a450a940954021303210a0848173217380735073a0524371703121303210
private theorem box35034_14_gram44_checked : box35034_14_gram44.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram44_run (by decide +kernel)

private theorem box35034_14_gram45_run : box35034_14_gram43_right.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram43_right :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram43_right

private def box35034_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram43_right 0 0 1 7 (-65054350993799) false).map Grid.toRows)
private def box35034_14_gram45_left : Option (Grid 11) := box35034_14_gram45_leftRows.map Grid.ofRows
private theorem box35034_14_gram45_left_eq : splitChild? row35034Orientation.signs box35034_14_gram43_right 0 0 1 7 (-65054350993799) false = box35034_14_gram45_left := by decide +kernel

private def box35034_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram43_right 0 0 1 7 (-65054350993799) true).map Grid.toRows)
private def box35034_14_gram45_right : Option (Grid 11) := box35034_14_gram45_rightRows.map Grid.ofRows
private theorem box35034_14_gram45_right_eq : splitChild? row35034Orientation.signs box35034_14_gram43_right 0 0 1 7 (-65054350993799) true = box35034_14_gram45_right := by decide +kernel

private def box35034_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram45_left.bind (run row35034Orientation.signs 8 0x85a2a29682739253a95032509540a084857352739053a05253415041403195403210a47521738073547143717031))).map Grid.toRows)
private def box35034_14_gram46_run0 : Option (Grid 11) := box35034_14_gram46_run0Rows.map Grid.ofRows
private theorem box35034_14_gram46_run0_eq : (box35034_14_gram45_left.bind (run row35034Orientation.signs 8 0x85a2a29682739253a95032509540a084857352739053a05253415041403195403210a47521738073547143717031)) = box35034_14_gram46_run0 := by decide +kernel

private def box35034_14_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram46_run0.bind (run row35034Orientation.signs 8 0x85a2a29682739253a95032509540a084857352739053a052534150414031))).map Grid.toRows)
private def box35034_14_gram46_run8 : Option (Grid 11) := box35034_14_gram46_run8Rows.map Grid.ofRows
private theorem box35034_14_gram46_run8_eq : (box35034_14_gram46_run0.bind (run row35034Orientation.signs 8 0x85a2a29682739253a95032509540a084857352739053a052534150414031)) = box35034_14_gram46_run8 := by decide +kernel

private def box35034_14_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram46_run8.bind (run row35034Orientation.signs 7 0x85a2a29682739253a95032509540))).map Grid.toRows)
private def box35034_14_gram46_run16 : Option (Grid 11) := box35034_14_gram46_run16Rows.map Grid.ofRows
private theorem box35034_14_gram46_run16_eq : (box35034_14_gram46_run8.bind (run row35034Orientation.signs 7 0x85a2a29682739253a95032509540)) = box35034_14_gram46_run16 := by decide +kernel

private theorem box35034_14_gram46_run : box35034_14_gram45_left.bind (run row35034Orientation.signs 23 0x85a2a29682739253a95032509540a084857352739053a05253415041403195403210a47521738073547143717031) = box35034_14_gram46_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0x85a2a29682739253a95032509540a084857352739053a05253415041403195403210a47521738073547143717031 box35034_14_gram46_run0_eq (run_from_eq row35034Orientation.signs 8 7 0x85a2a29682739253a95032509540a084857352739053a052534150414031 box35034_14_gram46_run8_eq (box35034_14_gram46_run16_eq))

def box35034_14_gram46 : Tree 11 := .close 23 0x85a2a29682739253a95032509540a084857352739053a05253415041403195403210a47521738073547143717031
private theorem box35034_14_gram46_checked : box35034_14_gram46.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram45_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram46_run (by decide +kernel)

private def box35034_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram45_right.bind (run row35034Orientation.signs 8 0xa382a352a29682739253a95032509540a084527353415041403132105087a47521738073a05254714371))).map Grid.toRows)
private def box35034_14_gram47_run0 : Option (Grid 11) := box35034_14_gram47_run0Rows.map Grid.ofRows
private theorem box35034_14_gram47_run0_eq : (box35034_14_gram45_right.bind (run row35034Orientation.signs 8 0xa382a352a29682739253a95032509540a084527353415041403132105087a47521738073a05254714371)) = box35034_14_gram47_run0 := by decide +kernel

private def box35034_14_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram47_run0.bind (run row35034Orientation.signs 8 0xa382a352a29682739253a95032509540a0845273534150414031))).map Grid.toRows)
private def box35034_14_gram47_run8 : Option (Grid 11) := box35034_14_gram47_run8Rows.map Grid.ofRows
private theorem box35034_14_gram47_run8_eq : (box35034_14_gram47_run0.bind (run row35034Orientation.signs 8 0xa382a352a29682739253a95032509540a0845273534150414031)) = box35034_14_gram47_run8 := by decide +kernel

private def box35034_14_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram47_run8.bind (run row35034Orientation.signs 5 0xa382a352a29682739253))).map Grid.toRows)
private def box35034_14_gram47_run16 : Option (Grid 11) := box35034_14_gram47_run16Rows.map Grid.ofRows
private theorem box35034_14_gram47_run16_eq : (box35034_14_gram47_run8.bind (run row35034Orientation.signs 5 0xa382a352a29682739253)) = box35034_14_gram47_run16 := by decide +kernel

private theorem box35034_14_gram47_run : box35034_14_gram45_right.bind (run row35034Orientation.signs 21 0xa382a352a29682739253a95032509540a084527353415041403132105087a47521738073a05254714371) = box35034_14_gram47_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0xa382a352a29682739253a95032509540a084527353415041403132105087a47521738073a05254714371 box35034_14_gram47_run0_eq (run_from_eq row35034Orientation.signs 8 5 0xa382a352a29682739253a95032509540a0845273534150414031 box35034_14_gram47_run8_eq (box35034_14_gram47_run16_eq))

def box35034_14_gram47 : Tree 11 := .close 21 0xa382a352a29682739253a95032509540a084527353415041403132105087a47521738073a05254714371
private theorem box35034_14_gram47_checked : box35034_14_gram47.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram47_run (by decide +kernel)

def box35034_14_gram45 : Tree 11 := .split 0 0x0 1 7 (-65054350993799) box35034_14_gram46 box35034_14_gram47
private theorem box35034_14_gram45_checked : box35034_14_gram45.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram43_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram45_run box35034_14_gram45_left_eq box35034_14_gram45_right_eq box35034_14_gram46_checked box35034_14_gram47_checked

def box35034_14_gram43 : Tree 11 := .split 11 0x21733210a475a781213021733270a785857154717031 3 7 (28069434922940) box35034_14_gram44 box35034_14_gram45
private theorem box35034_14_gram43_checked : box35034_14_gram43.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram43_run box35034_14_gram43_left_eq box35034_14_gram43_right_eq box35034_14_gram44_checked box35034_14_gram45_checked

def box35034_14_gram35 : Tree 11 := .split 1 0x4375 1 7 (-77382656350752) box35034_14_gram36 box35034_14_gram43
private theorem box35034_14_gram35_checked : box35034_14_gram35.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram35_run box35034_14_gram35_left_eq box35034_14_gram35_right_eq box35034_14_gram36_checked box35034_14_gram43_checked

private theorem box35034_14_gram48_run : box35034_14_gram34_right.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram34_right :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram34_right

private def box35034_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram34_right 0 0 1 7 (-77382656350752) false).map Grid.toRows)
private def box35034_14_gram48_left : Option (Grid 11) := box35034_14_gram48_leftRows.map Grid.ofRows
private theorem box35034_14_gram48_left_eq : splitChild? row35034Orientation.signs box35034_14_gram34_right 0 0 1 7 (-77382656350752) false = box35034_14_gram48_left := by decide +kernel

private def box35034_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram34_right 0 0 1 7 (-77382656350752) true).map Grid.toRows)
private def box35034_14_gram48_right : Option (Grid 11) := box35034_14_gram48_rightRows.map Grid.ofRows
private theorem box35034_14_gram48_right_eq : splitChild? row35034Orientation.signs box35034_14_gram34_right 0 0 1 7 (-77382656350752) true = box35034_14_gram48_right := by decide +kernel

private def box35034_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram48_left.bind (run row35034Orientation.signs 2 0x54718271))).map Grid.toRows)
private def box35034_14_gram49_run0 : Option (Grid 11) := box35034_14_gram49_run0Rows.map Grid.ofRows
private theorem box35034_14_gram49_run0_eq : (box35034_14_gram48_left.bind (run row35034Orientation.signs 2 0x54718271)) = box35034_14_gram49_run0 := by decide +kernel

private theorem box35034_14_gram49_run : box35034_14_gram48_left.bind (run row35034Orientation.signs 2 0x54718271) = box35034_14_gram49_run0 :=
  box35034_14_gram49_run0_eq

private def box35034_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram49_run0 0 0 3 7 (77382656350752) false).map Grid.toRows)
private def box35034_14_gram49_left : Option (Grid 11) := box35034_14_gram49_leftRows.map Grid.ofRows
private theorem box35034_14_gram49_left_eq : splitChild? row35034Orientation.signs box35034_14_gram49_run0 0 0 3 7 (77382656350752) false = box35034_14_gram49_left := by decide +kernel

private def box35034_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram49_run0 0 0 3 7 (77382656350752) true).map Grid.toRows)
private def box35034_14_gram49_right : Option (Grid 11) := box35034_14_gram49_rightRows.map Grid.ofRows
private theorem box35034_14_gram49_right_eq : splitChild? row35034Orientation.signs box35034_14_gram49_run0 0 0 3 7 (77382656350752) true = box35034_14_gram49_right := by decide +kernel

private def box35034_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram49_left.bind (run row35034Orientation.signs 8 0xa781a1759140a7858573527397535341403195404371327043757031))).map Grid.toRows)
private def box35034_14_gram50_run0 : Option (Grid 11) := box35034_14_gram50_run0Rows.map Grid.ofRows
private theorem box35034_14_gram50_run0_eq : (box35034_14_gram49_left.bind (run row35034Orientation.signs 8 0xa781a1759140a7858573527397535341403195404371327043757031)) = box35034_14_gram50_run0 := by decide +kernel

private def box35034_14_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram50_run0.bind (run row35034Orientation.signs 6 0xa781a1759140a78585735273))).map Grid.toRows)
private def box35034_14_gram50_run8 : Option (Grid 11) := box35034_14_gram50_run8Rows.map Grid.ofRows
private theorem box35034_14_gram50_run8_eq : (box35034_14_gram50_run0.bind (run row35034Orientation.signs 6 0xa781a1759140a78585735273)) = box35034_14_gram50_run8 := by decide +kernel

private theorem box35034_14_gram50_run : box35034_14_gram49_left.bind (run row35034Orientation.signs 14 0xa781a1759140a7858573527397535341403195404371327043757031) = box35034_14_gram50_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0xa781a1759140a7858573527397535341403195404371327043757031 box35034_14_gram50_run0_eq (box35034_14_gram50_run8_eq)

private def box35034_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram50_run8 0 0 1 7 (-89710961707705) false).map Grid.toRows)
private def box35034_14_gram50_left : Option (Grid 11) := box35034_14_gram50_leftRows.map Grid.ofRows
private theorem box35034_14_gram50_left_eq : splitChild? row35034Orientation.signs box35034_14_gram50_run8 0 0 1 7 (-89710961707705) false = box35034_14_gram50_left := by decide +kernel

private def box35034_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram50_run8 0 0 1 7 (-89710961707705) true).map Grid.toRows)
private def box35034_14_gram50_right : Option (Grid 11) := box35034_14_gram50_rightRows.map Grid.ofRows
private theorem box35034_14_gram50_right_eq : splitChild? row35034Orientation.signs box35034_14_gram50_run8 0 0 1 7 (-89710961707705) true = box35034_14_gram50_right := by decide +kernel

private def box35034_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram50_left.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173807350739143a7815471437182717031))).map Grid.toRows)
private def box35034_14_gram51_run0 : Option (Grid 11) := box35034_14_gram51_run0Rows.map Grid.ofRows
private theorem box35034_14_gram51_run0_eq : (box35034_14_gram50_left.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173807350739143a7815471437182717031)) = box35034_14_gram51_run0 := by decide +kernel

private def box35034_14_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram51_run0.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173))).map Grid.toRows)
private def box35034_14_gram51_run8 : Option (Grid 11) := box35034_14_gram51_run8Rows.map Grid.ofRows
private theorem box35034_14_gram51_run8_eq : (box35034_14_gram51_run0.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173)) = box35034_14_gram51_run8 := by decide +kernel

private def box35034_14_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram51_run8.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341))).map Grid.toRows)
private def box35034_14_gram51_run16 : Option (Grid 11) := box35034_14_gram51_run16Rows.map Grid.ofRows
private theorem box35034_14_gram51_run16_eq : (box35034_14_gram51_run8.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341)) = box35034_14_gram51_run16 := by decide +kernel

private def box35034_14_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram51_run16.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a352))).map Grid.toRows)
private def box35034_14_gram51_run24 : Option (Grid 11) := box35034_14_gram51_run24Rows.map Grid.ofRows
private theorem box35034_14_gram51_run24_eq : (box35034_14_gram51_run16.bind (run row35034Orientation.signs 8 0x805385a282a1a281a296a175a983a7539253a352)) = box35034_14_gram51_run24 := by decide +kernel

private def box35034_14_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram51_run24.bind (run row35034Orientation.signs 2 0x805385a2))).map Grid.toRows)
private def box35034_14_gram51_run32 : Option (Grid 11) := box35034_14_gram51_run32Rows.map Grid.ofRows
private theorem box35034_14_gram51_run32_eq : (box35034_14_gram51_run24.bind (run row35034Orientation.signs 2 0x805385a2)) = box35034_14_gram51_run32 := by decide +kernel

private theorem box35034_14_gram51_run : box35034_14_gram50_left.bind (run row35034Orientation.signs 34 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173807350739143a7815471437182717031) = box35034_14_gram51_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173807350739143a7815471437182717031 box35034_14_gram51_run0_eq (run_from_eq row35034Orientation.signs 8 18 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173 box35034_14_gram51_run8_eq (run_from_eq row35034Orientation.signs 8 10 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341 box35034_14_gram51_run16_eq (run_from_eq row35034Orientation.signs 8 2 0x805385a282a1a281a296a175a983a7539253a352 box35034_14_gram51_run24_eq (box35034_14_gram51_run32_eq))))

def box35034_14_gram51 : Tree 11 := .close 34 0x805385a282a1a281a296a175a983a7539253a35221809540a296827352739253a9715341504140313270984097409540a1758173807350739143a7815471437182717031
private theorem box35034_14_gram51_checked : box35034_14_gram51.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram51_run (by decide +kernel)

private def box35034_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram50_right.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540a1758173807350739143547143717031))).map Grid.toRows)
private def box35034_14_gram52_run0 : Option (Grid 11) := box35034_14_gram52_run0Rows.map Grid.ofRows
private theorem box35034_14_gram52_run0_eq : (box35034_14_gram50_right.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540a1758173807350739143547143717031)) = box35034_14_gram52_run0 := by decide +kernel

private def box35034_14_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram52_run0.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540))).map Grid.toRows)
private def box35034_14_gram52_run8 : Option (Grid 11) := box35034_14_gram52_run8Rows.map Grid.ofRows
private theorem box35034_14_gram52_run8_eq : (box35034_14_gram52_run0.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540)) = box35034_14_gram52_run8 := by decide +kernel

private def box35034_14_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram52_run8.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a285857382735273))).map Grid.toRows)
private def box35034_14_gram52_run16 : Option (Grid 11) := box35034_14_gram52_run16Rows.map Grid.ofRows
private theorem box35034_14_gram52_run16_eq : (box35034_14_gram52_run8.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a285857382735273)) = box35034_14_gram52_run16 := by decide +kernel

private def box35034_14_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram52_run16.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a352))).map Grid.toRows)
private def box35034_14_gram52_run24 : Option (Grid 11) := box35034_14_gram52_run24Rows.map Grid.ofRows
private theorem box35034_14_gram52_run24_eq : (box35034_14_gram52_run16.bind (run row35034Orientation.signs 8 0xa752a721213052a832a7a296a375a175a983a7539253a352)) = box35034_14_gram52_run24 := by decide +kernel

private def box35034_14_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram52_run24.bind (run row35034Orientation.signs 4 0xa752a721213052a8))).map Grid.toRows)
private def box35034_14_gram52_run32 : Option (Grid 11) := box35034_14_gram52_run32Rows.map Grid.ofRows
private theorem box35034_14_gram52_run32_eq : (box35034_14_gram52_run24.bind (run row35034Orientation.signs 4 0xa752a721213052a8)) = box35034_14_gram52_run32 := by decide +kernel

private theorem box35034_14_gram52_run : box35034_14_gram50_right.bind (run row35034Orientation.signs 36 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540a1758173807350739143547143717031) = box35034_14_gram52_run32 :=
  run_from_eq row35034Orientation.signs 8 28 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540a1758173807350739143547143717031 box35034_14_gram52_run0_eq (run_from_eq row35034Orientation.signs 8 20 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540 box35034_14_gram52_run8_eq (run_from_eq row35034Orientation.signs 8 12 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a285857382735273 box35034_14_gram52_run16_eq (run_from_eq row35034Orientation.signs 8 4 0xa752a721213052a832a7a296a375a175a983a7539253a352 box35034_14_gram52_run24_eq (box35034_14_gram52_run32_eq))))

def box35034_14_gram52 : Tree 11 := .close 36 0xa752a721213052a832a7a296a375a175a983a7539253a35298409540a296a785a28585738273527350739253a97184715341327097409540a1758173807350739143547143717031
private theorem box35034_14_gram52_checked : box35034_14_gram52.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram50_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram52_run (by decide +kernel)

def box35034_14_gram50 : Tree 11 := .split 14 0xa781a1759140a7858573527397535341403195404371327043757031 1 7 (-89710961707705) box35034_14_gram51 box35034_14_gram52
private theorem box35034_14_gram50_checked : box35034_14_gram50.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram50_run box35034_14_gram50_left_eq box35034_14_gram50_right_eq box35034_14_gram51_checked box35034_14_gram52_checked

private theorem box35034_14_gram53_run : box35034_14_gram49_right.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram49_right :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram49_right

private def box35034_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram49_right 0 0 1 7 (-89710961707705) false).map Grid.toRows)
private def box35034_14_gram53_left : Option (Grid 11) := box35034_14_gram53_leftRows.map Grid.ofRows
private theorem box35034_14_gram53_left_eq : splitChild? row35034Orientation.signs box35034_14_gram49_right 0 0 1 7 (-89710961707705) false = box35034_14_gram53_left := by decide +kernel

private def box35034_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram49_right 0 0 1 7 (-89710961707705) true).map Grid.toRows)
private def box35034_14_gram53_right : Option (Grid 11) := box35034_14_gram53_rightRows.map Grid.ofRows
private theorem box35034_14_gram53_right_eq : splitChild? row35034Orientation.signs box35034_14_gram49_right 0 0 1 7 (-89710961707705) true = box35034_14_gram53_right := by decide +kernel

private def box35034_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram53_left.bind (run row35034Orientation.signs 8 0xa175a7813210a175a78585735341403121303210437143505043502121309174547143713271))).map Grid.toRows)
private def box35034_14_gram54_run0 : Option (Grid 11) := box35034_14_gram54_run0Rows.map Grid.ofRows
private theorem box35034_14_gram54_run0_eq : (box35034_14_gram53_left.bind (run row35034Orientation.signs 8 0xa175a7813210a175a78585735341403121303210437143505043502121309174547143713271)) = box35034_14_gram54_run0 := by decide +kernel

private def box35034_14_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram54_run0.bind (run row35034Orientation.signs 8 0xa175a7813210a175a785857353414031213032104371))).map Grid.toRows)
private def box35034_14_gram54_run8 : Option (Grid 11) := box35034_14_gram54_run8Rows.map Grid.ofRows
private theorem box35034_14_gram54_run8_eq : (box35034_14_gram54_run0.bind (run row35034Orientation.signs 8 0xa175a7813210a175a785857353414031213032104371)) = box35034_14_gram54_run8 := by decide +kernel

private def box35034_14_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram54_run8.bind (run row35034Orientation.signs 3 0xa175a7813210))).map Grid.toRows)
private def box35034_14_gram54_run16 : Option (Grid 11) := box35034_14_gram54_run16Rows.map Grid.ofRows
private theorem box35034_14_gram54_run16_eq : (box35034_14_gram54_run8.bind (run row35034Orientation.signs 3 0xa175a7813210)) = box35034_14_gram54_run16 := by decide +kernel

private theorem box35034_14_gram54_run : box35034_14_gram53_left.bind (run row35034Orientation.signs 19 0xa175a7813210a175a78585735341403121303210437143505043502121309174547143713271) = box35034_14_gram54_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0xa175a7813210a175a78585735341403121303210437143505043502121309174547143713271 box35034_14_gram54_run0_eq (run_from_eq row35034Orientation.signs 8 3 0xa175a7813210a175a785857353414031213032104371 box35034_14_gram54_run8_eq (box35034_14_gram54_run16_eq))

private def box35034_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram54_run16 0 0 3 7 (89710961707705) false).map Grid.toRows)
private def box35034_14_gram54_left : Option (Grid 11) := box35034_14_gram54_leftRows.map Grid.ofRows
private theorem box35034_14_gram54_left_eq : splitChild? row35034Orientation.signs box35034_14_gram54_run16 0 0 3 7 (89710961707705) false = box35034_14_gram54_left := by decide +kernel

private def box35034_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram54_run16 0 0 3 7 (89710961707705) true).map Grid.toRows)
private def box35034_14_gram54_right : Option (Grid 11) := box35034_14_gram54_rightRows.map Grid.ofRows
private theorem box35034_14_gram54_right_eq : splitChild? row35034Orientation.signs box35034_14_gram54_run16 0 0 3 7 (89710961707705) true = box35034_14_gram54_right := by decide +kernel

private def box35034_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram54_left.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a78595738573827352739173817380739143537143717031))).map Grid.toRows)
private def box35034_14_gram55_run0 : Option (Grid 11) := box35034_14_gram55_run0Rows.map Grid.ofRows
private theorem box35034_14_gram55_run0_eq : (box35034_14_gram54_left.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a78595738573827352739173817380739143537143717031)) = box35034_14_gram55_run0 := by decide +kernel

private def box35034_14_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram55_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a785957385738273))).map Grid.toRows)
private def box35034_14_gram55_run8 : Option (Grid 11) := box35034_14_gram55_run8Rows.map Grid.ofRows
private theorem box35034_14_gram55_run8_eq : (box35034_14_gram55_run0.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a785957385738273)) = box35034_14_gram55_run8 := by decide +kernel

private def box35034_14_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram55_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a97182719541))).map Grid.toRows)
private def box35034_14_gram55_run16 : Option (Grid 11) := box35034_14_gram55_run16Rows.map Grid.ofRows
private theorem box35034_14_gram55_run16_eq : (box35034_14_gram55_run8.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a97182719541)) = box35034_14_gram55_run16 := by decide +kernel

private def box35034_14_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram55_run16.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740))).map Grid.toRows)
private def box35034_14_gram55_run24 : Option (Grid 11) := box35034_14_gram55_run24Rows.map Grid.ofRows
private theorem box35034_14_gram55_run24_eq : (box35034_14_gram55_run16.bind (run row35034Orientation.signs 8 0xa9839873975395a2a962a952a352a2818271218098409740)) = box35034_14_gram55_run24 := by decide +kernel

private def box35034_14_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram55_run24.bind (run row35034Orientation.signs 4 0xa9839873975395a2))).map Grid.toRows)
private def box35034_14_gram55_run32 : Option (Grid 11) := box35034_14_gram55_run32Rows.map Grid.ofRows
private theorem box35034_14_gram55_run32_eq : (box35034_14_gram55_run24.bind (run row35034Orientation.signs 4 0xa9839873975395a2)) = box35034_14_gram55_run32 := by decide +kernel

private theorem box35034_14_gram55_run : box35034_14_gram54_left.bind (run row35034Orientation.signs 36 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a78595738573827352739173817380739143537143717031) = box35034_14_gram55_run32 :=
  run_from_eq row35034Orientation.signs 8 28 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a78595738573827352739173817380739143537143717031 box35034_14_gram55_run0_eq (run_from_eq row35034Orientation.signs 8 20 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a785957385738273 box35034_14_gram55_run8_eq (run_from_eq row35034Orientation.signs 8 12 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a97182719541 box35034_14_gram55_run16_eq (run_from_eq row35034Orientation.signs 8 4 0xa9839873975395a2a962a952a352a2818271218098409740 box35034_14_gram55_run24_eq (box35034_14_gram55_run32_eq))))

def box35034_14_gram55 : Tree 11 := .close 36 0xa9839873975395a2a962a952a352a2818271218098409740321092a6a2969253a281a971827195415341403121809740a78595738573827352739173817380739143537143717031
private theorem box35034_14_gram55_checked : box35034_14_gram55.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram54_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram55_run (by decide +kernel)

private def box35034_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram54_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a9715271974095402130a785957385739173817332717031))).map Grid.toRows)
private def box35034_14_gram56_run0 : Option (Grid 11) := box35034_14_gram56_run0Rows.map Grid.ofRows
private theorem box35034_14_gram56_run0_eq : (box35034_14_gram54_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a9715271974095402130a785957385739173817332717031)) = box35034_14_gram56_run0 := by decide +kernel

private def box35034_14_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram56_run0.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a971527197409540))).map Grid.toRows)
private def box35034_14_gram56_run8 : Option (Grid 11) := box35034_14_gram56_run8Rows.map Grid.ofRows
private theorem box35034_14_gram56_run8_eq : (box35034_14_gram56_run0.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a971527197409540)) = box35034_14_gram56_run8 := by decide +kernel

private def box35034_14_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram56_run8.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a15252719840))).map Grid.toRows)
private def box35034_14_gram56_run16 : Option (Grid 11) := box35034_14_gram56_run16Rows.map Grid.ofRows
private theorem box35034_14_gram56_run16_eq : (box35034_14_gram56_run8.bind (run row35034Orientation.signs 8 0x21a8a296a975a98398738273a7539253a352a15252719840)) = box35034_14_gram56_run16 := by decide +kernel

private def box35034_14_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram56_run16.bind (run row35034Orientation.signs 4 0x21a8a296a975a983))).map Grid.toRows)
private def box35034_14_gram56_run24 : Option (Grid 11) := box35034_14_gram56_run24Rows.map Grid.ofRows
private theorem box35034_14_gram56_run24_eq : (box35034_14_gram56_run16.bind (run row35034Orientation.signs 4 0x21a8a296a975a983)) = box35034_14_gram56_run24 := by decide +kernel

private theorem box35034_14_gram56_run : box35034_14_gram54_right.bind (run row35034Orientation.signs 28 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a9715271974095402130a785957385739173817332717031) = box35034_14_gram56_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a9715271974095402130a785957385739173817332717031 box35034_14_gram56_run0_eq (run_from_eq row35034Orientation.signs 8 12 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a971527197409540 box35034_14_gram56_run8_eq (run_from_eq row35034Orientation.signs 8 4 0x21a8a296a975a98398738273a7539253a352a15252719840 box35034_14_gram56_run16_eq (box35034_14_gram56_run24_eq)))

def box35034_14_gram56 : Tree 11 := .close 28 0x21a8a296a975a98398738273a7539253a352a1525271984021303210a2969253a9715271974095402130a785957385739173817332717031
private theorem box35034_14_gram56_checked : box35034_14_gram56.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram54_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram56_run (by decide +kernel)

def box35034_14_gram54 : Tree 11 := .split 19 0xa175a7813210a175a78585735341403121303210437143505043502121309174547143713271 3 7 (89710961707705) box35034_14_gram55 box35034_14_gram56
private theorem box35034_14_gram54_checked : box35034_14_gram54.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram54_run box35034_14_gram54_left_eq box35034_14_gram54_right_eq box35034_14_gram55_checked box35034_14_gram56_checked

private def box35034_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram53_right.bind (run row35034Orientation.signs 8 0xa175a7812180a175a7858573827353414031437143758073975354717031))).map Grid.toRows)
private def box35034_14_gram57_run0 : Option (Grid 11) := box35034_14_gram57_run0Rows.map Grid.ofRows
private theorem box35034_14_gram57_run0_eq : (box35034_14_gram53_right.bind (run row35034Orientation.signs 8 0xa175a7812180a175a7858573827353414031437143758073975354717031)) = box35034_14_gram57_run0 := by decide +kernel

private def box35034_14_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram57_run0.bind (run row35034Orientation.signs 7 0xa175a7812180a175a78585738273))).map Grid.toRows)
private def box35034_14_gram57_run8 : Option (Grid 11) := box35034_14_gram57_run8Rows.map Grid.ofRows
private theorem box35034_14_gram57_run8_eq : (box35034_14_gram57_run0.bind (run row35034Orientation.signs 7 0xa175a7812180a175a78585738273)) = box35034_14_gram57_run8 := by decide +kernel

private theorem box35034_14_gram57_run : box35034_14_gram53_right.bind (run row35034Orientation.signs 15 0xa175a7812180a175a7858573827353414031437143758073975354717031) = box35034_14_gram57_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0xa175a7812180a175a7858573827353414031437143758073975354717031 box35034_14_gram57_run0_eq (box35034_14_gram57_run8_eq)

private def box35034_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram57_run8 0 0 3 7 (89710961707705) false).map Grid.toRows)
private def box35034_14_gram57_left : Option (Grid 11) := box35034_14_gram57_leftRows.map Grid.ofRows
private theorem box35034_14_gram57_left_eq : splitChild? row35034Orientation.signs box35034_14_gram57_run8 0 0 3 7 (89710961707705) false = box35034_14_gram57_left := by decide +kernel

private def box35034_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram57_run8 0 0 3 7 (89710961707705) true).map Grid.toRows)
private def box35034_14_gram57_right : Option (Grid 11) := box35034_14_gram57_rightRows.map Grid.ofRows
private theorem box35034_14_gram57_right_eq : splitChild? row35034Orientation.signs box35034_14_gram57_run8 0 0 3 7 (89710961707705) true = box35034_14_gram57_right := by decide +kernel

private def box35034_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram57_left.bind (run row35034Orientation.signs 8 0x52a8a29652739253a971827153412180327097409540a785857382735273817380739143437170313210))).map Grid.toRows)
private def box35034_14_gram58_run0 : Option (Grid 11) := box35034_14_gram58_run0Rows.map Grid.ofRows
private theorem box35034_14_gram58_run0_eq : (box35034_14_gram57_left.bind (run row35034Orientation.signs 8 0x52a8a29652739253a971827153412180327097409540a785857382735273817380739143437170313210)) = box35034_14_gram58_run0 := by decide +kernel

private def box35034_14_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a29652739253a971827153412180327097409540a7858573))).map Grid.toRows)
private def box35034_14_gram58_run8 : Option (Grid 11) := box35034_14_gram58_run8Rows.map Grid.ofRows
private theorem box35034_14_gram58_run8_eq : (box35034_14_gram58_run0.bind (run row35034Orientation.signs 8 0x52a8a29652739253a971827153412180327097409540a7858573)) = box35034_14_gram58_run8 := by decide +kernel

private def box35034_14_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram58_run8.bind (run row35034Orientation.signs 5 0x52a8a29652739253a971))).map Grid.toRows)
private def box35034_14_gram58_run16 : Option (Grid 11) := box35034_14_gram58_run16Rows.map Grid.ofRows
private theorem box35034_14_gram58_run16_eq : (box35034_14_gram58_run8.bind (run row35034Orientation.signs 5 0x52a8a29652739253a971)) = box35034_14_gram58_run16 := by decide +kernel

private theorem box35034_14_gram58_run : box35034_14_gram57_left.bind (run row35034Orientation.signs 21 0x52a8a29652739253a971827153412180327097409540a785857382735273817380739143437170313210) = box35034_14_gram58_run16 :=
  run_from_eq row35034Orientation.signs 8 13 0x52a8a29652739253a971827153412180327097409540a785857382735273817380739143437170313210 box35034_14_gram58_run0_eq (run_from_eq row35034Orientation.signs 8 5 0x52a8a29652739253a971827153412180327097409540a7858573 box35034_14_gram58_run8_eq (box35034_14_gram58_run16_eq))

def box35034_14_gram58 : Tree 11 := .close 21 0x52a8a29652739253a971827153412180327097409540a785857382735273817380739143437170313210
private theorem box35034_14_gram58_checked : box35034_14_gram58.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram57_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram58_run (by decide +kernel)

private def box35034_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram57_right.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a7859573857382735273917381738073914343713271703195403210))).map Grid.toRows)
private def box35034_14_gram59_run0 : Option (Grid 11) := box35034_14_gram59_run0Rows.map Grid.ofRows
private theorem box35034_14_gram59_run0_eq : (box35034_14_gram57_right.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a7859573857382735273917381738073914343713271703195403210)) = box35034_14_gram59_run0 := by decide +kernel

private def box35034_14_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram59_run0.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a78595738573827352739173))).map Grid.toRows)
private def box35034_14_gram59_run8 : Option (Grid 11) := box35034_14_gram59_run8Rows.map Grid.ofRows
private theorem box35034_14_gram59_run8_eq : (box35034_14_gram59_run0.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a78595738573827352739173)) = box35034_14_gram59_run8 := by decide +kernel

private def box35034_14_gram59_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram59_run8.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a9718471827140312180))).map Grid.toRows)
private def box35034_14_gram59_run16 : Option (Grid 11) := box35034_14_gram59_run16Rows.map Grid.ofRows
private theorem box35034_14_gram59_run16_eq : (box35034_14_gram59_run8.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a9718471827140312180)) = box35034_14_gram59_run16 := by decide +kernel

private def box35034_14_gram59_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram59_run16.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6))).map Grid.toRows)
private def box35034_14_gram59_run24 : Option (Grid 11) := box35034_14_gram59_run24Rows.map Grid.ofRows
private theorem box35034_14_gram59_run24_eq : (box35034_14_gram59_run16.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6)) = box35034_14_gram59_run24 := by decide +kernel

private def box35034_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram59_run24.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352))).map Grid.toRows)
private def box35034_14_gram59_run32 : Option (Grid 11) := box35034_14_gram59_run32Rows.map Grid.ofRows
private theorem box35034_14_gram59_run32_eq : (box35034_14_gram59_run24.bind (run row35034Orientation.signs 8 0x21a7a796a296a98392537692a182a962a352)) = box35034_14_gram59_run32 := by decide +kernel

private def box35034_14_gram59_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram59_run32.bind (run row35034Orientation.signs 1 0x21a7))).map Grid.toRows)
private def box35034_14_gram59_run40 : Option (Grid 11) := box35034_14_gram59_run40Rows.map Grid.ofRows
private theorem box35034_14_gram59_run40_eq : (box35034_14_gram59_run32.bind (run row35034Orientation.signs 1 0x21a7)) = box35034_14_gram59_run40 := by decide +kernel

private theorem box35034_14_gram59_run : box35034_14_gram57_right.bind (run row35034Orientation.signs 41 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a7859573857382735273917381738073914343713271703195403210) = box35034_14_gram59_run40 :=
  run_from_eq row35034Orientation.signs 8 33 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a7859573857382735273917381738073914343713271703195403210 box35034_14_gram59_run0_eq (run_from_eq row35034Orientation.signs 8 25 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a78595738573827352739173 box35034_14_gram59_run8_eq (run_from_eq row35034Orientation.signs 8 17 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a9718471827140312180 box35034_14_gram59_run16_eq (run_from_eq row35034Orientation.signs 8 9 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6 box35034_14_gram59_run24_eq (run_from_eq row35034Orientation.signs 8 1 0x21a7a796a296a98392537692a182a962a352 box35034_14_gram59_run32_eq (box35034_14_gram59_run40_eq)))))

def box35034_14_gram59 : Tree 11 := .close 41 0x21a7a796a296a98392537692a182a962a352a152a2818271218098409740321092a6a2969253a281a971847182714031218032709740a7859573857382735273917381738073914343713271703195403210
private theorem box35034_14_gram59_checked : box35034_14_gram59.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram57_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram59_run (by decide +kernel)

def box35034_14_gram57 : Tree 11 := .split 15 0xa175a7812180a175a7858573827353414031437143758073975354717031 3 7 (89710961707705) box35034_14_gram58 box35034_14_gram59
private theorem box35034_14_gram57_checked : box35034_14_gram57.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram53_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram57_run box35034_14_gram57_left_eq box35034_14_gram57_right_eq box35034_14_gram58_checked box35034_14_gram59_checked

def box35034_14_gram53 : Tree 11 := .split 0 0x0 1 7 (-89710961707705) box35034_14_gram54 box35034_14_gram57
private theorem box35034_14_gram53_checked : box35034_14_gram53.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram53_run box35034_14_gram53_left_eq box35034_14_gram53_right_eq box35034_14_gram54_checked box35034_14_gram57_checked

def box35034_14_gram49 : Tree 11 := .split 2 0x54718271 3 7 (77382656350752) box35034_14_gram50 box35034_14_gram53
private theorem box35034_14_gram49_checked : box35034_14_gram49.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram48_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram49_run box35034_14_gram49_left_eq box35034_14_gram49_right_eq box35034_14_gram50_checked box35034_14_gram53_checked

private def box35034_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram48_right.bind (run row35034Orientation.signs 1 0x5471))).map Grid.toRows)
private def box35034_14_gram60_run0 : Option (Grid 11) := box35034_14_gram60_run0Rows.map Grid.ofRows
private theorem box35034_14_gram60_run0_eq : (box35034_14_gram48_right.bind (run row35034Orientation.signs 1 0x5471)) = box35034_14_gram60_run0 := by decide +kernel

private theorem box35034_14_gram60_run : box35034_14_gram48_right.bind (run row35034Orientation.signs 1 0x5471) = box35034_14_gram60_run0 :=
  box35034_14_gram60_run0_eq

private def box35034_14_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram60_run0 0 0 3 7 (77382656350752) false).map Grid.toRows)
private def box35034_14_gram60_left : Option (Grid 11) := box35034_14_gram60_leftRows.map Grid.ofRows
private theorem box35034_14_gram60_left_eq : splitChild? row35034Orientation.signs box35034_14_gram60_run0 0 0 3 7 (77382656350752) false = box35034_14_gram60_left := by decide +kernel

private def box35034_14_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram60_run0 0 0 3 7 (77382656350752) true).map Grid.toRows)
private def box35034_14_gram60_right : Option (Grid 11) := box35034_14_gram60_rightRows.map Grid.ofRows
private theorem box35034_14_gram60_right_eq : splitChild? row35034Orientation.signs box35034_14_gram60_run0 0 0 3 7 (77382656350752) true = box35034_14_gram60_right := by decide +kernel

private def box35034_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram60_left.bind (run row35034Orientation.signs 8 0xa475a175a781a052a78585735273534140314371327043757031))).map Grid.toRows)
private def box35034_14_gram61_run0 : Option (Grid 11) := box35034_14_gram61_run0Rows.map Grid.ofRows
private theorem box35034_14_gram61_run0_eq : (box35034_14_gram60_left.bind (run row35034Orientation.signs 8 0xa475a175a781a052a78585735273534140314371327043757031)) = box35034_14_gram61_run0 := by decide +kernel

private def box35034_14_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram61_run0.bind (run row35034Orientation.signs 5 0xa475a175a781a052a785))).map Grid.toRows)
private def box35034_14_gram61_run8 : Option (Grid 11) := box35034_14_gram61_run8Rows.map Grid.ofRows
private theorem box35034_14_gram61_run8_eq : (box35034_14_gram61_run0.bind (run row35034Orientation.signs 5 0xa475a175a781a052a785)) = box35034_14_gram61_run8 := by decide +kernel

private theorem box35034_14_gram61_run : box35034_14_gram60_left.bind (run row35034Orientation.signs 13 0xa475a175a781a052a78585735273534140314371327043757031) = box35034_14_gram61_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0xa475a175a781a052a78585735273534140314371327043757031 box35034_14_gram61_run0_eq (box35034_14_gram61_run8_eq)

private def box35034_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram61_run8 0 0 1 7 (-65054350993799) false).map Grid.toRows)
private def box35034_14_gram61_left : Option (Grid 11) := box35034_14_gram61_leftRows.map Grid.ofRows
private theorem box35034_14_gram61_left_eq : splitChild? row35034Orientation.signs box35034_14_gram61_run8 0 0 1 7 (-65054350993799) false = box35034_14_gram61_left := by decide +kernel

private def box35034_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram61_run8 0 0 1 7 (-65054350993799) true).map Grid.toRows)
private def box35034_14_gram61_right : Option (Grid 11) := box35034_14_gram61_rightRows.map Grid.ofRows
private theorem box35034_14_gram61_right_eq : splitChild? row35034Orientation.signs box35034_14_gram61_run8 0 0 1 7 (-65054350993799) true = box35034_14_gram61_right := by decide +kernel

private def box35034_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram61_left.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540a475a0848073a7815471437150717031))).map Grid.toRows)
private def box35034_14_gram62_run0 : Option (Grid 11) := box35034_14_gram62_run0Rows.map Grid.ofRows
private theorem box35034_14_gram62_run0_eq : (box35034_14_gram61_left.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540a475a0848073a7815471437150717031)) = box35034_14_gram62_run0 := by decide +kernel

private def box35034_14_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram62_run0.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540))).map Grid.toRows)
private def box35034_14_gram62_run8 : Option (Grid 11) := box35034_14_gram62_run8Rows.map Grid.ofRows
private theorem box35034_14_gram62_run8_eq : (box35034_14_gram62_run0.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540)) = box35034_14_gram62_run8 := by decide +kernel

private def box35034_14_gram62_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram62_run8.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a7858573))).map Grid.toRows)
private def box35034_14_gram62_run16 : Option (Grid 11) := box35034_14_gram62_run16Rows.map Grid.ofRows
private theorem box35034_14_gram62_run16_eq : (box35034_14_gram62_run8.bind (run row35034Orientation.signs 8 0xa752a73252a832a8a29682a5a375a983a352a296a7858573)) = box35034_14_gram62_run16 := by decide +kernel

private def box35034_14_gram62_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram62_run16.bind (run row35034Orientation.signs 4 0xa752a73252a832a8))).map Grid.toRows)
private def box35034_14_gram62_run24 : Option (Grid 11) := box35034_14_gram62_run24Rows.map Grid.ofRows
private theorem box35034_14_gram62_run24_eq : (box35034_14_gram62_run16.bind (run row35034Orientation.signs 4 0xa752a73252a832a8)) = box35034_14_gram62_run24 := by decide +kernel

private theorem box35034_14_gram62_run : box35034_14_gram61_left.bind (run row35034Orientation.signs 28 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540a475a0848073a7815471437150717031) = box35034_14_gram62_run24 :=
  run_from_eq row35034Orientation.signs 8 20 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540a475a0848073a7815471437150717031 box35034_14_gram62_run0_eq (run_from_eq row35034Orientation.signs 8 12 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540 box35034_14_gram62_run8_eq (run_from_eq row35034Orientation.signs 8 4 0xa752a73252a832a8a29682a5a375a983a352a296a7858573 box35034_14_gram62_run16_eq (box35034_14_gram62_run24_eq)))

def box35034_14_gram62 : Tree 11 := .close 28 0xa752a73252a832a8a29682a5a375a983a352a296a785857382735273925353413270a94098409540a475a0848073a7815471437150717031
private theorem box35034_14_gram62_checked : box35034_14_gram62.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram62_run (by decide +kernel)

private def box35034_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram61_right.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a783a753a952a352a29682735273925353413270a9509540a08480735471437150717031))).map Grid.toRows)
private def box35034_14_gram63_run0 : Option (Grid 11) := box35034_14_gram63_run0Rows.map Grid.ofRows
private theorem box35034_14_gram63_run0_eq : (box35034_14_gram61_right.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a783a753a952a352a29682735273925353413270a9509540a08480735471437150717031)) = box35034_14_gram63_run0 := by decide +kernel

private def box35034_14_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram63_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a783a753a952a352a29682735273925353413270))).map Grid.toRows)
private def box35034_14_gram63_run8 : Option (Grid 11) := box35034_14_gram63_run8Rows.map Grid.ofRows
private theorem box35034_14_gram63_run8_eq : (box35034_14_gram63_run0.bind (run row35034Orientation.signs 8 0x32a832a7a387a296a783a753a952a352a29682735273925353413270)) = box35034_14_gram63_run8 := by decide +kernel

private def box35034_14_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram63_run8.bind (run row35034Orientation.signs 6 0x32a832a7a387a296a783a753))).map Grid.toRows)
private def box35034_14_gram63_run16 : Option (Grid 11) := box35034_14_gram63_run16Rows.map Grid.ofRows
private theorem box35034_14_gram63_run16_eq : (box35034_14_gram63_run8.bind (run row35034Orientation.signs 6 0x32a832a7a387a296a783a753)) = box35034_14_gram63_run16 := by decide +kernel

private theorem box35034_14_gram63_run : box35034_14_gram61_right.bind (run row35034Orientation.signs 22 0x32a832a7a387a296a783a753a952a352a29682735273925353413270a9509540a08480735471437150717031) = box35034_14_gram63_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x32a832a7a387a296a783a753a952a352a29682735273925353413270a9509540a08480735471437150717031 box35034_14_gram63_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x32a832a7a387a296a783a753a952a352a29682735273925353413270 box35034_14_gram63_run8_eq (box35034_14_gram63_run16_eq))

def box35034_14_gram63 : Tree 11 := .close 22 0x32a832a7a387a296a783a753a952a352a29682735273925353413270a9509540a08480735471437150717031
private theorem box35034_14_gram63_checked : box35034_14_gram63.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram63_run (by decide +kernel)

def box35034_14_gram61 : Tree 11 := .split 13 0xa475a175a781a052a78585735273534140314371327043757031 1 7 (-65054350993799) box35034_14_gram62 box35034_14_gram63
private theorem box35034_14_gram61_checked : box35034_14_gram61.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram60_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram61_run box35034_14_gram61_left_eq box35034_14_gram61_right_eq box35034_14_gram62_checked box35034_14_gram63_checked

private def box35034_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram60_right.bind (run row35034Orientation.signs 4 0xa78585718173a753))).map Grid.toRows)
private def box35034_14_gram64_run0 : Option (Grid 11) := box35034_14_gram64_run0Rows.map Grid.ofRows
private theorem box35034_14_gram64_run0_eq : (box35034_14_gram60_right.bind (run row35034Orientation.signs 4 0xa78585718173a753)) = box35034_14_gram64_run0 := by decide +kernel

private theorem box35034_14_gram64_run : box35034_14_gram60_right.bind (run row35034Orientation.signs 4 0xa78585718173a753) = box35034_14_gram64_run0 :=
  box35034_14_gram64_run0_eq

private def box35034_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram64_run0 0 0 1 7 (-65054350993799) false).map Grid.toRows)
private def box35034_14_gram64_left : Option (Grid 11) := box35034_14_gram64_leftRows.map Grid.ofRows
private theorem box35034_14_gram64_left_eq : splitChild? row35034Orientation.signs box35034_14_gram64_run0 0 0 1 7 (-65054350993799) false = box35034_14_gram64_left := by decide +kernel

private def box35034_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram64_run0 0 0 1 7 (-65054350993799) true).map Grid.toRows)
private def box35034_14_gram64_right : Option (Grid 11) := box35034_14_gram64_rightRows.map Grid.ofRows
private theorem box35034_14_gram64_right_eq : splitChild? row35034Orientation.signs box35034_14_gram64_run0 0 0 1 7 (-65054350993799) true = box35034_14_gram64_right := by decide +kernel

private def box35034_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram64_left.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a78585738273534140313270a08780735471437150717031))).map Grid.toRows)
private def box35034_14_gram65_run0 : Option (Grid 11) := box35034_14_gram65_run0Rows.map Grid.ofRows
private theorem box35034_14_gram65_run0_eq : (box35034_14_gram64_left.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a78585738273534140313270a08780735471437150717031)) = box35034_14_gram65_run0 := by decide +kernel

private def box35034_14_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram65_run0.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a785857382735341))).map Grid.toRows)
private def box35034_14_gram65_run8 : Option (Grid 11) := box35034_14_gram65_run8Rows.map Grid.ofRows
private theorem box35034_14_gram65_run8_eq : (box35034_14_gram65_run0.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a785857382735341)) = box35034_14_gram65_run8 := by decide +kernel

private def box35034_14_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram65_run8.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781))).map Grid.toRows)
private def box35034_14_gram65_run16 : Option (Grid 11) := box35034_14_gram65_run16Rows.map Grid.ofRows
private theorem box35034_14_gram65_run16_eq : (box35034_14_gram65_run8.bind (run row35034Orientation.signs 8 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781)) = box35034_14_gram65_run16 := by decide +kernel

private def box35034_14_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram65_run16.bind (run row35034Orientation.signs 5 0x85a2a296a983a352a296))).map Grid.toRows)
private def box35034_14_gram65_run24 : Option (Grid 11) := box35034_14_gram65_run24Rows.map Grid.ofRows
private theorem box35034_14_gram65_run24_eq : (box35034_14_gram65_run16.bind (run row35034Orientation.signs 5 0x85a2a296a983a352a296)) = box35034_14_gram65_run24 := by decide +kernel

private theorem box35034_14_gram65_run : box35034_14_gram64_left.bind (run row35034Orientation.signs 29 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a78585738273534140313270a08780735471437150717031) = box35034_14_gram65_run24 :=
  run_from_eq row35034Orientation.signs 8 21 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a78585738273534140313270a08780735471437150717031 box35034_14_gram65_run0_eq (run_from_eq row35034Orientation.signs 8 13 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a785857382735341 box35034_14_gram65_run8_eq (run_from_eq row35034Orientation.signs 8 5 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781 box35034_14_gram65_run16_eq (box35034_14_gram65_run24_eq)))

def box35034_14_gram65 : Tree 11 := .close 29 0x85a2a296a983a352a296a983a352a296a940a475a0849253a781a475a17598409540a78585738273534140313270a08780735471437150717031
private theorem box35034_14_gram65_checked : box35034_14_gram65.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram65_run (by decide +kernel)

private def box35034_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram64_right.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785a4758173807385715471437150717031))).map Grid.toRows)
private def box35034_14_gram66_run0 : Option (Grid 11) := box35034_14_gram66_run0Rows.map Grid.ofRows
private theorem box35034_14_gram66_run0_eq : (box35034_14_gram64_right.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785a4758173807385715471437150717031)) = box35034_14_gram66_run0 := by decide +kernel

private def box35034_14_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram66_run0.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785))).map Grid.toRows)
private def box35034_14_gram66_run8 : Option (Grid 11) := box35034_14_gram66_run8Rows.map Grid.ofRows
private theorem box35034_14_gram66_run8_eq : (box35034_14_gram66_run0.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785)) = box35034_14_gram66_run8 := by decide +kernel

private def box35034_14_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram66_run8.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475))).map Grid.toRows)
private def box35034_14_gram66_run16 : Option (Grid 11) := box35034_14_gram66_run16Rows.map Grid.ofRows
private theorem box35034_14_gram66_run16_eq : (box35034_14_gram66_run8.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475)) = box35034_14_gram66_run16 := by decide +kernel

private def box35034_14_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram66_run16.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352))).map Grid.toRows)
private def box35034_14_gram66_run24 : Option (Grid 11) := box35034_14_gram66_run24Rows.map Grid.ofRows
private theorem box35034_14_gram66_run24_eq : (box35034_14_gram66_run16.bind (run row35034Orientation.signs 8 0x32a832a7a3873287a29682a5a983a783a753a352)) = box35034_14_gram66_run24 := by decide +kernel

private def box35034_14_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram66_run24.bind (run row35034Orientation.signs 2 0x32a832a7))).map Grid.toRows)
private def box35034_14_gram66_run32 : Option (Grid 11) := box35034_14_gram66_run32Rows.map Grid.ofRows
private theorem box35034_14_gram66_run32_eq : (box35034_14_gram66_run24.bind (run row35034Orientation.signs 2 0x32a832a7)) = box35034_14_gram66_run32 := by decide +kernel

private theorem box35034_14_gram66_run : box35034_14_gram64_right.bind (run row35034Orientation.signs 34 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785a4758173807385715471437150717031) = box35034_14_gram66_run32 :=
  run_from_eq row35034Orientation.signs 8 26 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785a4758173807385715471437150717031 box35034_14_gram66_run0_eq (run_from_eq row35034Orientation.signs 8 18 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785 box35034_14_gram66_run8_eq (run_from_eq row35034Orientation.signs 8 10 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475 box35034_14_gram66_run16_eq (run_from_eq row35034Orientation.signs 8 2 0x32a832a7a3873287a29682a5a983a783a753a352 box35034_14_gram66_run24_eq (box35034_14_gram66_run32_eq))))

def box35034_14_gram66 : Tree 11 := .close 34 0x32a832a7a3873287a29682a5a983a783a753a352a296a3759253a94098409540a785a475a08482738571534140313270a087a785a4758173807385715471437150717031
private theorem box35034_14_gram66_checked : box35034_14_gram66.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram66_run (by decide +kernel)

def box35034_14_gram64 : Tree 11 := .split 4 0xa78585718173a753 1 7 (-65054350993799) box35034_14_gram65 box35034_14_gram66
private theorem box35034_14_gram64_checked : box35034_14_gram64.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram60_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram64_run box35034_14_gram64_left_eq box35034_14_gram64_right_eq box35034_14_gram65_checked box35034_14_gram66_checked

def box35034_14_gram60 : Tree 11 := .split 1 0x5471 3 7 (77382656350752) box35034_14_gram61 box35034_14_gram64
private theorem box35034_14_gram60_checked : box35034_14_gram60.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram48_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram60_run box35034_14_gram60_left_eq box35034_14_gram60_right_eq box35034_14_gram61_checked box35034_14_gram64_checked

def box35034_14_gram48 : Tree 11 := .split 0 0x0 1 7 (-77382656350752) box35034_14_gram49 box35034_14_gram60
private theorem box35034_14_gram48_checked : box35034_14_gram48.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram34_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram48_run box35034_14_gram48_left_eq box35034_14_gram48_right_eq box35034_14_gram49_checked box35034_14_gram60_checked

def box35034_14_gram34 : Tree 11 := .split 1 0x8541 3 7 (52726045636846) box35034_14_gram35 box35034_14_gram48
private theorem box35034_14_gram34_checked : box35034_14_gram34.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram34_run box35034_14_gram34_left_eq box35034_14_gram34_right_eq box35034_14_gram35_checked box35034_14_gram48_checked

private def box35034_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram33_right.bind (run row35034Orientation.signs 8 0xa4757154a78154717154547171545471a17571545471a78543757154857154717154547171545471854171545471))).map Grid.toRows)
private def box35034_14_gram67_run0 : Option (Grid 11) := box35034_14_gram67_run0Rows.map Grid.ofRows
private theorem box35034_14_gram67_run0_eq : (box35034_14_gram33_right.bind (run row35034Orientation.signs 8 0xa4757154a78154717154547171545471a17571545471a78543757154857154717154547171545471854171545471)) = box35034_14_gram67_run0 := by decide +kernel

private def box35034_14_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram67_run0.bind (run row35034Orientation.signs 8 0xa4757154a78154717154547171545471a17571545471a785437571548571))).map Grid.toRows)
private def box35034_14_gram67_run8 : Option (Grid 11) := box35034_14_gram67_run8Rows.map Grid.ofRows
private theorem box35034_14_gram67_run8_eq : (box35034_14_gram67_run0.bind (run row35034Orientation.signs 8 0xa4757154a78154717154547171545471a17571545471a785437571548571)) = box35034_14_gram67_run8 := by decide +kernel

private def box35034_14_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram67_run8.bind (run row35034Orientation.signs 7 0xa4757154a7815471715454717154))).map Grid.toRows)
private def box35034_14_gram67_run16 : Option (Grid 11) := box35034_14_gram67_run16Rows.map Grid.ofRows
private theorem box35034_14_gram67_run16_eq : (box35034_14_gram67_run8.bind (run row35034Orientation.signs 7 0xa4757154a7815471715454717154)) = box35034_14_gram67_run16 := by decide +kernel

private theorem box35034_14_gram67_run : box35034_14_gram33_right.bind (run row35034Orientation.signs 23 0xa4757154a78154717154547171545471a17571545471a78543757154857154717154547171545471854171545471) = box35034_14_gram67_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0xa4757154a78154717154547171545471a17571545471a78543757154857154717154547171545471854171545471 box35034_14_gram67_run0_eq (run_from_eq row35034Orientation.signs 8 7 0xa4757154a78154717154547171545471a17571545471a785437571548571 box35034_14_gram67_run8_eq (box35034_14_gram67_run16_eq))

private def box35034_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram67_run16 0 0 3 7 (52726045636846) false).map Grid.toRows)
private def box35034_14_gram67_left : Option (Grid 11) := box35034_14_gram67_leftRows.map Grid.ofRows
private theorem box35034_14_gram67_left_eq : splitChild? row35034Orientation.signs box35034_14_gram67_run16 0 0 3 7 (52726045636846) false = box35034_14_gram67_left := by decide +kernel

private def box35034_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram67_run16 0 0 3 7 (52726045636846) true).map Grid.toRows)
private def box35034_14_gram67_right : Option (Grid 11) := box35034_14_gram67_rightRows.map Grid.ofRows
private theorem box35034_14_gram67_right_eq : splitChild? row35034Orientation.signs box35034_14_gram67_run16 0 0 3 7 (52726045636846) true = box35034_14_gram67_right := by decide +kernel

private def box35034_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram67_left.bind (run row35034Orientation.signs 8 0xa382a3528271534121303210a2965273217392534371a9503250954050874375a0848073a0517031))).map Grid.toRows)
private def box35034_14_gram68_run0 : Option (Grid 11) := box35034_14_gram68_run0Rows.map Grid.ofRows
private theorem box35034_14_gram68_run0_eq : (box35034_14_gram67_left.bind (run row35034Orientation.signs 8 0xa382a3528271534121303210a2965273217392534371a9503250954050874375a0848073a0517031)) = box35034_14_gram68_run0 := by decide +kernel

private def box35034_14_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram68_run0.bind (run row35034Orientation.signs 8 0xa382a3528271534121303210a2965273217392534371a950))).map Grid.toRows)
private def box35034_14_gram68_run8 : Option (Grid 11) := box35034_14_gram68_run8Rows.map Grid.ofRows
private theorem box35034_14_gram68_run8_eq : (box35034_14_gram68_run0.bind (run row35034Orientation.signs 8 0xa382a3528271534121303210a2965273217392534371a950)) = box35034_14_gram68_run8 := by decide +kernel

private def box35034_14_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram68_run8.bind (run row35034Orientation.signs 4 0xa382a35282715341))).map Grid.toRows)
private def box35034_14_gram68_run16 : Option (Grid 11) := box35034_14_gram68_run16Rows.map Grid.ofRows
private theorem box35034_14_gram68_run16_eq : (box35034_14_gram68_run8.bind (run row35034Orientation.signs 4 0xa382a35282715341)) = box35034_14_gram68_run16 := by decide +kernel

private theorem box35034_14_gram68_run : box35034_14_gram67_left.bind (run row35034Orientation.signs 20 0xa382a3528271534121303210a2965273217392534371a9503250954050874375a0848073a0517031) = box35034_14_gram68_run16 :=
  run_from_eq row35034Orientation.signs 8 12 0xa382a3528271534121303210a2965273217392534371a9503250954050874375a0848073a0517031 box35034_14_gram68_run0_eq (run_from_eq row35034Orientation.signs 8 4 0xa382a3528271534121303210a2965273217392534371a950 box35034_14_gram68_run8_eq (box35034_14_gram68_run16_eq))

def box35034_14_gram68 : Tree 11 := .close 20 0xa382a3528271534121303210a2965273217392534371a9503250954050874375a0848073a0517031
private theorem box35034_14_gram68_checked : box35034_14_gram68.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram68_run (by decide +kernel)

private def box35034_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram67_right.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a051534140319540a785715485715471437150717031))).map Grid.toRows)
private def box35034_14_gram69_run0 : Option (Grid 11) := box35034_14_gram69_run0Rows.map Grid.ofRows
private theorem box35034_14_gram69_run0_eq : (box35034_14_gram67_right.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a051534140319540a785715485715471437150717031)) = box35034_14_gram69_run0 := by decide +kernel

private def box35034_14_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run0.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a05153414031))).map Grid.toRows)
private def box35034_14_gram69_run8 : Option (Grid 11) := box35034_14_gram69_run8Rows.map Grid.ofRows
private theorem box35034_14_gram69_run8_eq : (box35034_14_gram69_run0.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a05153414031)) = box35034_14_gram69_run8 := by decide +kernel

private def box35034_14_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run8.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a1757154))).map Grid.toRows)
private def box35034_14_gram69_run16 : Option (Grid 11) := box35034_14_gram69_run16Rows.map Grid.ofRows
private theorem box35034_14_gram69_run16_eq : (box35034_14_gram69_run8.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a1757154)) = box35034_14_gram69_run16 := by decide +kernel

private def box35034_14_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run16.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a781))).map Grid.toRows)
private def box35034_14_gram69_run24 : Option (Grid 11) := box35034_14_gram69_run24Rows.map Grid.ofRows
private theorem box35034_14_gram69_run24_eq : (box35034_14_gram69_run16.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a781)) = box35034_14_gram69_run24 := by decide +kernel

private def box35034_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run24.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a940))).map Grid.toRows)
private def box35034_14_gram69_run32 : Option (Grid 11) := box35034_14_gram69_run32Rows.map Grid.ofRows
private theorem box35034_14_gram69_run32_eq : (box35034_14_gram69_run24.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a940)) = box35034_14_gram69_run32 := by decide +kernel

private def box35034_14_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run32.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296))).map Grid.toRows)
private def box35034_14_gram69_run40 : Option (Grid 11) := box35034_14_gram69_run40Rows.map Grid.ofRows
private theorem box35034_14_gram69_run40_eq : (box35034_14_gram69_run32.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296)) = box35034_14_gram69_run40 := by decide +kernel

private def box35034_14_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run40.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a296))).map Grid.toRows)
private def box35034_14_gram69_run48 : Option (Grid 11) := box35034_14_gram69_run48Rows.map Grid.ofRows
private theorem box35034_14_gram69_run48_eq : (box35034_14_gram69_run40.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a296)) = box35034_14_gram69_run48 := by decide +kernel

private def box35034_14_gram69_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run48.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052))).map Grid.toRows)
private def box35034_14_gram69_run56 : Option (Grid 11) := box35034_14_gram69_run56Rows.map Grid.ofRows
private theorem box35034_14_gram69_run56_eq : (box35034_14_gram69_run48.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052)) = box35034_14_gram69_run56 := by decide +kernel

private def box35034_14_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run56.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296))).map Grid.toRows)
private def box35034_14_gram69_run64 : Option (Grid 11) := box35034_14_gram69_run64Rows.map Grid.ofRows
private theorem box35034_14_gram69_run64_eq : (box35034_14_gram69_run56.bind (run row35034Orientation.signs 8 0xa182a152827121303210528732872187a29682a5a983a352a296)) = box35034_14_gram69_run64 := by decide +kernel

private def box35034_14_gram69_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram69_run64.bind (run row35034Orientation.signs 5 0xa182a152827121303210))).map Grid.toRows)
private def box35034_14_gram69_run72 : Option (Grid 11) := box35034_14_gram69_run72Rows.map Grid.ofRows
private theorem box35034_14_gram69_run72_eq : (box35034_14_gram69_run64.bind (run row35034Orientation.signs 5 0xa182a152827121303210)) = box35034_14_gram69_run72 := by decide +kernel

private theorem box35034_14_gram69_run : box35034_14_gram67_right.bind (run row35034Orientation.signs 77 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a051534140319540a785715485715471437150717031) = box35034_14_gram69_run72 :=
  run_from_eq row35034Orientation.signs 8 69 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a051534140319540a785715485715471437150717031 box35034_14_gram69_run0_eq (run_from_eq row35034Orientation.signs 8 61 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a05153414031 box35034_14_gram69_run8_eq (run_from_eq row35034Orientation.signs 8 53 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a1757154 box35034_14_gram69_run16_eq (run_from_eq row35034Orientation.signs 8 45 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a781 box35034_14_gram69_run24_eq (run_from_eq row35034Orientation.signs 8 37 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a940 box35034_14_gram69_run32_eq (run_from_eq row35034Orientation.signs 8 29 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296 box35034_14_gram69_run40_eq (run_from_eq row35034Orientation.signs 8 21 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a296 box35034_14_gram69_run48_eq (run_from_eq row35034Orientation.signs 8 13 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052 box35034_14_gram69_run56_eq (run_from_eq row35034Orientation.signs 8 5 0xa182a152827121303210528732872187a29682a5a983a352a296 box35034_14_gram69_run64_eq (box35034_14_gram69_run72_eq)))))))))

def box35034_14_gram69 : Tree 11 := .close 77 0xa182a152827121303210528732872187a29682a5a983a352a296a952a94098409540a29692539053a052a9409540a2969053a052a9409540a29692539053a0528271a94095402130a296a475a08492539053a781a0513250a9409540a785a475a175a08480739053a78185715071703140319540a785a175715490538571847154714371a051534140319540a785715485715471437150717031
private theorem box35034_14_gram69_checked : box35034_14_gram69.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram69_run (by decide +kernel)

def box35034_14_gram67 : Tree 11 := .split 23 0xa4757154a78154717154547171545471a17571545471a78543757154857154717154547171545471854171545471 3 7 (52726045636846) box35034_14_gram68 box35034_14_gram69
private theorem box35034_14_gram67_checked : box35034_14_gram67.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram67_run box35034_14_gram67_left_eq box35034_14_gram67_right_eq box35034_14_gram68_checked box35034_14_gram69_checked

def box35034_14_gram33 : Tree 11 := .split 0 0x0 1 7 (-52726045636846) box35034_14_gram34 box35034_14_gram67
private theorem box35034_14_gram33_checked : box35034_14_gram33.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram33_run box35034_14_gram33_left_eq box35034_14_gram33_right_eq box35034_14_gram34_checked box35034_14_gram67_checked

private def box35034_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram32_right.bind (run row35034Orientation.signs 1 0xa753))).map Grid.toRows)
private def box35034_14_gram70_run0 : Option (Grid 11) := box35034_14_gram70_run0Rows.map Grid.ofRows
private theorem box35034_14_gram70_run0_eq : (box35034_14_gram32_right.bind (run row35034Orientation.signs 1 0xa753)) = box35034_14_gram70_run0 := by decide +kernel

private theorem box35034_14_gram70_run : box35034_14_gram32_right.bind (run row35034Orientation.signs 1 0xa753) = box35034_14_gram70_run0 :=
  box35034_14_gram70_run0_eq

private def box35034_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram70_run0 0 0 1 7 (-52726045636846) false).map Grid.toRows)
private def box35034_14_gram70_left : Option (Grid 11) := box35034_14_gram70_leftRows.map Grid.ofRows
private theorem box35034_14_gram70_left_eq : splitChild? row35034Orientation.signs box35034_14_gram70_run0 0 0 1 7 (-52726045636846) false = box35034_14_gram70_left := by decide +kernel

private def box35034_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram70_run0 0 0 1 7 (-52726045636846) true).map Grid.toRows)
private def box35034_14_gram70_right : Option (Grid 11) := box35034_14_gram70_rightRows.map Grid.ofRows
private theorem box35034_14_gram70_right_eq : splitChild? row35034Orientation.signs box35034_14_gram70_run0 0 0 1 7 (-52726045636846) true = box35034_14_gram70_right := by decide +kernel

private def box35034_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram70_left.bind (run row35034Orientation.signs 4 0x3210854121303271))).map Grid.toRows)
private def box35034_14_gram71_run0 : Option (Grid 11) := box35034_14_gram71_run0Rows.map Grid.ofRows
private theorem box35034_14_gram71_run0_eq : (box35034_14_gram70_left.bind (run row35034Orientation.signs 4 0x3210854121303271)) = box35034_14_gram71_run0 := by decide +kernel

private theorem box35034_14_gram71_run : box35034_14_gram70_left.bind (run row35034Orientation.signs 4 0x3210854121303271) = box35034_14_gram71_run0 :=
  box35034_14_gram71_run0_eq

private def box35034_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram71_run0 0 0 3 7 (150312657126686) false).map Grid.toRows)
private def box35034_14_gram71_left : Option (Grid 11) := box35034_14_gram71_leftRows.map Grid.ofRows
private theorem box35034_14_gram71_left_eq : splitChild? row35034Orientation.signs box35034_14_gram71_run0 0 0 3 7 (150312657126686) false = box35034_14_gram71_left := by decide +kernel

private def box35034_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram71_run0 0 0 3 7 (150312657126686) true).map Grid.toRows)
private def box35034_14_gram71_right : Option (Grid 11) := box35034_14_gram71_rightRows.map Grid.ofRows
private theorem box35034_14_gram71_right_eq : splitChild? row35034Orientation.signs box35034_14_gram71_run0 0 0 3 7 (150312657126686) true = box35034_14_gram71_right := by decide +kernel

private theorem box35034_14_gram72_run : box35034_14_gram71_left.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram71_left :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram71_left

private def box35034_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram71_left 0 0 1 7 (-77382656350752) false).map Grid.toRows)
private def box35034_14_gram72_left : Option (Grid 11) := box35034_14_gram72_leftRows.map Grid.ofRows
private theorem box35034_14_gram72_left_eq : splitChild? row35034Orientation.signs box35034_14_gram71_left 0 0 1 7 (-77382656350752) false = box35034_14_gram72_left := by decide +kernel

private def box35034_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram71_left 0 0 1 7 (-77382656350752) true).map Grid.toRows)
private def box35034_14_gram72_right : Option (Grid 11) := box35034_14_gram72_rightRows.map Grid.ofRows
private theorem box35034_14_gram72_right_eq : splitChild? row35034Orientation.signs box35034_14_gram71_left 0 0 1 7 (-77382656350752) true = box35034_14_gram72_right := by decide +kernel

private def box35034_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram72_left.bind (run row35034Orientation.signs 8 0x53215021321021303210703221303210213032108273807321305471827132717031))).map Grid.toRows)
private def box35034_14_gram73_run0 : Option (Grid 11) := box35034_14_gram73_run0Rows.map Grid.ofRows
private theorem box35034_14_gram73_run0_eq : (box35034_14_gram72_left.bind (run row35034Orientation.signs 8 0x53215021321021303210703221303210213032108273807321305471827132717031)) = box35034_14_gram73_run0 := by decide +kernel

private def box35034_14_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram73_run0.bind (run row35034Orientation.signs 8 0x532150213210213032107032213032102130))).map Grid.toRows)
private def box35034_14_gram73_run8 : Option (Grid 11) := box35034_14_gram73_run8Rows.map Grid.ofRows
private theorem box35034_14_gram73_run8_eq : (box35034_14_gram73_run0.bind (run row35034Orientation.signs 8 0x532150213210213032107032213032102130)) = box35034_14_gram73_run8 := by decide +kernel

private def box35034_14_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram73_run8.bind (run row35034Orientation.signs 1 0x5321))).map Grid.toRows)
private def box35034_14_gram73_run16 : Option (Grid 11) := box35034_14_gram73_run16Rows.map Grid.ofRows
private theorem box35034_14_gram73_run16_eq : (box35034_14_gram73_run8.bind (run row35034Orientation.signs 1 0x5321)) = box35034_14_gram73_run16 := by decide +kernel

private theorem box35034_14_gram73_run : box35034_14_gram72_left.bind (run row35034Orientation.signs 17 0x53215021321021303210703221303210213032108273807321305471827132717031) = box35034_14_gram73_run16 :=
  run_from_eq row35034Orientation.signs 8 9 0x53215021321021303210703221303210213032108273807321305471827132717031 box35034_14_gram73_run0_eq (run_from_eq row35034Orientation.signs 8 1 0x532150213210213032107032213032102130 box35034_14_gram73_run8_eq (box35034_14_gram73_run16_eq))

private def box35034_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram73_run16 0 0 3 7 (123978042726417) false).map Grid.toRows)
private def box35034_14_gram73_left : Option (Grid 11) := box35034_14_gram73_leftRows.map Grid.ofRows
private theorem box35034_14_gram73_left_eq : splitChild? row35034Orientation.signs box35034_14_gram73_run16 0 0 3 7 (123978042726417) false = box35034_14_gram73_left := by decide +kernel

private def box35034_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram73_run16 0 0 3 7 (123978042726417) true).map Grid.toRows)
private def box35034_14_gram73_right : Option (Grid 11) := box35034_14_gram73_rightRows.map Grid.ofRows
private theorem box35034_14_gram73_right_eq : splitChild? row35034Orientation.signs box35034_14_gram73_run16 0 0 3 7 (123978042726417) true = box35034_14_gram73_right := by decide +kernel

private def box35034_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram73_left.bind (run row35034Orientation.signs 8 0x612060977692974097539253408181329573827391736173807370319540))).map Grid.toRows)
private def box35034_14_gram74_run0 : Option (Grid 11) := box35034_14_gram74_run0Rows.map Grid.ofRows
private theorem box35034_14_gram74_run0_eq : (box35034_14_gram73_left.bind (run row35034Orientation.signs 8 0x612060977692974097539253408181329573827391736173807370319540)) = box35034_14_gram74_run0 := by decide +kernel

private def box35034_14_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram74_run0.bind (run row35034Orientation.signs 7 0x6120609776929740975392534081))).map Grid.toRows)
private def box35034_14_gram74_run8 : Option (Grid 11) := box35034_14_gram74_run8Rows.map Grid.ofRows
private theorem box35034_14_gram74_run8_eq : (box35034_14_gram74_run0.bind (run row35034Orientation.signs 7 0x6120609776929740975392534081)) = box35034_14_gram74_run8 := by decide +kernel

private theorem box35034_14_gram74_run : box35034_14_gram73_left.bind (run row35034Orientation.signs 15 0x612060977692974097539253408181329573827391736173807370319540) = box35034_14_gram74_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0x612060977692974097539253408181329573827391736173807370319540 box35034_14_gram74_run0_eq (box35034_14_gram74_run8_eq)

private def box35034_14_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram74_run8 0 0 1 7 (-89710961707705) false).map Grid.toRows)
private def box35034_14_gram74_left : Option (Grid 11) := box35034_14_gram74_leftRows.map Grid.ofRows
private theorem box35034_14_gram74_left_eq : splitChild? row35034Orientation.signs box35034_14_gram74_run8 0 0 1 7 (-89710961707705) false = box35034_14_gram74_left := by decide +kernel

private def box35034_14_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram74_run8 0 0 1 7 (-89710961707705) true).map Grid.toRows)
private def box35034_14_gram74_right : Option (Grid 11) := box35034_14_gram74_rightRows.map Grid.ofRows
private theorem box35034_14_gram74_right_eq : splitChild? row35034Orientation.signs box35034_14_gram74_run8 0 0 1 7 (-89710961707705) true = box35034_14_gram74_right := by decide +kernel

private def box35034_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram74_left.bind (run row35034Orientation.signs 8 0xa296a9759253a281a9715271974095402130a785a17582738571547132717031))).map Grid.toRows)
private def box35034_14_gram75_run0 : Option (Grid 11) := box35034_14_gram75_run0Rows.map Grid.ofRows
private theorem box35034_14_gram75_run0_eq : (box35034_14_gram74_left.bind (run row35034Orientation.signs 8 0xa296a9759253a281a9715271974095402130a785a17582738571547132717031)) = box35034_14_gram75_run0 := by decide +kernel

private def box35034_14_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram75_run0.bind (run row35034Orientation.signs 8 0xa296a9759253a281a971527197409540))).map Grid.toRows)
private def box35034_14_gram75_run8 : Option (Grid 11) := box35034_14_gram75_run8Rows.map Grid.ofRows
private theorem box35034_14_gram75_run8_eq : (box35034_14_gram75_run0.bind (run row35034Orientation.signs 8 0xa296a9759253a281a971527197409540)) = box35034_14_gram75_run8 := by decide +kernel

private theorem box35034_14_gram75_run : box35034_14_gram74_left.bind (run row35034Orientation.signs 16 0xa296a9759253a281a9715271974095402130a785a17582738571547132717031) = box35034_14_gram75_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0xa296a9759253a281a9715271974095402130a785a17582738571547132717031 box35034_14_gram75_run0_eq (box35034_14_gram75_run8_eq)

def box35034_14_gram75 : Tree 11 := .close 16 0xa296a9759253a281a9715271974095402130a785a17582738571547132717031
private theorem box35034_14_gram75_checked : box35034_14_gram75.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram74_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram75_run (by decide +kernel)

private def box35034_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram74_right.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a86197862176219740619740517621532197406197504385715471437152717031))).map Grid.toRows)
private def box35034_14_gram76_run0 : Option (Grid 11) := box35034_14_gram76_run0Rows.map Grid.ofRows
private theorem box35034_14_gram76_run0_eq : (box35034_14_gram74_right.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a86197862176219740619740517621532197406197504385715471437152717031)) = box35034_14_gram76_run0 := by decide +kernel

private def box35034_14_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram76_run0.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a861978621762197406197405176215321))).map Grid.toRows)
private def box35034_14_gram76_run8 : Option (Grid 11) := box35034_14_gram76_run8Rows.map Grid.ofRows
private theorem box35034_14_gram76_run8_eq : (box35034_14_gram76_run0.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a861978621762197406197405176215321)) = box35034_14_gram76_run8 := by decide +kernel

private def box35034_14_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram76_run8.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a8))).map Grid.toRows)
private def box35034_14_gram76_run16 : Option (Grid 11) := box35034_14_gram76_run16Rows.map Grid.ofRows
private theorem box35034_14_gram76_run16_eq : (box35034_14_gram76_run8.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a8)) = box35034_14_gram76_run16 := by decide +kernel

private def box35034_14_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram76_run16.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8))).map Grid.toRows)
private def box35034_14_gram76_run24 : Option (Grid 11) := box35034_14_gram76_run24Rows.map Grid.ofRows
private theorem box35034_14_gram76_run24_eq : (box35034_14_gram76_run16.bind (run row35034Orientation.signs 8 0x65939563635265a885a686a56532862165a8)) = box35034_14_gram76_run24 := by decide +kernel

private def box35034_14_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram76_run24.bind (run row35034Orientation.signs 1 0x6593))).map Grid.toRows)
private def box35034_14_gram76_run32 : Option (Grid 11) := box35034_14_gram76_run32Rows.map Grid.ofRows
private theorem box35034_14_gram76_run32_eq : (box35034_14_gram76_run24.bind (run row35034Orientation.signs 1 0x6593)) = box35034_14_gram76_run32 := by decide +kernel

private theorem box35034_14_gram76_run : box35034_14_gram74_right.bind (run row35034Orientation.signs 33 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a86197862176219740619740517621532197406197504385715471437152717031) = box35034_14_gram76_run32 :=
  run_from_eq row35034Orientation.signs 8 25 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a86197862176219740619740517621532197406197504385715471437152717031 box35034_14_gram76_run0_eq (run_from_eq row35034Orientation.signs 8 17 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a861978621762197406197405176215321 box35034_14_gram76_run8_eq (run_from_eq row35034Orientation.signs 8 9 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a8 box35034_14_gram76_run16_eq (run_from_eq row35034Orientation.signs 8 1 0x65939563635265a885a686a56532862165a8 box35034_14_gram76_run24_eq (box35034_14_gram76_run32_eq))))

def box35034_14_gram76 : Tree 11 := .close 33 0x65939563635265a885a686a56532862165a8619763956352615286217621954065a86197862176219740619740517621532197406197504385715471437152717031
private theorem box35034_14_gram76_checked : box35034_14_gram76.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram74_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram76_run (by decide +kernel)

def box35034_14_gram74 : Tree 11 := .split 15 0x612060977692974097539253408181329573827391736173807370319540 1 7 (-89710961707705) box35034_14_gram75 box35034_14_gram76
private theorem box35034_14_gram74_checked : box35034_14_gram74.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram73_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram74_run box35034_14_gram74_left_eq box35034_14_gram74_right_eq box35034_14_gram75_checked box35034_14_gram76_checked

private def box35034_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram73_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397538132327198409540))).map Grid.toRows)
private def box35034_14_gram77_run0 : Option (Grid 11) := box35034_14_gram77_run0Rows.map Grid.ofRows
private theorem box35034_14_gram77_run0_eq : (box35034_14_gram73_right.bind (run row35034Orientation.signs 8 0x21a8a296a975a175928395738273a75397538132327198409540)) = box35034_14_gram77_run0 := by decide +kernel

private def box35034_14_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram77_run0.bind (run row35034Orientation.signs 5 0x21a8a296a975a1759283))).map Grid.toRows)
private def box35034_14_gram77_run8 : Option (Grid 11) := box35034_14_gram77_run8Rows.map Grid.ofRows
private theorem box35034_14_gram77_run8_eq : (box35034_14_gram77_run0.bind (run row35034Orientation.signs 5 0x21a8a296a975a1759283)) = box35034_14_gram77_run8 := by decide +kernel

private theorem box35034_14_gram77_run : box35034_14_gram73_right.bind (run row35034Orientation.signs 13 0x21a8a296a975a175928395738273a75397538132327198409540) = box35034_14_gram77_run8 :=
  run_from_eq row35034Orientation.signs 8 5 0x21a8a296a975a175928395738273a75397538132327198409540 box35034_14_gram77_run0_eq (box35034_14_gram77_run8_eq)

def box35034_14_gram77 : Tree 11 := .close 13 0x21a8a296a975a175928395738273a75397538132327198409540
private theorem box35034_14_gram77_checked : box35034_14_gram77.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram77_run (by decide +kernel)

def box35034_14_gram73 : Tree 11 := .split 17 0x53215021321021303210703221303210213032108273807321305471827132717031 3 7 (123978042726417) box35034_14_gram74 box35034_14_gram77
private theorem box35034_14_gram73_checked : box35034_14_gram73.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram72_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram73_run box35034_14_gram73_left_eq box35034_14_gram73_right_eq box35034_14_gram74_checked box35034_14_gram77_checked

private theorem box35034_14_gram78_run : box35034_14_gram72_right.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram72_right :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram72_right

private def box35034_14_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram72_right 0 0 3 7 (126175962095672) false).map Grid.toRows)
private def box35034_14_gram78_left : Option (Grid 11) := box35034_14_gram78_leftRows.map Grid.ofRows
private theorem box35034_14_gram78_left_eq : splitChild? row35034Orientation.signs box35034_14_gram72_right 0 0 3 7 (126175962095672) false = box35034_14_gram78_left := by decide +kernel

private def box35034_14_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram72_right 0 0 3 7 (126175962095672) true).map Grid.toRows)
private def box35034_14_gram78_right : Option (Grid 11) := box35034_14_gram78_rightRows.map Grid.ofRows
private theorem box35034_14_gram78_right_eq : splitChild? row35034Orientation.signs box35034_14_gram72_right 0 0 3 7 (126175962095672) true = box35034_14_gram78_right := by decide +kernel

private theorem box35034_14_gram79_run : box35034_14_gram78_left.bind (run row35034Orientation.signs 0 0x0) = box35034_14_gram78_left :=
  run_from_zero row35034Orientation.signs 0 box35034_14_gram78_left

private def box35034_14_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram78_left 0 0 1 7 (-65054350993799) false).map Grid.toRows)
private def box35034_14_gram79_left : Option (Grid 11) := box35034_14_gram79_leftRows.map Grid.ofRows
private theorem box35034_14_gram79_left_eq : splitChild? row35034Orientation.signs box35034_14_gram78_left 0 0 1 7 (-65054350993799) false = box35034_14_gram79_left := by decide +kernel

private def box35034_14_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram78_left 0 0 1 7 (-65054350993799) true).map Grid.toRows)
private def box35034_14_gram79_right : Option (Grid 11) := box35034_14_gram79_rightRows.map Grid.ofRows
private theorem box35034_14_gram79_right_eq : splitChild? row35034Orientation.signs box35034_14_gram78_left 0 0 1 7 (-65054350993799) true = box35034_14_gram79_right := by decide +kernel

private def box35034_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram79_left.bind (run row35034Orientation.signs 8 0x32102130321021303210a475408150212130a785a08380738571547132717031))).map Grid.toRows)
private def box35034_14_gram80_run0 : Option (Grid 11) := box35034_14_gram80_run0Rows.map Grid.ofRows
private theorem box35034_14_gram80_run0_eq : (box35034_14_gram79_left.bind (run row35034Orientation.signs 8 0x32102130321021303210a475408150212130a785a08380738571547132717031)) = box35034_14_gram80_run0 := by decide +kernel

private def box35034_14_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram80_run0.bind (run row35034Orientation.signs 8 0x32102130321021303210a47540815021))).map Grid.toRows)
private def box35034_14_gram80_run8 : Option (Grid 11) := box35034_14_gram80_run8Rows.map Grid.ofRows
private theorem box35034_14_gram80_run8_eq : (box35034_14_gram80_run0.bind (run row35034Orientation.signs 8 0x32102130321021303210a47540815021)) = box35034_14_gram80_run8 := by decide +kernel

private theorem box35034_14_gram80_run : box35034_14_gram79_left.bind (run row35034Orientation.signs 16 0x32102130321021303210a475408150212130a785a08380738571547132717031) = box35034_14_gram80_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0x32102130321021303210a475408150212130a785a08380738571547132717031 box35034_14_gram80_run0_eq (box35034_14_gram80_run8_eq)

private def box35034_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram80_run8 0 0 3 7 (114107614580165) false).map Grid.toRows)
private def box35034_14_gram80_left : Option (Grid 11) := box35034_14_gram80_leftRows.map Grid.ofRows
private theorem box35034_14_gram80_left_eq : splitChild? row35034Orientation.signs box35034_14_gram80_run8 0 0 3 7 (114107614580165) false = box35034_14_gram80_left := by decide +kernel

private def box35034_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram80_run8 0 0 3 7 (114107614580165) true).map Grid.toRows)
private def box35034_14_gram80_right : Option (Grid 11) := box35034_14_gram80_rightRows.map Grid.ofRows
private theorem box35034_14_gram80_right_eq : splitChild? row35034Orientation.signs box35034_14_gram80_run8 0 0 3 7 (114107614580165) true = box35034_14_gram80_right := by decide +kernel

private def box35034_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram80_left.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a78595738573827381738073537143717031))).map Grid.toRows)
private def box35034_14_gram81_run0 : Option (Grid 11) := box35034_14_gram81_run0Rows.map Grid.ofRows
private theorem box35034_14_gram81_run0_eq : (box35034_14_gram80_left.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a78595738573827381738073537143717031)) = box35034_14_gram81_run0 := by decide +kernel

private def box35034_14_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram81_run0.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a785))).map Grid.toRows)
private def box35034_14_gram81_run8 : Option (Grid 11) := box35034_14_gram81_run8Rows.map Grid.ofRows
private theorem box35034_14_gram81_run8_eq : (box35034_14_gram81_run0.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a785)) = box35034_14_gram81_run8 := by decide +kernel

private def box35034_14_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram81_run8.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475))).map Grid.toRows)
private def box35034_14_gram81_run16 : Option (Grid 11) := box35034_14_gram81_run16Rows.map Grid.ofRows
private theorem box35034_14_gram81_run16_eq : (box35034_14_gram81_run8.bind (run row35034Orientation.signs 8 0xa182a152a281827152712180a296a1759253827152712180a9403210a475)) = box35034_14_gram81_run16 := by decide +kernel

private def box35034_14_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram81_run16.bind (run row35034Orientation.signs 7 0xa182a152a281827152712180a296))).map Grid.toRows)
private def box35034_14_gram81_run24 : Option (Grid 11) := box35034_14_gram81_run24Rows.map Grid.ofRows
private theorem box35034_14_gram81_run24_eq : (box35034_14_gram81_run16.bind (run row35034Orientation.signs 7 0xa182a152a281827152712180a296)) = box35034_14_gram81_run24 := by decide +kernel

private theorem box35034_14_gram81_run : box35034_14_gram80_left.bind (run row35034Orientation.signs 31 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a78595738573827381738073537143717031) = box35034_14_gram81_run24 :=
  run_from_eq row35034Orientation.signs 8 23 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a78595738573827381738073537143717031 box35034_14_gram81_run0_eq (run_from_eq row35034Orientation.signs 8 15 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a785 box35034_14_gram81_run8_eq (run_from_eq row35034Orientation.signs 8 7 0xa182a152a281827152712180a296a1759253827152712180a9403210a475 box35034_14_gram81_run16_eq (box35034_14_gram81_run24_eq)))

def box35034_14_gram81 : Tree 11 := .close 31 0xa182a152a281827152712180a296a1759253827152712180a9403210a475a084847182715341403121809540a78595738573827381738073537143717031
private theorem box35034_14_gram81_checked : box35034_14_gram81.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram80_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram81_run (by decide +kernel)

private def box35034_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram80_right.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a1759783925385715271403150212180984095409573827381738073a75350435371437132717031))).map Grid.toRows)
private def box35034_14_gram82_run0 : Option (Grid 11) := box35034_14_gram82_run0Rows.map Grid.ofRows
private theorem box35034_14_gram82_run0_eq : (box35034_14_gram80_right.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a1759783925385715271403150212180984095409573827381738073a75350435371437132717031)) = box35034_14_gram82_run0 := by decide +kernel

private def box35034_14_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram82_run0.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a17597839253857152714031502121809840954095738273))).map Grid.toRows)
private def box35034_14_gram82_run8 : Option (Grid 11) := box35034_14_gram82_run8Rows.map Grid.ofRows
private theorem box35034_14_gram82_run8_eq : (box35034_14_gram82_run0.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a17597839253857152714031502121809840954095738273)) = box35034_14_gram82_run8 := by decide +kernel

private def box35034_14_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram82_run8.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a175978392538571))).map Grid.toRows)
private def box35034_14_gram82_run16 : Option (Grid 11) := box35034_14_gram82_run16Rows.map Grid.ofRows
private theorem box35034_14_gram82_run16_eq : (box35034_14_gram82_run8.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a175978392538571)) = box35034_14_gram82_run16 := by decide +kernel

private def box35034_14_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram82_run16.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a28182715271532198409540))).map Grid.toRows)
private def box35034_14_gram82_run24 : Option (Grid 11) := box35034_14_gram82_run24Rows.map Grid.ofRows
private theorem box35034_14_gram82_run24_eq : (box35034_14_gram82_run16.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a28182715271532198409540)) = box35034_14_gram82_run24 := by decide +kernel

private def box35034_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram82_run24.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352))).map Grid.toRows)
private def box35034_14_gram82_run32 : Option (Grid 11) := box35034_14_gram82_run32Rows.map Grid.ofRows
private theorem box35034_14_gram82_run32_eq : (box35034_14_gram82_run24.bind (run row35034Orientation.signs 8 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352)) = box35034_14_gram82_run32 := by decide +kernel

private def box35034_14_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram82_run32.bind (run row35034Orientation.signs 7 0xa962a952a2815271218052a892a6))).map Grid.toRows)
private def box35034_14_gram82_run40 : Option (Grid 11) := box35034_14_gram82_run40Rows.map Grid.ofRows
private theorem box35034_14_gram82_run40_eq : (box35034_14_gram82_run32.bind (run row35034Orientation.signs 7 0xa962a952a2815271218052a892a6)) = box35034_14_gram82_run40 := by decide +kernel

private theorem box35034_14_gram82_run : box35034_14_gram80_right.bind (run row35034Orientation.signs 47 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a1759783925385715271403150212180984095409573827381738073a75350435371437132717031) = box35034_14_gram82_run40 :=
  run_from_eq row35034Orientation.signs 8 39 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a1759783925385715271403150212180984095409573827381738073a75350435371437132717031 box35034_14_gram82_run0_eq (run_from_eq row35034Orientation.signs 8 31 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a17597839253857152714031502121809840954095738273 box35034_14_gram82_run8_eq (run_from_eq row35034Orientation.signs 8 23 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a175978392538571 box35034_14_gram82_run16_eq (run_from_eq row35034Orientation.signs 8 15 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a28182715271532198409540 box35034_14_gram82_run24_eq (run_from_eq row35034Orientation.signs 8 7 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352 box35034_14_gram82_run32_eq (box35034_14_gram82_run40_eq)))))

def box35034_14_gram82 : Tree 11 := .close 47 0xa962a952a2815271218052a892a6a296a97597838273a7539253a182a352a1528132a2818271527153219840954021303210a296a975a1759783925385715271403150212180984095409573827381738073a75350435371437132717031
private theorem box35034_14_gram82_checked : box35034_14_gram82.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram82_run (by decide +kernel)

def box35034_14_gram80 : Tree 11 := .split 16 0x32102130321021303210a475408150212130a785a08380738571547132717031 3 7 (114107614580165) box35034_14_gram81 box35034_14_gram82
private theorem box35034_14_gram80_checked : box35034_14_gram80.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram79_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram80_run box35034_14_gram80_left_eq box35034_14_gram80_right_eq box35034_14_gram81_checked box35034_14_gram82_checked

private def box35034_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram79_right.bind (run row35034Orientation.signs 8 0x82712180a475a7858571827140312180a083817380735471437182717031))).map Grid.toRows)
private def box35034_14_gram83_run0 : Option (Grid 11) := box35034_14_gram83_run0Rows.map Grid.ofRows
private theorem box35034_14_gram83_run0_eq : (box35034_14_gram79_right.bind (run row35034Orientation.signs 8 0x82712180a475a7858571827140312180a083817380735471437182717031)) = box35034_14_gram83_run0 := by decide +kernel

private def box35034_14_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram83_run0.bind (run row35034Orientation.signs 7 0x82712180a475a785857182714031))).map Grid.toRows)
private def box35034_14_gram83_run8 : Option (Grid 11) := box35034_14_gram83_run8Rows.map Grid.ofRows
private theorem box35034_14_gram83_run8_eq : (box35034_14_gram83_run0.bind (run row35034Orientation.signs 7 0x82712180a475a785857182714031)) = box35034_14_gram83_run8 := by decide +kernel

private theorem box35034_14_gram83_run : box35034_14_gram79_right.bind (run row35034Orientation.signs 15 0x82712180a475a7858571827140312180a083817380735471437182717031) = box35034_14_gram83_run8 :=
  run_from_eq row35034Orientation.signs 8 7 0x82712180a475a7858571827140312180a083817380735471437182717031 box35034_14_gram83_run0_eq (box35034_14_gram83_run8_eq)

private def box35034_14_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram83_run8 0 0 3 7 (114107614580165) false).map Grid.toRows)
private def box35034_14_gram83_left : Option (Grid 11) := box35034_14_gram83_leftRows.map Grid.ofRows
private theorem box35034_14_gram83_left_eq : splitChild? row35034Orientation.signs box35034_14_gram83_run8 0 0 3 7 (114107614580165) false = box35034_14_gram83_left := by decide +kernel

private def box35034_14_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram83_run8 0 0 3 7 (114107614580165) true).map Grid.toRows)
private def box35034_14_gram83_right : Option (Grid 11) := box35034_14_gram83_rightRows.map Grid.ofRows
private theorem box35034_14_gram83_right_eq : splitChild? row35034Orientation.signs box35034_14_gram83_run8 0 0 3 7 (114107614580165) true = box35034_14_gram83_right := by decide +kernel

private def box35034_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram83_left.bind (run row35034Orientation.signs 8 0x52a8a29692538571827121803270a9409540a0848173807353717031))).map Grid.toRows)
private def box35034_14_gram84_run0 : Option (Grid 11) := box35034_14_gram84_run0Rows.map Grid.ofRows
private theorem box35034_14_gram84_run0_eq : (box35034_14_gram83_left.bind (run row35034Orientation.signs 8 0x52a8a29692538571827121803270a9409540a0848173807353717031)) = box35034_14_gram84_run0 := by decide +kernel

private def box35034_14_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram84_run0.bind (run row35034Orientation.signs 6 0x52a8a2969253857182712180))).map Grid.toRows)
private def box35034_14_gram84_run8 : Option (Grid 11) := box35034_14_gram84_run8Rows.map Grid.ofRows
private theorem box35034_14_gram84_run8_eq : (box35034_14_gram84_run0.bind (run row35034Orientation.signs 6 0x52a8a2969253857182712180)) = box35034_14_gram84_run8 := by decide +kernel

private theorem box35034_14_gram84_run : box35034_14_gram83_left.bind (run row35034Orientation.signs 14 0x52a8a29692538571827121803270a9409540a0848173807353717031) = box35034_14_gram84_run8 :=
  run_from_eq row35034Orientation.signs 8 6 0x52a8a29692538571827121803270a9409540a0848173807353717031 box35034_14_gram84_run0_eq (box35034_14_gram84_run8_eq)

def box35034_14_gram84 : Tree 11 := .close 14 0x52a8a29692538571827121803270a9409540a0848173807353717031
private theorem box35034_14_gram84_checked : box35034_14_gram84.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram83_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram84_run (by decide +kernel)

private def box35034_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram83_right.bind (run row35034Orientation.signs 8 0x85a2a28182712180a29692538571827132712180a9409540a475a175a084957381738073a753537150717031))).map Grid.toRows)
private def box35034_14_gram85_run0 : Option (Grid 11) := box35034_14_gram85_run0Rows.map Grid.ofRows
private theorem box35034_14_gram85_run0_eq : (box35034_14_gram83_right.bind (run row35034Orientation.signs 8 0x85a2a28182712180a29692538571827132712180a9409540a475a175a084957381738073a753537150717031)) = box35034_14_gram85_run0 := by decide +kernel

private def box35034_14_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram85_run0.bind (run row35034Orientation.signs 8 0x85a2a28182712180a29692538571827132712180a9409540a475a175))).map Grid.toRows)
private def box35034_14_gram85_run8 : Option (Grid 11) := box35034_14_gram85_run8Rows.map Grid.ofRows
private theorem box35034_14_gram85_run8_eq : (box35034_14_gram85_run0.bind (run row35034Orientation.signs 8 0x85a2a28182712180a29692538571827132712180a9409540a475a175)) = box35034_14_gram85_run8 := by decide +kernel

private def box35034_14_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram85_run8.bind (run row35034Orientation.signs 6 0x85a2a28182712180a2969253))).map Grid.toRows)
private def box35034_14_gram85_run16 : Option (Grid 11) := box35034_14_gram85_run16Rows.map Grid.ofRows
private theorem box35034_14_gram85_run16_eq : (box35034_14_gram85_run8.bind (run row35034Orientation.signs 6 0x85a2a28182712180a2969253)) = box35034_14_gram85_run16 := by decide +kernel

private theorem box35034_14_gram85_run : box35034_14_gram83_right.bind (run row35034Orientation.signs 22 0x85a2a28182712180a29692538571827132712180a9409540a475a175a084957381738073a753537150717031) = box35034_14_gram85_run16 :=
  run_from_eq row35034Orientation.signs 8 14 0x85a2a28182712180a29692538571827132712180a9409540a475a175a084957381738073a753537150717031 box35034_14_gram85_run0_eq (run_from_eq row35034Orientation.signs 8 6 0x85a2a28182712180a29692538571827132712180a9409540a475a175 box35034_14_gram85_run8_eq (box35034_14_gram85_run16_eq))

def box35034_14_gram85 : Tree 11 := .close 22 0x85a2a28182712180a29692538571827132712180a9409540a475a175a084957381738073a753537150717031
private theorem box35034_14_gram85_checked : box35034_14_gram85.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram83_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram85_run (by decide +kernel)

def box35034_14_gram83 : Tree 11 := .split 15 0x82712180a475a7858571827140312180a083817380735471437182717031 3 7 (114107614580165) box35034_14_gram84 box35034_14_gram85
private theorem box35034_14_gram83_checked : box35034_14_gram83.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram79_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram83_run box35034_14_gram83_left_eq box35034_14_gram83_right_eq box35034_14_gram84_checked box35034_14_gram85_checked

def box35034_14_gram79 : Tree 11 := .split 0 0x0 1 7 (-65054350993799) box35034_14_gram80 box35034_14_gram83
private theorem box35034_14_gram79_checked : box35034_14_gram79.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram78_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram79_run box35034_14_gram79_left_eq box35034_14_gram79_right_eq box35034_14_gram80_checked box35034_14_gram83_checked

private def box35034_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram78_right.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840213032108073408195412130321070939573917321738073a753703232717031))).map Grid.toRows)
private def box35034_14_gram86_run0 : Option (Grid 11) := box35034_14_gram86_run0Rows.map Grid.ofRows
private theorem box35034_14_gram86_run0_eq : (box35034_14_gram78_right.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840213032108073408195412130321070939573917321738073a753703232717031)) = box35034_14_gram86_run0 := by decide +kernel

private def box35034_14_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram86_run0.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a9759783807392537032408182715321984021303210807340819541213032107093))).map Grid.toRows)
private def box35034_14_gram86_run8 : Option (Grid 11) := box35034_14_gram86_run8Rows.map Grid.ofRows
private theorem box35034_14_gram86_run8_eq : (box35034_14_gram86_run0.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a9759783807392537032408182715321984021303210807340819541213032107093)) = box35034_14_gram86_run8 := by decide +kernel

private def box35034_14_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram86_run8.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840))).map Grid.toRows)
private def box35034_14_gram86_run16 : Option (Grid 11) := box35034_14_gram86_run16Rows.map Grid.ofRows
private theorem box35034_14_gram86_run16_eq : (box35034_14_gram86_run8.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840)) = box35034_14_gram86_run16 := by decide +kernel

private def box35034_14_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram86_run16.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a975))).map Grid.toRows)
private def box35034_14_gram86_run24 : Option (Grid 11) := box35034_14_gram86_run24Rows.map Grid.ofRows
private theorem box35034_14_gram86_run24_eq : (box35034_14_gram86_run16.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a975)) = box35034_14_gram86_run24 := by decide +kernel

private def box35034_14_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram86_run24.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a753))).map Grid.toRows)
private def box35034_14_gram86_run32 : Option (Grid 11) := box35034_14_gram86_run32Rows.map Grid.ofRows
private theorem box35034_14_gram86_run32_eq : (box35034_14_gram86_run24.bind (run row35034Orientation.signs 8 0x21a8a296a983a352a15281323210a296a97597838273a753)) = box35034_14_gram86_run32 := by decide +kernel

private def box35034_14_gram86_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram86_run32.bind (run row35034Orientation.signs 4 0x21a8a296a983a352))).map Grid.toRows)
private def box35034_14_gram86_run40 : Option (Grid 11) := box35034_14_gram86_run40Rows.map Grid.ofRows
private theorem box35034_14_gram86_run40_eq : (box35034_14_gram86_run32.bind (run row35034Orientation.signs 4 0x21a8a296a983a352)) = box35034_14_gram86_run40 := by decide +kernel

private theorem box35034_14_gram86_run : box35034_14_gram78_right.bind (run row35034Orientation.signs 44 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840213032108073408195412130321070939573917321738073a753703232717031) = box35034_14_gram86_run40 :=
  run_from_eq row35034Orientation.signs 8 36 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840213032108073408195412130321070939573917321738073a753703232717031 box35034_14_gram86_run0_eq (run_from_eq row35034Orientation.signs 8 28 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a9759783807392537032408182715321984021303210807340819541213032107093 box35034_14_gram86_run8_eq (run_from_eq row35034Orientation.signs 8 20 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840 box35034_14_gram86_run16_eq (run_from_eq row35034Orientation.signs 8 12 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a975 box35034_14_gram86_run24_eq (run_from_eq row35034Orientation.signs 8 4 0x21a8a296a983a352a15281323210a296a97597838273a753 box35034_14_gram86_run32_eq (box35034_14_gram86_run40_eq)))))

def box35034_14_gram86 : Tree 11 := .close 44 0x21a8a296a983a352a15281323210a296a97597838273a7539253a3525321984021303210a296a97597838073925370324081827153219840213032108073408195412130321070939573917321738073a753703232717031
private theorem box35034_14_gram86_checked : box35034_14_gram86.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram78_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram86_run (by decide +kernel)

def box35034_14_gram78 : Tree 11 := .split 0 0x0 3 7 (126175962095672) box35034_14_gram79 box35034_14_gram86
private theorem box35034_14_gram78_checked : box35034_14_gram78.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram72_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram78_run box35034_14_gram78_left_eq box35034_14_gram78_right_eq box35034_14_gram79_checked box35034_14_gram86_checked

def box35034_14_gram72 : Tree 11 := .split 0 0x0 1 7 (-77382656350752) box35034_14_gram73 box35034_14_gram78
private theorem box35034_14_gram72_checked : box35034_14_gram72.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram72_run box35034_14_gram72_left_eq box35034_14_gram72_right_eq box35034_14_gram73_checked box35034_14_gram78_checked

private def box35034_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram71_right.bind (run row35034Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box35034_14_gram87_run0 : Option (Grid 11) := box35034_14_gram87_run0Rows.map Grid.ofRows
private theorem box35034_14_gram87_run0_eq : (box35034_14_gram71_right.bind (run row35034Orientation.signs 3 0x321021733271)) = box35034_14_gram87_run0 := by decide +kernel

private theorem box35034_14_gram87_run : box35034_14_gram71_right.bind (run row35034Orientation.signs 3 0x321021733271) = box35034_14_gram87_run0 :=
  box35034_14_gram87_run0_eq

def box35034_14_gram87 : Tree 11 := .close 3 0x321021733271
private theorem box35034_14_gram87_checked : box35034_14_gram87.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram87_run (by decide +kernel)

def box35034_14_gram71 : Tree 11 := .split 4 0x3210854121303271 3 7 (150312657126686) box35034_14_gram72 box35034_14_gram87
private theorem box35034_14_gram71_checked : box35034_14_gram71.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram70_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram71_run box35034_14_gram71_left_eq box35034_14_gram71_right_eq box35034_14_gram72_checked box35034_14_gram87_checked

private def box35034_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram70_right.bind (run row35034Orientation.signs 8 0xa4757154547171545471a051a17571547395a785857154718541954071545471))).map Grid.toRows)
private def box35034_14_gram88_run0 : Option (Grid 11) := box35034_14_gram88_run0Rows.map Grid.ofRows
private theorem box35034_14_gram88_run0_eq : (box35034_14_gram70_right.bind (run row35034Orientation.signs 8 0xa4757154547171545471a051a17571547395a785857154718541954071545471)) = box35034_14_gram88_run0 := by decide +kernel

private def box35034_14_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram88_run0.bind (run row35034Orientation.signs 8 0xa4757154547171545471a051a1757154))).map Grid.toRows)
private def box35034_14_gram88_run8 : Option (Grid 11) := box35034_14_gram88_run8Rows.map Grid.ofRows
private theorem box35034_14_gram88_run8_eq : (box35034_14_gram88_run0.bind (run row35034Orientation.signs 8 0xa4757154547171545471a051a1757154)) = box35034_14_gram88_run8 := by decide +kernel

private theorem box35034_14_gram88_run : box35034_14_gram70_right.bind (run row35034Orientation.signs 16 0xa4757154547171545471a051a17571547395a785857154718541954071545471) = box35034_14_gram88_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0xa4757154547171545471a051a17571547395a785857154718541954071545471 box35034_14_gram88_run0_eq (box35034_14_gram88_run8_eq)

private def box35034_14_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram88_run8 0 0 3 7 (147073093565618) false).map Grid.toRows)
private def box35034_14_gram88_left : Option (Grid 11) := box35034_14_gram88_leftRows.map Grid.ofRows
private theorem box35034_14_gram88_left_eq : splitChild? row35034Orientation.signs box35034_14_gram88_run8 0 0 3 7 (147073093565618) false = box35034_14_gram88_left := by decide +kernel

private def box35034_14_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram88_run8 0 0 3 7 (147073093565618) true).map Grid.toRows)
private def box35034_14_gram88_right : Option (Grid 11) := box35034_14_gram88_rightRows.map Grid.ofRows
private theorem box35034_14_gram88_right_eq : splitChild? row35034Orientation.signs box35034_14_gram88_run8 0 0 3 7 (147073093565618) true = box35034_14_gram88_right := by decide +kernel

private def box35034_14_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram88_left.bind (run row35034Orientation.signs 8 0x3210218082712180a47582718043218082712150a387a7857154807350438571547143717031))).map Grid.toRows)
private def box35034_14_gram89_run0 : Option (Grid 11) := box35034_14_gram89_run0Rows.map Grid.ofRows
private theorem box35034_14_gram89_run0_eq : (box35034_14_gram88_left.bind (run row35034Orientation.signs 8 0x3210218082712180a47582718043218082712150a387a7857154807350438571547143717031)) = box35034_14_gram89_run0 := by decide +kernel

private def box35034_14_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram89_run0.bind (run row35034Orientation.signs 8 0x3210218082712180a47582718043218082712150a387))).map Grid.toRows)
private def box35034_14_gram89_run8 : Option (Grid 11) := box35034_14_gram89_run8Rows.map Grid.ofRows
private theorem box35034_14_gram89_run8_eq : (box35034_14_gram89_run0.bind (run row35034Orientation.signs 8 0x3210218082712180a47582718043218082712150a387)) = box35034_14_gram89_run8 := by decide +kernel

private def box35034_14_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram89_run8.bind (run row35034Orientation.signs 3 0x321021808271))).map Grid.toRows)
private def box35034_14_gram89_run16 : Option (Grid 11) := box35034_14_gram89_run16Rows.map Grid.ofRows
private theorem box35034_14_gram89_run16_eq : (box35034_14_gram89_run8.bind (run row35034Orientation.signs 3 0x321021808271)) = box35034_14_gram89_run16 := by decide +kernel

private theorem box35034_14_gram89_run : box35034_14_gram88_left.bind (run row35034Orientation.signs 19 0x3210218082712180a47582718043218082712150a387a7857154807350438571547143717031) = box35034_14_gram89_run16 :=
  run_from_eq row35034Orientation.signs 8 11 0x3210218082712180a47582718043218082712150a387a7857154807350438571547143717031 box35034_14_gram89_run0_eq (run_from_eq row35034Orientation.signs 8 3 0x3210218082712180a47582718043218082712150a387 box35034_14_gram89_run8_eq (box35034_14_gram89_run16_eq))

private def box35034_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram89_run16 0 0 3 7 (124556180315138) false).map Grid.toRows)
private def box35034_14_gram89_left : Option (Grid 11) := box35034_14_gram89_leftRows.map Grid.ofRows
private theorem box35034_14_gram89_left_eq : splitChild? row35034Orientation.signs box35034_14_gram89_run16 0 0 3 7 (124556180315138) false = box35034_14_gram89_left := by decide +kernel

private def box35034_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35034Orientation.signs box35034_14_gram89_run16 0 0 3 7 (124556180315138) true).map Grid.toRows)
private def box35034_14_gram89_right : Option (Grid 11) := box35034_14_gram89_rightRows.map Grid.ofRows
private theorem box35034_14_gram89_right_eq : splitChild? row35034Orientation.signs box35034_14_gram89_run16 0 0 3 7 (124556180315138) true = box35034_14_gram89_right := by decide +kernel

private def box35034_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram89_left.bind (run row35034Orientation.signs 8 0xa296a953a253a38292a6a296a285a384925385718271534121803270a9409540a387a08481738073437150717031))).map Grid.toRows)
private def box35034_14_gram90_run0 : Option (Grid 11) := box35034_14_gram90_run0Rows.map Grid.ofRows
private theorem box35034_14_gram90_run0_eq : (box35034_14_gram89_left.bind (run row35034Orientation.signs 8 0xa296a953a253a38292a6a296a285a384925385718271534121803270a9409540a387a08481738073437150717031)) = box35034_14_gram90_run0 := by decide +kernel

private def box35034_14_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a953a253a38292a6a296a285a384925385718271534121803270a940))).map Grid.toRows)
private def box35034_14_gram90_run8 : Option (Grid 11) := box35034_14_gram90_run8Rows.map Grid.ofRows
private theorem box35034_14_gram90_run8_eq : (box35034_14_gram90_run0.bind (run row35034Orientation.signs 8 0xa296a953a253a38292a6a296a285a384925385718271534121803270a940)) = box35034_14_gram90_run8 := by decide +kernel

private def box35034_14_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram90_run8.bind (run row35034Orientation.signs 7 0xa296a953a253a38292a6a296a285))).map Grid.toRows)
private def box35034_14_gram90_run16 : Option (Grid 11) := box35034_14_gram90_run16Rows.map Grid.ofRows
private theorem box35034_14_gram90_run16_eq : (box35034_14_gram90_run8.bind (run row35034Orientation.signs 7 0xa296a953a253a38292a6a296a285)) = box35034_14_gram90_run16 := by decide +kernel

private theorem box35034_14_gram90_run : box35034_14_gram89_left.bind (run row35034Orientation.signs 23 0xa296a953a253a38292a6a296a285a384925385718271534121803270a9409540a387a08481738073437150717031) = box35034_14_gram90_run16 :=
  run_from_eq row35034Orientation.signs 8 15 0xa296a953a253a38292a6a296a285a384925385718271534121803270a9409540a387a08481738073437150717031 box35034_14_gram90_run0_eq (run_from_eq row35034Orientation.signs 8 7 0xa296a953a253a38292a6a296a285a384925385718271534121803270a940 box35034_14_gram90_run8_eq (box35034_14_gram90_run16_eq))

def box35034_14_gram90 : Tree 11 := .close 23 0xa296a953a253a38292a6a296a285a384925385718271534121803270a9409540a387a08481738073437150717031
private theorem box35034_14_gram90_checked : box35034_14_gram90.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram89_left = true :=
  Tree.checkToFrom_close_eq box35034_14_gram90_run (by decide +kernel)

private def box35034_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram89_right.bind (run row35034Orientation.signs 8 0x85a282712180a296a9539253954353718271954153412180a384914380434371))).map Grid.toRows)
private def box35034_14_gram91_run0 : Option (Grid 11) := box35034_14_gram91_run0Rows.map Grid.ofRows
private theorem box35034_14_gram91_run0_eq : (box35034_14_gram89_right.bind (run row35034Orientation.signs 8 0x85a282712180a296a9539253954353718271954153412180a384914380434371)) = box35034_14_gram91_run0 := by decide +kernel

private def box35034_14_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram91_run0.bind (run row35034Orientation.signs 8 0x85a282712180a296a953925395435371))).map Grid.toRows)
private def box35034_14_gram91_run8 : Option (Grid 11) := box35034_14_gram91_run8Rows.map Grid.ofRows
private theorem box35034_14_gram91_run8_eq : (box35034_14_gram91_run0.bind (run row35034Orientation.signs 8 0x85a282712180a296a953925395435371)) = box35034_14_gram91_run8 := by decide +kernel

private theorem box35034_14_gram91_run : box35034_14_gram89_right.bind (run row35034Orientation.signs 16 0x85a282712180a296a9539253954353718271954153412180a384914380434371) = box35034_14_gram91_run8 :=
  run_from_eq row35034Orientation.signs 8 8 0x85a282712180a296a9539253954353718271954153412180a384914380434371 box35034_14_gram91_run0_eq (box35034_14_gram91_run8_eq)

def box35034_14_gram91 : Tree 11 := .close 16 0x85a282712180a296a9539253954353718271954153412180a384914380434371
private theorem box35034_14_gram91_checked : box35034_14_gram91.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram89_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram91_run (by decide +kernel)

def box35034_14_gram89 : Tree 11 := .split 19 0x3210218082712180a47582718043218082712150a387a7857154807350438571547143717031 3 7 (124556180315138) box35034_14_gram90 box35034_14_gram91
private theorem box35034_14_gram89_checked : box35034_14_gram89.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram88_left = true :=
  Tree.checkToFrom_split_eq box35034_14_gram89_run box35034_14_gram89_left_eq box35034_14_gram89_right_eq box35034_14_gram90_checked box35034_14_gram91_checked

private def box35034_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram88_right.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a38471544093957391732173765390438043857184715471437132719731))).map Grid.toRows)
private def box35034_14_gram92_run0 : Option (Grid 11) := box35034_14_gram92_run0Rows.map Grid.ofRows
private theorem box35034_14_gram92_run0_eq : (box35034_14_gram88_right.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a38471544093957391732173765390438043857184715471437132719731)) = box35034_14_gram92_run0 := by decide +kernel

private def box35034_14_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram92_run0.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a384715440939573917321737653))).map Grid.toRows)
private def box35034_14_gram92_run8 : Option (Grid 11) := box35034_14_gram92_run8Rows.map Grid.ofRows
private theorem box35034_14_gram92_run8_eq : (box35034_14_gram92_run0.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a384715440939573917321737653)) = box35034_14_gram92_run8 := by decide +kernel

private def box35034_14_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram92_run8.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a385936352867182715271327195415341762165214390984021303210))).map Grid.toRows)
private def box35034_14_gram92_run16 : Option (Grid 11) := box35034_14_gram92_run16Rows.map Grid.ofRows
private theorem box35034_14_gram92_run16_eq : (box35034_14_gram92_run8.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a385936352867182715271327195415341762165214390984021303210)) = box35034_14_gram92_run16 := by decide +kernel

private def box35034_14_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram92_run16.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271))).map Grid.toRows)
private def box35034_14_gram92_run24 : Option (Grid 11) := box35034_14_gram92_run24Rows.map Grid.ofRows
private theorem box35034_14_gram92_run24_eq : (box35034_14_gram92_run16.bind (run row35034Orientation.signs 8 0x2186817686a57695617565a3859363528671827152713271)) = box35034_14_gram92_run24 := by decide +kernel

private def box35034_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35034_14_gram92_run24.bind (run row35034Orientation.signs 4 0x2186817686a57695))).map Grid.toRows)
private def box35034_14_gram92_run32 : Option (Grid 11) := box35034_14_gram92_run32Rows.map Grid.ofRows
private theorem box35034_14_gram92_run32_eq : (box35034_14_gram92_run24.bind (run row35034Orientation.signs 4 0x2186817686a57695)) = box35034_14_gram92_run32 := by decide +kernel

private theorem box35034_14_gram92_run : box35034_14_gram88_right.bind (run row35034Orientation.signs 36 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a38471544093957391732173765390438043857184715471437132719731) = box35034_14_gram92_run32 :=
  run_from_eq row35034Orientation.signs 8 28 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a38471544093957391732173765390438043857184715471437132719731 box35034_14_gram92_run0_eq (run_from_eq row35034Orientation.signs 8 20 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a384715440939573917321737653 box35034_14_gram92_run8_eq (run_from_eq row35034Orientation.signs 8 12 0x2186817686a57695617565a385936352867182715271327195415341762165214390984021303210 box35034_14_gram92_run16_eq (run_from_eq row35034Orientation.signs 8 4 0x2186817686a57695617565a3859363528671827152713271 box35034_14_gram92_run24_eq (box35034_14_gram92_run32_eq))))

def box35034_14_gram92 : Tree 11 := .close 36 0x2186817686a57695617565a3859363528671827152713271954153417621652143909840213032106197a38471544093957391732173765390438043857184715471437132719731
private theorem box35034_14_gram92_checked : box35034_14_gram92.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram88_right = true :=
  Tree.checkToFrom_close_eq box35034_14_gram92_run (by decide +kernel)

def box35034_14_gram88 : Tree 11 := .split 16 0xa4757154547171545471a051a17571547395a785857154718541954071545471 3 7 (147073093565618) box35034_14_gram89 box35034_14_gram92
private theorem box35034_14_gram88_checked : box35034_14_gram88.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram70_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram88_run box35034_14_gram88_left_eq box35034_14_gram88_right_eq box35034_14_gram89_checked box35034_14_gram92_checked

def box35034_14_gram70 : Tree 11 := .split 1 0xa753 1 7 (-52726045636846) box35034_14_gram71 box35034_14_gram88
private theorem box35034_14_gram70_checked : box35034_14_gram70.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram70_run box35034_14_gram70_left_eq box35034_14_gram70_right_eq box35034_14_gram71_checked box35034_14_gram88_checked

def box35034_14_gram32 : Tree 11 := .split 2 0x95415471 3 7 (102039267064658) box35034_14_gram33 box35034_14_gram70
private theorem box35034_14_gram32_checked : box35034_14_gram32.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box35034_14_gram32_run box35034_14_gram32_left_eq box35034_14_gram32_right_eq box35034_14_gram33_checked box35034_14_gram70_checked

def box35034_14_gram0 : Tree 11 := .split 7 0x32102150a4815021a15243909140 1 7 (-102039267064658) box35034_14_gram1 box35034_14_gram32
private theorem box35034_14_gram0_checked : box35034_14_gram0.checkToFrom row35034Orientation.signs (fun _ => false) box35034_14_start = true :=
  Tree.checkToFrom_split_eq box35034_14_gram0_run box35034_14_gram0_left_eq box35034_14_gram0_right_eq box35034_14_gram1_checked box35034_14_gram32_checked

def box35034_14 : CoherenceTree 11 := .box box35034_14_gram0

theorem box35034_14_checked : box35034_14.withAngles row35034Pattern row35034Orientation.signs row35034Cuts
    (fun _ _ => false) (200235844854287, 200665709920282) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35034Pattern) (s := row35034Orientation.signs) (cuts := row35034Cuts)
    (finish := (fun _ _ => false)) (b := (200235844854287, 200665709920282)) (t := box35034_14_gram0)
    box35034_14_start_eq box35034_14_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
