module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30396Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30396 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30396_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30396Pattern row30396Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box30396_9_start : Option (Grid 12) := box30396_9_startRows.map Grid.ofRows
private theorem box30396_9_start_eq : (some (angleStart row30396Pattern row30396Cuts (207851678114774, 208221114021707))) = box30396_9_start := by decide +kernel

private def box30396_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_start.bind (run row30396Orientation.signs 8 0x6032326075b9b697a384a26372637063))).map Grid.toRows)
private def box30396_9_gram0_run0 : Option (Grid 12) := box30396_9_gram0_run0Rows.map Grid.ofRows
private theorem box30396_9_gram0_run0_eq : (box30396_9_start.bind (run row30396Orientation.signs 8 0x6032326075b9b697a384a26372637063)) = box30396_9_gram0_run0 := by decide +kernel

private theorem box30396_9_gram0_run : box30396_9_start.bind (run row30396Orientation.signs 8 0x6032326075b9b697a384a26372637063) = box30396_9_gram0_run0 :=
  box30396_9_gram0_run0_eq

private def box30396_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram0_run0 0 0 0 6 (69737818796687) false).map Grid.toRows)
private def box30396_9_gram0_left : Option (Grid 12) := box30396_9_gram0_leftRows.map Grid.ofRows
private theorem box30396_9_gram0_left_eq : splitChild? row30396Orientation.signs box30396_9_gram0_run0 0 0 0 6 (69737818796687) false = box30396_9_gram0_left := by decide +kernel

private def box30396_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram0_run0 0 0 0 6 (69737818796687) true).map Grid.toRows)
private def box30396_9_gram0_right : Option (Grid 12) := box30396_9_gram0_rightRows.map Grid.ofRows
private theorem box30396_9_gram0_right_eq : splitChild? row30396Orientation.signs box30396_9_gram0_run0 0 0 0 6 (69737818796687) true = box30396_9_gram0_right := by decide +kernel

private def box30396_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram0_left.bind (run row30396Orientation.signs 2 0x90866120))).map Grid.toRows)
private def box30396_9_gram1_run0 : Option (Grid 12) := box30396_9_gram1_run0Rows.map Grid.ofRows
private theorem box30396_9_gram1_run0_eq : (box30396_9_gram0_left.bind (run row30396Orientation.signs 2 0x90866120)) = box30396_9_gram1_run0 := by decide +kernel

private theorem box30396_9_gram1_run : box30396_9_gram0_left.bind (run row30396Orientation.signs 2 0x90866120) = box30396_9_gram1_run0 :=
  box30396_9_gram1_run0_eq

private def box30396_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram1_run0 0 0 0 6 (47616894600892) false).map Grid.toRows)
private def box30396_9_gram1_left : Option (Grid 12) := box30396_9_gram1_leftRows.map Grid.ofRows
private theorem box30396_9_gram1_left_eq : splitChild? row30396Orientation.signs box30396_9_gram1_run0 0 0 0 6 (47616894600892) false = box30396_9_gram1_left := by decide +kernel

private def box30396_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram1_run0 0 0 0 6 (47616894600892) true).map Grid.toRows)
private def box30396_9_gram1_right : Option (Grid 12) := box30396_9_gram1_rightRows.map Grid.ofRows
private theorem box30396_9_gram1_right_eq : splitChild? row30396Orientation.signs box30396_9_gram1_run0 0 0 0 6 (47616894600892) true = box30396_9_gram1_right := by decide +kernel

private def box30396_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram1_left.bind (run row30396Orientation.signs 7 0x71b5b19540819180618080939063))).map Grid.toRows)
private def box30396_9_gram2_run0 : Option (Grid 12) := box30396_9_gram2_run0Rows.map Grid.ofRows
private theorem box30396_9_gram2_run0_eq : (box30396_9_gram1_left.bind (run row30396Orientation.signs 7 0x71b5b19540819180618080939063)) = box30396_9_gram2_run0 := by decide +kernel

private theorem box30396_9_gram2_run : box30396_9_gram1_left.bind (run row30396Orientation.signs 7 0x71b5b19540819180618080939063) = box30396_9_gram2_run0 :=
  box30396_9_gram2_run0_eq

private def box30396_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram2_run0 0 0 0 6 (36556432502995) false).map Grid.toRows)
private def box30396_9_gram2_left : Option (Grid 12) := box30396_9_gram2_leftRows.map Grid.ofRows
private theorem box30396_9_gram2_left_eq : splitChild? row30396Orientation.signs box30396_9_gram2_run0 0 0 0 6 (36556432502995) false = box30396_9_gram2_left := by decide +kernel

private def box30396_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram2_run0 0 0 0 6 (36556432502995) true).map Grid.toRows)
private def box30396_9_gram2_right : Option (Grid 12) := box30396_9_gram2_rightRows.map Grid.ofRows
private theorem box30396_9_gram2_right_eq : splitChild? row30396Orientation.signs box30396_9_gram2_run0 0 0 0 6 (36556432502995) true = box30396_9_gram2_right := by decide +kernel

private def box30396_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram2_left.bind (run row30396Orientation.signs 25 0x706376a17160706376a1716071b54390b190b09276a1b041918061807160713076a3809382639063a3616180826032603160))).map Grid.toRows)
private def box30396_9_gram3_run0 : Option (Grid 12) := box30396_9_gram3_run0Rows.map Grid.ofRows
private theorem box30396_9_gram3_run0_eq : (box30396_9_gram2_left.bind (run row30396Orientation.signs 25 0x706376a17160706376a1716071b54390b190b09276a1b041918061807160713076a3809382639063a3616180826032603160)) = box30396_9_gram3_run0 := by decide +kernel

private theorem box30396_9_gram3_run : box30396_9_gram2_left.bind (run row30396Orientation.signs 25 0x706376a17160706376a1716071b54390b190b09276a1b041918061807160713076a3809382639063a3616180826032603160) = box30396_9_gram3_run0 :=
  box30396_9_gram3_run0_eq

private def box30396_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram3_run0 0 0 0 6 (31026201454046) false).map Grid.toRows)
private def box30396_9_gram3_left : Option (Grid 12) := box30396_9_gram3_leftRows.map Grid.ofRows
private theorem box30396_9_gram3_left_eq : splitChild? row30396Orientation.signs box30396_9_gram3_run0 0 0 0 6 (31026201454046) false = box30396_9_gram3_left := by decide +kernel

private def box30396_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram3_run0 0 0 0 6 (31026201454046) true).map Grid.toRows)
private def box30396_9_gram3_right : Option (Grid 12) := box30396_9_gram3_rightRows.map Grid.ofRows
private theorem box30396_9_gram3_right_eq : splitChild? row30396Orientation.signs box30396_9_gram3_run0 0 0 0 6 (31026201454046) true = box30396_9_gram3_right := by decide +kernel

private def box30396_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram3_left.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0416180876071603160906380637063406376a1648061807160))).map Grid.toRows)
private def box30396_9_gram4_run0 : Option (Grid 12) := box30396_9_gram4_run0Rows.map Grid.ofRows
private theorem box30396_9_gram4_run0_eq : (box30396_9_gram3_left.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0416180876071603160906380637063406376a1648061807160)) = box30396_9_gram4_run0 := by decide +kernel

private theorem box30396_9_gram4_run : box30396_9_gram3_left.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0416180876071603160906380637063406376a1648061807160) = box30396_9_gram4_run0 :=
  box30396_9_gram4_run0_eq

def box30396_9_gram4 : Tree 12 := .close 21 0x63a7763070b9b0979783876376a1a361b0416180876071603160906380637063406376a1648061807160
private theorem box30396_9_gram4_checked : box30396_9_gram4.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box30396_9_gram4_run (by decide +kernel)

private def box30396_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram3_right.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0516180716087305086809390637063658276a1618082607160))).map Grid.toRows)
private def box30396_9_gram5_run0 : Option (Grid 12) := box30396_9_gram5_run0Rows.map Grid.ofRows
private theorem box30396_9_gram5_run0_eq : (box30396_9_gram3_right.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0516180716087305086809390637063658276a1618082607160)) = box30396_9_gram5_run0 := by decide +kernel

private theorem box30396_9_gram5_run : box30396_9_gram3_right.bind (run row30396Orientation.signs 21 0x63a7763070b9b0979783876376a1a361b0516180716087305086809390637063658276a1618082607160) = box30396_9_gram5_run0 :=
  box30396_9_gram5_run0_eq

def box30396_9_gram5 : Tree 12 := .close 21 0x63a7763070b9b0979783876376a1a361b0516180716087305086809390637063658276a1618082607160
private theorem box30396_9_gram5_checked : box30396_9_gram5.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram5_run (by decide +kernel)

def box30396_9_gram3 : Tree 12 := .split 25 0x706376a17160706376a1716071b54390b190b09276a1b041918061807160713076a3809382639063a3616180826032603160 0 6 (31026201454046) box30396_9_gram4 box30396_9_gram5
private theorem box30396_9_gram3_checked : box30396_9_gram3.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box30396_9_gram3_run box30396_9_gram3_left_eq box30396_9_gram3_right_eq box30396_9_gram4_checked box30396_9_gram5_checked

private def box30396_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram2_right.bind (run row30396Orientation.signs 32 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b550934263706365925392b09276a1b0414390b190648071603160216072b9928676a1b04191806180218082607160713076a382938093409390637063b092a361618032603160))).map Grid.toRows)
private def box30396_9_gram6_run0 : Option (Grid 12) := box30396_9_gram6_run0Rows.map Grid.ofRows
private theorem box30396_9_gram6_run0_eq : (box30396_9_gram2_right.bind (run row30396Orientation.signs 32 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b550934263706365925392b09276a1b0414390b190648071603160216072b9928676a1b04191806180218082607160713076a382938093409390637063b092a361618032603160)) = box30396_9_gram6_run0 := by decide +kernel

private def box30396_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram6_run0.bind (run row30396Orientation.signs 29 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b5509342637063))).map Grid.toRows)
private def box30396_9_gram6_run32 : Option (Grid 12) := box30396_9_gram6_run32Rows.map Grid.ofRows
private theorem box30396_9_gram6_run32_eq : (box30396_9_gram6_run0.bind (run row30396Orientation.signs 29 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b5509342637063)) = box30396_9_gram6_run32 := by decide +kernel

private theorem box30396_9_gram6_run : box30396_9_gram2_right.bind (run row30396Orientation.signs 61 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b550934263706365925392b09276a1b0414390b190648071603160216072b9928676a1b04191806180218082607160713076a382938093409390637063b092a361618032603160) = box30396_9_gram6_run32 :=
  run_from_eq row30396Orientation.signs 32 29 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b550934263706365925392b09276a1b0414390b190648071603160216072b9928676a1b04191806180218082607160713076a382938093409390637063b092a361618032603160 box30396_9_gram6_run0_eq (box30396_9_gram6_run32_eq)

private def box30396_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram6_run32 0 0 0 6 (42086663551943) false).map Grid.toRows)
private def box30396_9_gram6_left : Option (Grid 12) := box30396_9_gram6_leftRows.map Grid.ofRows
private theorem box30396_9_gram6_left_eq : splitChild? row30396Orientation.signs box30396_9_gram6_run32 0 0 0 6 (42086663551943) false = box30396_9_gram6_left := by decide +kernel

private def box30396_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram6_run32 0 0 0 6 (42086663551943) true).map Grid.toRows)
private def box30396_9_gram6_right : Option (Grid 12) := box30396_9_gram6_rightRows.map Grid.ofRows
private theorem box30396_9_gram6_right_eq : splitChild? row30396Orientation.signs box30396_9_gram6_run32 0 0 0 6 (42086663551943) true = box30396_9_gram6_right := by decide +kernel

private def box30396_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram6_left.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a361423161802180a86082607160316021608730b3a79286a376a084809382634263906370634063ba43b392439276a1a361a06142316480618082603260716031602160))).map Grid.toRows)
private def box30396_9_gram7_run0 : Option (Grid 12) := box30396_9_gram7_run0Rows.map Grid.ofRows
private theorem box30396_9_gram7_run0_eq : (box30396_9_gram6_left.bind (run row30396Orientation.signs 32 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a361423161802180a86082607160316021608730b3a79286a376a084809382634263906370634063ba43b392439276a1a361a06142316480618082603260716031602160)) = box30396_9_gram7_run0 := by decide +kernel

private def box30396_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram7_run0.bind (run row30396Orientation.signs 27 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a3614231))).map Grid.toRows)
private def box30396_9_gram7_run32 : Option (Grid 12) := box30396_9_gram7_run32Rows.map Grid.ofRows
private theorem box30396_9_gram7_run32_eq : (box30396_9_gram7_run0.bind (run row30396Orientation.signs 27 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a3614231)) = box30396_9_gram7_run32 := by decide +kernel

private theorem box30396_9_gram7_run : box30396_9_gram6_left.bind (run row30396Orientation.signs 59 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a361423161802180a86082607160316021608730b3a79286a376a084809382634263906370634063ba43b392439276a1a361a06142316480618082603260716031602160) = box30396_9_gram7_run32 :=
  run_from_eq row30396Orientation.signs 32 27 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a361423161802180a86082607160316021608730b3a79286a376a084809382634263906370634063ba43b392439276a1a361a06142316480618082603260716031602160 box30396_9_gram7_run0_eq (box30396_9_gram7_run32_eq)

def box30396_9_gram7 : Tree 12 := .close 59 0xb297b2859783b87387637263b392763276a1716072b99286b28571b4b8a497837483ba73876372637063ba43b392439276a1a361423161802180a86082607160316021608730b3a79286a376a084809382634263906370634063ba43b392439276a1a361a06142316480618082603260716031602160
private theorem box30396_9_gram7_checked : box30396_9_gram7.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box30396_9_gram7_run (by decide +kernel)

private def box30396_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram6_right.bind (run row30396Orientation.signs 16 0x63a77632a3616180316072b992868093826372639063973276a1618032607160))).map Grid.toRows)
private def box30396_9_gram8_run0 : Option (Grid 12) := box30396_9_gram8_run0Rows.map Grid.ofRows
private theorem box30396_9_gram8_run0_eq : (box30396_9_gram6_right.bind (run row30396Orientation.signs 16 0x63a77632a3616180316072b992868093826372639063973276a1618032607160)) = box30396_9_gram8_run0 := by decide +kernel

private theorem box30396_9_gram8_run : box30396_9_gram6_right.bind (run row30396Orientation.signs 16 0x63a77632a3616180316072b992868093826372639063973276a1618032607160) = box30396_9_gram8_run0 :=
  box30396_9_gram8_run0_eq

def box30396_9_gram8 : Tree 12 := .close 16 0x63a77632a3616180316072b992868093826372639063973276a1618032607160
private theorem box30396_9_gram8_checked : box30396_9_gram8.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram8_run (by decide +kernel)

def box30396_9_gram6 : Tree 12 := .split 61 0x7263439276a17160706376a171604263706376a171b54231b1907160b097706376a1b051716071b5706376a1b1907160508671b550934263706365925392b09276a1b0414390b190648071603160216072b9928676a1b04191806180218082607160713076a382938093409390637063b092a361618032603160 0 6 (42086663551943) box30396_9_gram7 box30396_9_gram8
private theorem box30396_9_gram6_checked : box30396_9_gram6.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30396_9_gram6_run box30396_9_gram6_left_eq box30396_9_gram6_right_eq box30396_9_gram7_checked box30396_9_gram8_checked

def box30396_9_gram2 : Tree 12 := .split 7 0x71b5b19540819180618080939063 0 6 (36556432502995) box30396_9_gram3 box30396_9_gram6
private theorem box30396_9_gram2_checked : box30396_9_gram2.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30396_9_gram2_run box30396_9_gram2_left_eq box30396_9_gram2_right_eq box30396_9_gram3_checked box30396_9_gram6_checked

private def box30396_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260))).map Grid.toRows)
private def box30396_9_gram9_run0 : Option (Grid 12) := box30396_9_gram9_run0Rows.map Grid.ofRows
private theorem box30396_9_gram9_run0_eq : (box30396_9_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260)) = box30396_9_gram9_run0 := by decide +kernel

private theorem box30396_9_gram9_run : box30396_9_gram1_right.bind (run row30396Orientation.signs 3 0x829370633260) = box30396_9_gram9_run0 :=
  box30396_9_gram9_run0_eq

private def box30396_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram9_run0 0 0 0 6 (58677356698789) false).map Grid.toRows)
private def box30396_9_gram9_left : Option (Grid 12) := box30396_9_gram9_leftRows.map Grid.ofRows
private theorem box30396_9_gram9_left_eq : splitChild? row30396Orientation.signs box30396_9_gram9_run0 0 0 0 6 (58677356698789) false = box30396_9_gram9_left := by decide +kernel

private def box30396_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram9_run0 0 0 0 6 (58677356698789) true).map Grid.toRows)
private def box30396_9_gram9_right : Option (Grid 12) := box30396_9_gram9_rightRows.map Grid.ofRows
private theorem box30396_9_gram9_right_eq : splitChild? row30396Orientation.signs box30396_9_gram9_run0 0 0 0 6 (58677356698789) true = box30396_9_gram9_right := by decide +kernel

private def box30396_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram9_left.bind (run row30396Orientation.signs 32 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160716071b576a1b051b1607130b6a4ba435062b632a361b05164803160508671b5b1956592b392b0926582408191806180218072b9928676a38093826390633260))).map Grid.toRows)
private def box30396_9_gram10_run0 : Option (Grid 12) := box30396_9_gram10_run0Rows.map Grid.ofRows
private theorem box30396_9_gram10_run0_eq : (box30396_9_gram9_left.bind (run row30396Orientation.signs 32 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160716071b576a1b051b1607130b6a4ba435062b632a361b05164803160508671b5b1956592b392b0926582408191806180218072b9928676a38093826390633260)) = box30396_9_gram10_run0 := by decide +kernel

private def box30396_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram10_run0.bind (run row30396Orientation.signs 32 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160))).map Grid.toRows)
private def box30396_9_gram10_run32 : Option (Grid 12) := box30396_9_gram10_run32Rows.map Grid.ofRows
private theorem box30396_9_gram10_run32_eq : (box30396_9_gram10_run0.bind (run row30396Orientation.signs 32 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160)) = box30396_9_gram10_run32 := by decide +kernel

private def box30396_9_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram10_run32.bind (run row30396Orientation.signs 2 0x71b57263))).map Grid.toRows)
private def box30396_9_gram10_run64 : Option (Grid 12) := box30396_9_gram10_run64Rows.map Grid.ofRows
private theorem box30396_9_gram10_run64_eq : (box30396_9_gram10_run32.bind (run row30396Orientation.signs 2 0x71b57263)) = box30396_9_gram10_run64 := by decide +kernel

private theorem box30396_9_gram10_run : box30396_9_gram9_left.bind (run row30396Orientation.signs 66 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160716071b576a1b051b1607130b6a4ba435062b632a361b05164803160508671b5b1956592b392b0926582408191806180218072b9928676a38093826390633260) = box30396_9_gram10_run64 :=
  run_from_eq row30396Orientation.signs 32 34 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160716071b576a1b051b1607130b6a4ba435062b632a361b05164803160508671b5b1956592b392b0926582408191806180218072b9928676a38093826390633260 box30396_9_gram10_run0_eq (run_from_eq row30396Orientation.signs 32 2 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160 box30396_9_gram10_run32_eq (box30396_9_gram10_run64_eq))

private def box30396_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram10_run64 0 0 0 6 (53147125649840) false).map Grid.toRows)
private def box30396_9_gram10_left : Option (Grid 12) := box30396_9_gram10_leftRows.map Grid.ofRows
private theorem box30396_9_gram10_left_eq : splitChild? row30396Orientation.signs box30396_9_gram10_run64 0 0 0 6 (53147125649840) false = box30396_9_gram10_left := by decide +kernel

private def box30396_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram10_run64 0 0 0 6 (53147125649840) true).map Grid.toRows)
private def box30396_9_gram10_right : Option (Grid 12) := box30396_9_gram10_rightRows.map Grid.ofRows
private theorem box30396_9_gram10_right_eq : splitChild? row30396Orientation.signs box30396_9_gram10_run64 0 0 0 6 (53147125649840) true = box30396_9_gram10_right := by decide +kernel

private def box30396_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram10_left.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba737063ba437592b39295829732763276a1a3616180b160716075b972b9b3a7b0979586928680938263726390637063ba43658276a1a36161808260326071603160))).map Grid.toRows)
private def box30396_9_gram11_run0 : Option (Grid 12) := box30396_9_gram11_run0Rows.map Grid.ofRows
private theorem box30396_9_gram11_run0_eq : (box30396_9_gram10_left.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba737063ba437592b39295829732763276a1a3616180b160716075b972b9b3a7b0979586928680938263726390637063ba43658276a1a36161808260326071603160)) = box30396_9_gram11_run0 := by decide +kernel

private def box30396_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram11_run0.bind (run row30396Orientation.signs 16 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba73))).map Grid.toRows)
private def box30396_9_gram11_run32 : Option (Grid 12) := box30396_9_gram11_run32Rows.map Grid.ofRows
private theorem box30396_9_gram11_run32_eq : (box30396_9_gram11_run0.bind (run row30396Orientation.signs 16 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba73)) = box30396_9_gram11_run32 := by decide +kernel

private theorem box30396_9_gram11_run : box30396_9_gram10_left.bind (run row30396Orientation.signs 48 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba737063ba437592b39295829732763276a1a3616180b160716075b972b9b3a7b0979586928680938263726390637063ba43658276a1a36161808260326071603160) = box30396_9_gram11_run32 :=
  run_from_eq row30396Orientation.signs 32 16 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba737063ba437592b39295829732763276a1a3616180b160716075b972b9b3a7b0979586928680938263726390637063ba43658276a1a36161808260326071603160 box30396_9_gram11_run0_eq (box30396_9_gram11_run32_eq)

def box30396_9_gram11 : Tree 12 := .close 48 0xb285b8757583b873b27387637263b392539287a176a1716071b5b285b8a4ba737063ba437592b39295829732763276a1a3616180b160716075b972b9b3a7b0979586928680938263726390637063ba43658276a1a36161808260326071603160
private theorem box30396_9_gram11_checked : box30396_9_gram11.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box30396_9_gram11_run (by decide +kernel)

private def box30396_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram10_right.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b1607160316075b972b9a3b7b097958653869286b285b8a480938263726390637063ba43b892b3926582973276327132703276a1a361618082603260716031602160))).map Grid.toRows)
private def box30396_9_gram12_run0 : Option (Grid 12) := box30396_9_gram12_run0Rows.map Grid.ofRows
private theorem box30396_9_gram12_run0_eq : (box30396_9_gram10_right.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b1607160316075b972b9a3b7b097958653869286b285b8a480938263726390637063ba43b892b3926582973276327132703276a1a361618082603260716031602160)) = box30396_9_gram12_run0 := by decide +kernel

private def box30396_9_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram12_run0.bind (run row30396Orientation.signs 26 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b160))).map Grid.toRows)
private def box30396_9_gram12_run32 : Option (Grid 12) := box30396_9_gram12_run32Rows.map Grid.ofRows
private theorem box30396_9_gram12_run32_eq : (box30396_9_gram12_run0.bind (run row30396Orientation.signs 26 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b160)) = box30396_9_gram12_run32 := by decide +kernel

private theorem box30396_9_gram12_run : box30396_9_gram10_right.bind (run row30396Orientation.signs 58 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b1607160316075b972b9a3b7b097958653869286b285b8a480938263726390637063ba43b892b3926582973276327132703276a1a361618082603260716031602160) = box30396_9_gram12_run32 :=
  run_from_eq row30396Orientation.signs 32 26 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b1607160316075b972b9a3b7b097958653869286b285b8a480938263726390637063ba43b892b3926582973276327132703276a1a361618082603260716031602160 box30396_9_gram12_run0_eq (box30396_9_gram12_run32_eq)

def box30396_9_gram12 : Tree 12 := .close 58 0xb2737263b392b37276a1716072b971b5b285b8a4ba73756372637063ba436592b3925392958265829732763276a1a3616180b1607160316075b972b9a3b7b097958653869286b285b8a480938263726390637063ba43b892b3926582973276327132703276a1a361618082603260716031602160
private theorem box30396_9_gram12_checked : box30396_9_gram12.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram12_run (by decide +kernel)

def box30396_9_gram10 : Tree 12 := .split 66 0x71b57263706376a1b1907160b097706376a1716071b5706376a17160706376a1b160716071b5706376a1b0517160706376a1b1607160706376a1b051716071b576a1b160716071b576a1b051b1607130b6a4ba435062b632a361b05164803160508671b5b1956592b392b0926582408191806180218072b9928676a38093826390633260 0 6 (53147125649840) box30396_9_gram11 box30396_9_gram12
private theorem box30396_9_gram10_checked : box30396_9_gram10.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box30396_9_gram10_run box30396_9_gram10_left_eq box30396_9_gram10_right_eq box30396_9_gram11_checked box30396_9_gram12_checked

private def box30396_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram9_right.bind (run row30396Orientation.signs 27 0x726376a17132b051713072b9b295b19531602160958650866592b392b092658291806180928621868093826390637063618032607630))).map Grid.toRows)
private def box30396_9_gram13_run0 : Option (Grid 12) := box30396_9_gram13_run0Rows.map Grid.ofRows
private theorem box30396_9_gram13_run0_eq : (box30396_9_gram9_right.bind (run row30396Orientation.signs 27 0x726376a17132b051713072b9b295b19531602160958650866592b392b092658291806180928621868093826390637063618032607630)) = box30396_9_gram13_run0 := by decide +kernel

private theorem box30396_9_gram13_run : box30396_9_gram9_right.bind (run row30396Orientation.signs 27 0x726376a17132b051713072b9b295b19531602160958650866592b392b092658291806180928621868093826390637063618032607630) = box30396_9_gram13_run0 :=
  box30396_9_gram13_run0_eq

private def box30396_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram13_run0 0 0 0 6 (64207587747738) false).map Grid.toRows)
private def box30396_9_gram13_left : Option (Grid 12) := box30396_9_gram13_leftRows.map Grid.ofRows
private theorem box30396_9_gram13_left_eq : splitChild? row30396Orientation.signs box30396_9_gram13_run0 0 0 0 6 (64207587747738) false = box30396_9_gram13_left := by decide +kernel

private def box30396_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram13_run0 0 0 0 6 (64207587747738) true).map Grid.toRows)
private def box30396_9_gram13_right : Option (Grid 12) := box30396_9_gram13_rightRows.map Grid.ofRows
private theorem box30396_9_gram13_right_eq : splitChild? row30396Orientation.signs box30396_9_gram13_run0 0 0 0 6 (64207587747738) true = box30396_9_gram13_right := by decide +kernel

private def box30396_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram13_left.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b295756372637063539295826582763276a16180b160716075b972b9b097958653869286809382637263906370636582b63276327132703276a1618082603260716031602160))).map Grid.toRows)
private def box30396_9_gram14_run0 : Option (Grid 12) := box30396_9_gram14_run0Rows.map Grid.ofRows
private theorem box30396_9_gram14_run0_eq : (box30396_9_gram13_left.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b295756372637063539295826582763276a16180b160716075b972b9b097958653869286809382637263906370636582b63276327132703276a1618082603260716031602160)) = box30396_9_gram14_run0 := by decide +kernel

private def box30396_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram14_run0.bind (run row30396Orientation.signs 11 0xb2737263b392b37276a1716072b971b5b29575637263))).map Grid.toRows)
private def box30396_9_gram14_run32 : Option (Grid 12) := box30396_9_gram14_run32Rows.map Grid.ofRows
private theorem box30396_9_gram14_run32_eq : (box30396_9_gram14_run0.bind (run row30396Orientation.signs 11 0xb2737263b392b37276a1716072b971b5b29575637263)) = box30396_9_gram14_run32 := by decide +kernel

private theorem box30396_9_gram14_run : box30396_9_gram13_left.bind (run row30396Orientation.signs 43 0xb2737263b392b37276a1716072b971b5b295756372637063539295826582763276a16180b160716075b972b9b097958653869286809382637263906370636582b63276327132703276a1618082603260716031602160) = box30396_9_gram14_run32 :=
  run_from_eq row30396Orientation.signs 32 11 0xb2737263b392b37276a1716072b971b5b295756372637063539295826582763276a16180b160716075b972b9b097958653869286809382637263906370636582b63276327132703276a1618082603260716031602160 box30396_9_gram14_run0_eq (box30396_9_gram14_run32_eq)

def box30396_9_gram14 : Tree 12 := .close 43 0xb2737263b392b37276a1716072b971b5b295756372637063539295826582763276a16180b160716075b972b9b097958653869286809382637263906370636582b63276327132703276a1618082603260716031602160
private theorem box30396_9_gram14_checked : box30396_9_gram14.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30396_9_gram14_run (by decide +kernel)

private def box30396_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram13_right.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b3925392b372763287a176a1716071b5b29575637263706376a16180b160713075b9958653869286809382639063706353926582b63276327132b032703276a161808260326031602160))).map Grid.toRows)
private def box30396_9_gram15_run0 : Option (Grid 12) := box30396_9_gram15_run0Rows.map Grid.ofRows
private theorem box30396_9_gram15_run0_eq : (box30396_9_gram13_right.bind (run row30396Orientation.signs 32 0xb285b8757583b873b27387637263b3925392b372763287a176a1716071b5b29575637263706376a16180b160713075b9958653869286809382639063706353926582b63276327132b032703276a161808260326031602160)) = box30396_9_gram15_run0 := by decide +kernel

private def box30396_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram15_run0.bind (run row30396Orientation.signs 12 0xb285b8757583b873b27387637263b3925392b372763287a1))).map Grid.toRows)
private def box30396_9_gram15_run32 : Option (Grid 12) := box30396_9_gram15_run32Rows.map Grid.ofRows
private theorem box30396_9_gram15_run32_eq : (box30396_9_gram15_run0.bind (run row30396Orientation.signs 12 0xb285b8757583b873b27387637263b3925392b372763287a1)) = box30396_9_gram15_run32 := by decide +kernel

private theorem box30396_9_gram15_run : box30396_9_gram13_right.bind (run row30396Orientation.signs 44 0xb285b8757583b873b27387637263b3925392b372763287a176a1716071b5b29575637263706376a16180b160713075b9958653869286809382639063706353926582b63276327132b032703276a161808260326031602160) = box30396_9_gram15_run32 :=
  run_from_eq row30396Orientation.signs 32 12 0xb285b8757583b873b27387637263b3925392b372763287a176a1716071b5b29575637263706376a16180b160713075b9958653869286809382639063706353926582b63276327132b032703276a161808260326031602160 box30396_9_gram15_run0_eq (box30396_9_gram15_run32_eq)

def box30396_9_gram15 : Tree 12 := .close 44 0xb285b8757583b873b27387637263b3925392b372763287a176a1716071b5b29575637263706376a16180b160713075b9958653869286809382639063706353926582b63276327132b032703276a161808260326031602160
private theorem box30396_9_gram15_checked : box30396_9_gram15.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram15_run (by decide +kernel)

def box30396_9_gram13 : Tree 12 := .split 27 0x726376a17132b051713072b9b295b19531602160958650866592b392b092658291806180928621868093826390637063618032607630 0 6 (64207587747738) box30396_9_gram14 box30396_9_gram15
private theorem box30396_9_gram13_checked : box30396_9_gram13.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box30396_9_gram13_run box30396_9_gram13_left_eq box30396_9_gram13_right_eq box30396_9_gram14_checked box30396_9_gram15_checked

def box30396_9_gram9 : Tree 12 := .split 3 0x829370633260 0 6 (58677356698789) box30396_9_gram10 box30396_9_gram13
private theorem box30396_9_gram9_checked : box30396_9_gram9.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30396_9_gram9_run box30396_9_gram9_left_eq box30396_9_gram9_right_eq box30396_9_gram10_checked box30396_9_gram13_checked

def box30396_9_gram1 : Tree 12 := .split 2 0x90866120 0 6 (47616894600892) box30396_9_gram2 box30396_9_gram9
private theorem box30396_9_gram1_checked : box30396_9_gram1.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30396_9_gram1_run box30396_9_gram1_left_eq box30396_9_gram1_right_eq box30396_9_gram2_checked box30396_9_gram9_checked

private def box30396_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram0_right.bind (run row30396Orientation.signs 32 0x6592b3926032a0819286809382633260b095b0639063b39250925062b632603232609286218682636592b39260326180326090868293a063906380637063603232606120))).map Grid.toRows)
private def box30396_9_gram16_run0 : Option (Grid 12) := box30396_9_gram16_run0Rows.map Grid.ofRows
private theorem box30396_9_gram16_run0_eq : (box30396_9_gram0_right.bind (run row30396Orientation.signs 32 0x6592b3926032a0819286809382633260b095b0639063b39250925062b632603232609286218682636592b39260326180326090868293a063906380637063603232606120)) = box30396_9_gram16_run0 := by decide +kernel

private def box30396_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram16_run0.bind (run row30396Orientation.signs 2 0x6592b392))).map Grid.toRows)
private def box30396_9_gram16_run32 : Option (Grid 12) := box30396_9_gram16_run32Rows.map Grid.ofRows
private theorem box30396_9_gram16_run32_eq : (box30396_9_gram16_run0.bind (run row30396Orientation.signs 2 0x6592b392)) = box30396_9_gram16_run32 := by decide +kernel

private theorem box30396_9_gram16_run : box30396_9_gram0_right.bind (run row30396Orientation.signs 34 0x6592b3926032a0819286809382633260b095b0639063b39250925062b632603232609286218682636592b39260326180326090868293a063906380637063603232606120) = box30396_9_gram16_run32 :=
  run_from_eq row30396Orientation.signs 32 2 0x6592b3926032a0819286809382633260b095b0639063b39250925062b632603232609286218682636592b39260326180326090868293a063906380637063603232606120 box30396_9_gram16_run0_eq (box30396_9_gram16_run32_eq)

private def box30396_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram16_run32 0 0 0 6 (85668225243724) false).map Grid.toRows)
private def box30396_9_gram16_left : Option (Grid 12) := box30396_9_gram16_leftRows.map Grid.ofRows
private theorem box30396_9_gram16_left_eq : splitChild? row30396Orientation.signs box30396_9_gram16_run32 0 0 0 6 (85668225243724) false = box30396_9_gram16_left := by decide +kernel

private def box30396_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram16_run32 0 0 0 6 (85668225243724) true).map Grid.toRows)
private def box30396_9_gram16_right : Option (Grid 12) := box30396_9_gram16_rightRows.map Grid.ofRows
private theorem box30396_9_gram16_right_eq : splitChild? row30396Orientation.signs box30396_9_gram16_run32 0 0 0 6 (85668225243724) true = box30396_9_gram16_right := by decide +kernel

private def box30396_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram16_left.bind (run row30396Orientation.signs 30 0x7263b392b092713276a1713072b9b29572635092713276a13160216095866592658271326180713072b9928680938263906332603160216076306120))).map Grid.toRows)
private def box30396_9_gram17_run0 : Option (Grid 12) := box30396_9_gram17_run0Rows.map Grid.ofRows
private theorem box30396_9_gram17_run0_eq : (box30396_9_gram16_left.bind (run row30396Orientation.signs 30 0x7263b392b092713276a1713072b9b29572635092713276a13160216095866592658271326180713072b9928680938263906332603160216076306120)) = box30396_9_gram17_run0 := by decide +kernel

private theorem box30396_9_gram17_run : box30396_9_gram16_left.bind (run row30396Orientation.signs 30 0x7263b392b092713276a1713072b9b29572635092713276a13160216095866592658271326180713072b9928680938263906332603160216076306120) = box30396_9_gram17_run0 :=
  box30396_9_gram17_run0_eq

private def box30396_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram17_run0 0 0 0 6 (77703022020205) false).map Grid.toRows)
private def box30396_9_gram17_left : Option (Grid 12) := box30396_9_gram17_leftRows.map Grid.ofRows
private theorem box30396_9_gram17_left_eq : splitChild? row30396Orientation.signs box30396_9_gram17_run0 0 0 0 6 (77703022020205) false = box30396_9_gram17_left := by decide +kernel

private def box30396_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30396Orientation.signs box30396_9_gram17_run0 0 0 0 6 (77703022020205) true).map Grid.toRows)
private def box30396_9_gram17_right : Option (Grid 12) := box30396_9_gram17_rightRows.map Grid.ofRows
private theorem box30396_9_gram17_right_eq : splitChild? row30396Orientation.signs box30396_9_gram17_run0 0 0 0 6 (77703022020205) true = box30396_9_gram17_right := by decide +kernel

private def box30396_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram17_left.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b8925392958265829732763276a16180ba60a860b160713075b972b9b0979586538692868093b07382637263906370639732b6327632713276a1a06165803260316021606120))).map Grid.toRows)
private def box30396_9_gram18_run0 : Option (Grid 12) := box30396_9_gram18_run0Rows.map Grid.ofRows
private theorem box30396_9_gram18_run0_eq : (box30396_9_gram17_left.bind (run row30396Orientation.signs 32 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b8925392958265829732763276a16180ba60a860b160713075b972b9b0979586538692868093b07382637263906370639732b6327632713276a1a06165803260316021606120)) = box30396_9_gram18_run0 := by decide +kernel

private def box30396_9_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram18_run0.bind (run row30396Orientation.signs 16 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b89253929582))).map Grid.toRows)
private def box30396_9_gram18_run32 : Option (Grid 12) := box30396_9_gram18_run32Rows.map Grid.ofRows
private theorem box30396_9_gram18_run32_eq : (box30396_9_gram18_run0.bind (run row30396Orientation.signs 16 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b89253929582)) = box30396_9_gram18_run32 := by decide +kernel

private theorem box30396_9_gram18_run : box30396_9_gram17_left.bind (run row30396Orientation.signs 48 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b8925392958265829732763276a16180ba60a860b160713075b972b9b0979586538692868093b07382637263906370639732b6327632713276a1a06165803260316021606120) = box30396_9_gram18_run32 :=
  run_from_eq row30396Orientation.signs 32 16 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b8925392958265829732763276a16180ba60a860b160713075b972b9b0979586538692868093b07382637263906370639732b6327632713276a1a06165803260316021606120 box30396_9_gram18_run0_eq (box30396_9_gram18_run32_eq)

def box30396_9_gram18 : Tree 12 := .close 48 0xb2737263b392b37276a1716072b971b5b285b8a4756372637063b8925392958265829732763276a16180ba60a860b160713075b972b9b0979586538692868093b07382637263906370639732b6327632713276a1a06165803260316021606120
private theorem box30396_9_gram18_checked : box30396_9_gram18.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box30396_9_gram18_run (by decide +kernel)

private def box30396_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram17_right.bind (run row30396Orientation.signs 31 0x32b7b285b87387637263b892b392763276a18790713072b99286b285b8a4826372639063b892ba329732703276a1a861a3616180a2608260326031606120))).map Grid.toRows)
private def box30396_9_gram19_run0 : Option (Grid 12) := box30396_9_gram19_run0Rows.map Grid.ofRows
private theorem box30396_9_gram19_run0_eq : (box30396_9_gram17_right.bind (run row30396Orientation.signs 31 0x32b7b285b87387637263b892b392763276a18790713072b99286b285b8a4826372639063b892ba329732703276a1a861a3616180a2608260326031606120)) = box30396_9_gram19_run0 := by decide +kernel

private theorem box30396_9_gram19_run : box30396_9_gram17_right.bind (run row30396Orientation.signs 31 0x32b7b285b87387637263b892b392763276a18790713072b99286b285b8a4826372639063b892ba329732703276a1a861a3616180a2608260326031606120) = box30396_9_gram19_run0 :=
  box30396_9_gram19_run0_eq

def box30396_9_gram19 : Tree 12 := .close 31 0x32b7b285b87387637263b892b392763276a18790713072b99286b285b8a4826372639063b892ba329732703276a1a861a3616180a2608260326031606120
private theorem box30396_9_gram19_checked : box30396_9_gram19.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram19_run (by decide +kernel)

def box30396_9_gram17 : Tree 12 := .split 30 0x7263b392b092713276a1713072b9b29572635092713276a13160216095866592658271326180713072b9928680938263906332603160216076306120 0 6 (77703022020205) box30396_9_gram18 box30396_9_gram19
private theorem box30396_9_gram17_checked : box30396_9_gram17.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box30396_9_gram17_run box30396_9_gram17_left_eq box30396_9_gram17_right_eq box30396_9_gram18_checked box30396_9_gram19_checked

private def box30396_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram16_right.bind (run row30396Orientation.signs 32 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a260326081603160b8507630713061203120b09792862186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120))).map Grid.toRows)
private def box30396_9_gram20_run0 : Option (Grid 12) := box30396_9_gram20_run0Rows.map Grid.ofRows
private theorem box30396_9_gram20_run0_eq : (box30396_9_gram16_right.bind (run row30396Orientation.signs 32 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a260326081603160b8507630713061203120b09792862186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120)) = box30396_9_gram20_run0 := by decide +kernel

private def box30396_9_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram20_run0.bind (run row30396Orientation.signs 32 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a26032608160))).map Grid.toRows)
private def box30396_9_gram20_run32 : Option (Grid 12) := box30396_9_gram20_run32Rows.map Grid.ofRows
private theorem box30396_9_gram20_run32_eq : (box30396_9_gram20_run0.bind (run row30396Orientation.signs 32 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a26032608160)) = box30396_9_gram20_run32 := by decide +kernel

private def box30396_9_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30396_9_gram20_run32.bind (run row30396Orientation.signs 2 0xb285b873))).map Grid.toRows)
private def box30396_9_gram20_run64 : Option (Grid 12) := box30396_9_gram20_run64Rows.map Grid.ofRows
private theorem box30396_9_gram20_run64_eq : (box30396_9_gram20_run32.bind (run row30396Orientation.signs 2 0xb285b873)) = box30396_9_gram20_run64 := by decide +kernel

private theorem box30396_9_gram20_run : box30396_9_gram16_right.bind (run row30396Orientation.signs 66 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a260326081603160b8507630713061203120b09792862186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120) = box30396_9_gram20_run64 :=
  run_from_eq row30396Orientation.signs 32 34 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a260326081603160b8507630713061203120b09792862186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120 box30396_9_gram20_run0_eq (run_from_eq row30396Orientation.signs 32 2 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a26032608160 box30396_9_gram20_run32_eq (box30396_9_gram20_run64_eq))

def box30396_9_gram20 : Tree 12 := .close 66 0xb285b873b2738763826372638792b392b3729732763276a13260b8507130612072b9b0979286b285b8a48263726390635092ba32603276a1a861a3616180a260326081603160b8507630713061203120b09792862186b095b285b8a48093b073826390637063b892b3925062ba326032a861a361a06150616180a2608260326031606120
private theorem box30396_9_gram20_checked : box30396_9_gram20.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box30396_9_gram20_run (by decide +kernel)

def box30396_9_gram16 : Tree 12 := .split 34 0x6592b3926032a0819286809382633260b095b0639063b39250925062b632603232609286218682636592b39260326180326090868293a063906380637063603232606120 0 6 (85668225243724) box30396_9_gram17 box30396_9_gram20
private theorem box30396_9_gram16_checked : box30396_9_gram16.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30396_9_gram16_run box30396_9_gram16_left_eq box30396_9_gram16_right_eq box30396_9_gram17_checked box30396_9_gram20_checked

def box30396_9_gram0 : Tree 12 := .split 8 0x6032326075b9b697a384a26372637063 0 6 (69737818796687) box30396_9_gram1 box30396_9_gram16
private theorem box30396_9_gram0_checked : box30396_9_gram0.checkToFrom row30396Orientation.signs (fun _ => false) box30396_9_start = true :=
  Tree.checkToFrom_split_eq box30396_9_gram0_run box30396_9_gram0_left_eq box30396_9_gram0_right_eq box30396_9_gram1_checked box30396_9_gram16_checked

def box30396_9 : CoherenceTree 12 := .box box30396_9_gram0

theorem box30396_9_checked : box30396_9.withAngles row30396Pattern row30396Orientation.signs row30396Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30396Pattern) (s := row30396Orientation.signs) (cuts := row30396Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box30396_9_gram0)
    box30396_9_start_eq box30396_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
