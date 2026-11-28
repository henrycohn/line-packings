module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11145Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11145 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11145_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11145Pattern row11145Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11145_0_start : Option (Grid 12) := box11145_0_startRows.map Grid.ofRows
private theorem box11145_0_start_eq : (some (angleStart row11145Pattern row11145Cuts (203787883138514, 204157319045446))) = box11145_0_start := by decide +kernel

private def box11145_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_start.bind (run row11145Orientation.signs 7 0x321093879241214097a8a897b176))).map Grid.toRows)
private def box11145_0_gram0_run0 : Option (Grid 12) := box11145_0_gram0_run0Rows.map Grid.ofRows
private theorem box11145_0_gram0_run0_eq : (box11145_0_start.bind (run row11145Orientation.signs 7 0x321093879241214097a8a897b176)) = box11145_0_gram0_run0 := by decide +kernel

private theorem box11145_0_gram0_run : box11145_0_start.bind (run row11145Orientation.signs 7 0x321093879241214097a8a897b176) = box11145_0_gram0_run0 :=
  box11145_0_gram0_run0_eq

private def box11145_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram0_run0 0 0 4 7 (-111320701832466) false).map Grid.toRows)
private def box11145_0_gram0_left : Option (Grid 12) := box11145_0_gram0_leftRows.map Grid.ofRows
private theorem box11145_0_gram0_left_eq : splitChild? row11145Orientation.signs box11145_0_gram0_run0 0 0 4 7 (-111320701832466) false = box11145_0_gram0_left := by decide +kernel

private def box11145_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram0_run0 0 0 4 7 (-111320701832466) true).map Grid.toRows)
private def box11145_0_gram0_right : Option (Grid 12) := box11145_0_gram0_rightRows.map Grid.ofRows
private theorem box11145_0_gram0_right_eq : splitChild? row11145Orientation.signs box11145_0_gram0_run0 0 0 4 7 (-111320701832466) true = box11145_0_gram0_right := by decide +kernel

private def box11145_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram0_left.bind (run row11145Orientation.signs 1 0xb497))).map Grid.toRows)
private def box11145_0_gram1_run0 : Option (Grid 12) := box11145_0_gram1_run0Rows.map Grid.ofRows
private theorem box11145_0_gram1_run0_eq : (box11145_0_gram0_left.bind (run row11145Orientation.signs 1 0xb497)) = box11145_0_gram1_run0 := by decide +kernel

private theorem box11145_0_gram1_run : box11145_0_gram0_left.bind (run row11145Orientation.signs 1 0xb497) = box11145_0_gram1_run0 :=
  box11145_0_gram1_run0_eq

private def box11145_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram1_run0 0 0 3 4 (76511093463573) false).map Grid.toRows)
private def box11145_0_gram1_left : Option (Grid 12) := box11145_0_gram1_leftRows.map Grid.ofRows
private theorem box11145_0_gram1_left_eq : splitChild? row11145Orientation.signs box11145_0_gram1_run0 0 0 3 4 (76511093463573) false = box11145_0_gram1_left := by decide +kernel

private def box11145_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram1_run0 0 0 3 4 (76511093463573) true).map Grid.toRows)
private def box11145_0_gram1_right : Option (Grid 12) := box11145_0_gram1_rightRows.map Grid.ofRows
private theorem box11145_0_gram1_right_eq : splitChild? row11145Orientation.signs box11145_0_gram1_run0 0 0 3 4 (76511093463573) true = box11145_0_gram1_right := by decide +kernel

private def box11145_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram1_left.bind (run row11145Orientation.signs 3 0x214074834031))).map Grid.toRows)
private def box11145_0_gram2_run0 : Option (Grid 12) := box11145_0_gram2_run0Rows.map Grid.ofRows
private theorem box11145_0_gram2_run0_eq : (box11145_0_gram1_left.bind (run row11145Orientation.signs 3 0x214074834031)) = box11145_0_gram2_run0 := by decide +kernel

private theorem box11145_0_gram2_run : box11145_0_gram1_left.bind (run row11145Orientation.signs 3 0x214074834031) = box11145_0_gram2_run0 :=
  box11145_0_gram2_run0_eq

private def box11145_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram2_run0 0 0 4 7 (-148156068100486) false).map Grid.toRows)
private def box11145_0_gram2_left : Option (Grid 12) := box11145_0_gram2_leftRows.map Grid.ofRows
private theorem box11145_0_gram2_left_eq : splitChild? row11145Orientation.signs box11145_0_gram2_run0 0 0 4 7 (-148156068100486) false = box11145_0_gram2_left := by decide +kernel

private def box11145_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram2_run0 0 0 4 7 (-148156068100486) true).map Grid.toRows)
private def box11145_0_gram2_right : Option (Grid 12) := box11145_0_gram2_rightRows.map Grid.ofRows
private theorem box11145_0_gram2_right_eq : splitChild? row11145Orientation.signs box11145_0_gram2_run0 0 0 4 7 (-148156068100486) true = box11145_0_gram2_right := by decide +kernel

private def box11145_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741))).map Grid.toRows)
private def box11145_0_gram3_run0 : Option (Grid 12) := box11145_0_gram3_run0Rows.map Grid.ofRows
private theorem box11145_0_gram3_run0_eq : (box11145_0_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741)) = box11145_0_gram3_run0 := by decide +kernel

private theorem box11145_0_gram3_run : box11145_0_gram2_left.bind (run row11145Orientation.signs 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741) = box11145_0_gram3_run0 :=
  box11145_0_gram3_run0_eq

def box11145_0_gram3 : Tree 12 := .close 17 0x312032942194938792b69783b271924196a7b197938796a4b194a674937491749741
private theorem box11145_0_gram3_checked : box11145_0_gram3.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box11145_0_gram3_run (by decide +kernel)

private def box11145_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram2_right.bind (run row11145Orientation.signs 4 0x96bab194a6749174))).map Grid.toRows)
private def box11145_0_gram4_run0 : Option (Grid 12) := box11145_0_gram4_run0Rows.map Grid.ofRows
private theorem box11145_0_gram4_run0_eq : (box11145_0_gram2_right.bind (run row11145Orientation.signs 4 0x96bab194a6749174)) = box11145_0_gram4_run0 := by decide +kernel

private theorem box11145_0_gram4_run : box11145_0_gram2_right.bind (run row11145Orientation.signs 4 0x96bab194a6749174) = box11145_0_gram4_run0 :=
  box11145_0_gram4_run0_eq

private def box11145_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram4_run0 0 0 3 4 (45060485768741) false).map Grid.toRows)
private def box11145_0_gram4_left : Option (Grid 12) := box11145_0_gram4_leftRows.map Grid.ofRows
private theorem box11145_0_gram4_left_eq : splitChild? row11145Orientation.signs box11145_0_gram4_run0 0 0 3 4 (45060485768741) false = box11145_0_gram4_left := by decide +kernel

private def box11145_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram4_run0 0 0 3 4 (45060485768741) true).map Grid.toRows)
private def box11145_0_gram4_right : Option (Grid 12) := box11145_0_gram4_rightRows.map Grid.ofRows
private theorem box11145_0_gram4_right_eq : splitChild? row11145Orientation.signs box11145_0_gram4_run0 0 0 3 4 (45060485768741) true = box11145_0_gram4_right := by decide +kernel

private def box11145_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram4_left.bind (run row11145Orientation.signs 32 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b27172a996a793874286b194978392438243914384629342938742869783824384629342924192b642868243b271213072a38273a243324072a482648473a2434031))).map Grid.toRows)
private def box11145_0_gram5_run0 : Option (Grid 12) := box11145_0_gram5_run0Rows.map Grid.ofRows
private theorem box11145_0_gram5_run0_eq : (box11145_0_gram4_left.bind (run row11145Orientation.signs 32 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b27172a996a793874286b194978392438243914384629342938742869783824384629342924192b642868243b271213072a38273a243324072a482648473a2434031)) = box11145_0_gram5_run0 := by decide +kernel

private def box11145_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram5_run0.bind (run row11145Orientation.signs 27 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b271))).map Grid.toRows)
private def box11145_0_gram5_run32 : Option (Grid 12) := box11145_0_gram5_run32Rows.map Grid.ofRows
private theorem box11145_0_gram5_run32_eq : (box11145_0_gram5_run0.bind (run row11145Orientation.signs 27 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b271)) = box11145_0_gram5_run32 := by decide +kernel

private theorem box11145_0_gram5_run : box11145_0_gram4_left.bind (run row11145Orientation.signs 59 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b27172a996a793874286b194978392438243914384629342938742869783824384629342924192b642868243b271213072a38273a243324072a482648473a2434031) = box11145_0_gram5_run32 :=
  run_from_eq row11145Orientation.signs 32 27 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b27172a996a793874286b194978392438243914384629342938742869783824384629342924192b642868243b271213072a38273a243324072a482648473a2434031 box11145_0_gram5_run0_eq (box11145_0_gram5_run32_eq)

def box11145_0_gram5 : Tree 12 := .close 59 0xa273a24372434392321021b7b197938792b6b1942194726497839243914396429342b27172a996a7938792b69783924396429342b27172a996a793874286b194978392438243914384629342938742869783824384629342924192b642868243b271213072a38273a243324072a482648473a2434031
private theorem box11145_0_gram5_checked : box11145_0_gram5.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box11145_0_gram5_run (by decide +kernel)

private def box11145_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram4_right.bind (run row11145Orientation.signs 10 0x4083804284328240324082308264847340313240))).map Grid.toRows)
private def box11145_0_gram6_run0 : Option (Grid 12) := box11145_0_gram6_run0Rows.map Grid.ofRows
private theorem box11145_0_gram6_run0_eq : (box11145_0_gram4_right.bind (run row11145Orientation.signs 10 0x4083804284328240324082308264847340313240)) = box11145_0_gram6_run0 := by decide +kernel

private theorem box11145_0_gram6_run : box11145_0_gram4_right.bind (run row11145Orientation.signs 10 0x4083804284328240324082308264847340313240) = box11145_0_gram6_run0 :=
  box11145_0_gram6_run0_eq

def box11145_0_gram6 : Tree 12 := .close 10 0x4083804284328240324082308264847340313240
private theorem box11145_0_gram6_checked : box11145_0_gram6.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11145_0_gram6_run (by decide +kernel)

def box11145_0_gram4 : Tree 12 := .split 4 0x96bab194a6749174 3 4 (45060485768741) box11145_0_gram5 box11145_0_gram6
private theorem box11145_0_gram4_checked : box11145_0_gram4.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11145_0_gram4_run box11145_0_gram4_left_eq box11145_0_gram4_right_eq box11145_0_gram5_checked box11145_0_gram6_checked

def box11145_0_gram2 : Tree 12 := .split 3 0x214074834031 4 7 (-148156068100486) box11145_0_gram3 box11145_0_gram4
private theorem box11145_0_gram2_checked : box11145_0_gram2.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11145_0_gram2_run box11145_0_gram2_left_eq box11145_0_gram2_right_eq box11145_0_gram3_checked box11145_0_gram4_checked

private def box11145_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram1_right.bind (run row11145Orientation.signs 2 0x73989374))).map Grid.toRows)
private def box11145_0_gram7_run0 : Option (Grid 12) := box11145_0_gram7_run0Rows.map Grid.ofRows
private theorem box11145_0_gram7_run0_eq : (box11145_0_gram1_right.bind (run row11145Orientation.signs 2 0x73989374)) = box11145_0_gram7_run0 := by decide +kernel

private theorem box11145_0_gram7_run : box11145_0_gram1_right.bind (run row11145Orientation.signs 2 0x73989374) = box11145_0_gram7_run0 :=
  box11145_0_gram7_run0_eq

def box11145_0_gram7 : Tree 12 := .close 2 0x73989374
private theorem box11145_0_gram7_checked : box11145_0_gram7.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box11145_0_gram7_run (by decide +kernel)

def box11145_0_gram1 : Tree 12 := .split 1 0xb497 3 4 (76511093463573) box11145_0_gram2 box11145_0_gram7
private theorem box11145_0_gram1_checked : box11145_0_gram1.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11145_0_gram1_run box11145_0_gram1_left_eq box11145_0_gram1_right_eq box11145_0_gram2_checked box11145_0_gram7_checked

private def box11145_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram0_right.bind (run row11145Orientation.signs 2 0xb4a772a4))).map Grid.toRows)
private def box11145_0_gram8_run0 : Option (Grid 12) := box11145_0_gram8_run0Rows.map Grid.ofRows
private theorem box11145_0_gram8_run0_eq : (box11145_0_gram0_right.bind (run row11145Orientation.signs 2 0xb4a772a4)) = box11145_0_gram8_run0 := by decide +kernel

private theorem box11145_0_gram8_run : box11145_0_gram0_right.bind (run row11145Orientation.signs 2 0xb4a772a4) = box11145_0_gram8_run0 :=
  box11145_0_gram8_run0_eq

private def box11145_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram8_run0 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11145_0_gram8_left : Option (Grid 12) := box11145_0_gram8_leftRows.map Grid.ofRows
private theorem box11145_0_gram8_left_eq : splitChild? row11145Orientation.signs box11145_0_gram8_run0 0 0 3 4 (98629372087334) false = box11145_0_gram8_left := by decide +kernel

private def box11145_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram8_run0 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11145_0_gram8_right : Option (Grid 12) := box11145_0_gram8_rightRows.map Grid.ofRows
private theorem box11145_0_gram8_right_eq : splitChild? row11145Orientation.signs box11145_0_gram8_run0 0 0 3 4 (98629372087334) true = box11145_0_gram8_right := by decide +kernel

private def box11145_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031))).map Grid.toRows)
private def box11145_0_gram9_run0 : Option (Grid 12) := box11145_0_gram9_run0Rows.map Grid.ofRows
private theorem box11145_0_gram9_run0_eq : (box11145_0_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031)) = box11145_0_gram9_run0 := by decide +kernel

private theorem box11145_0_gram9_run : box11145_0_gram8_left.bind (run row11145Orientation.signs 3 0x321021404031) = box11145_0_gram9_run0 :=
  box11145_0_gram9_run0_eq

private def box11145_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram9_run0 0 0 4 7 (-68426998372666) false).map Grid.toRows)
private def box11145_0_gram9_left : Option (Grid 12) := box11145_0_gram9_leftRows.map Grid.ofRows
private theorem box11145_0_gram9_left_eq : splitChild? row11145Orientation.signs box11145_0_gram9_run0 0 0 4 7 (-68426998372666) false = box11145_0_gram9_left := by decide +kernel

private def box11145_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11145Orientation.signs box11145_0_gram9_run0 0 0 4 7 (-68426998372666) true).map Grid.toRows)
private def box11145_0_gram9_right : Option (Grid 12) := box11145_0_gram9_rightRows.map Grid.ofRows
private theorem box11145_0_gram9_right_eq : splitChild? row11145Orientation.signs box11145_0_gram9_run0 0 0 4 7 (-68426998372666) true = box11145_0_gram9_right := by decide +kernel

private def box11145_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram9_left.bind (run row11145Orientation.signs 27 0x726172412130321032a9938792b6b274217497837261213032a9938797839387978393879783934292b692a396bab2a6a276a6747264))).map Grid.toRows)
private def box11145_0_gram10_run0 : Option (Grid 12) := box11145_0_gram10_run0Rows.map Grid.ofRows
private theorem box11145_0_gram10_run0_eq : (box11145_0_gram9_left.bind (run row11145Orientation.signs 27 0x726172412130321032a9938792b6b274217497837261213032a9938797839387978393879783934292b692a396bab2a6a276a6747264)) = box11145_0_gram10_run0 := by decide +kernel

private theorem box11145_0_gram10_run : box11145_0_gram9_left.bind (run row11145Orientation.signs 27 0x726172412130321032a9938792b6b274217497837261213032a9938797839387978393879783934292b692a396bab2a6a276a6747264) = box11145_0_gram10_run0 :=
  box11145_0_gram10_run0_eq

def box11145_0_gram10 : Tree 12 := .close 27 0x726172412130321032a9938792b6b274217497837261213032a9938797839387978393879783934292b692a396bab2a6a276a6747264
private theorem box11145_0_gram10_checked : box11145_0_gram10.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box11145_0_gram10_run (by decide +kernel)

private def box11145_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram9_right.bind (run row11145Orientation.signs 2 0xb2a6a674))).map Grid.toRows)
private def box11145_0_gram11_run0 : Option (Grid 12) := box11145_0_gram11_run0Rows.map Grid.ofRows
private theorem box11145_0_gram11_run0_eq : (box11145_0_gram9_right.bind (run row11145Orientation.signs 2 0xb2a6a674)) = box11145_0_gram11_run0 := by decide +kernel

private theorem box11145_0_gram11_run : box11145_0_gram9_right.bind (run row11145Orientation.signs 2 0xb2a6a674) = box11145_0_gram11_run0 :=
  box11145_0_gram11_run0_eq

def box11145_0_gram11 : Tree 12 := .close 2 0xb2a6a674
private theorem box11145_0_gram11_checked : box11145_0_gram11.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box11145_0_gram11_run (by decide +kernel)

def box11145_0_gram9 : Tree 12 := .split 3 0x321021404031 4 7 (-68426998372666) box11145_0_gram10 box11145_0_gram11
private theorem box11145_0_gram9_checked : box11145_0_gram9.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box11145_0_gram9_run box11145_0_gram9_left_eq box11145_0_gram9_right_eq box11145_0_gram10_checked box11145_0_gram11_checked

private def box11145_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11145_0_gram8_right.bind (run row11145Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11145_0_gram12_run0 : Option (Grid 12) := box11145_0_gram12_run0Rows.map Grid.ofRows
private theorem box11145_0_gram12_run0_eq : (box11145_0_gram8_right.bind (run row11145Orientation.signs 1 0x3041)) = box11145_0_gram12_run0 := by decide +kernel

private theorem box11145_0_gram12_run : box11145_0_gram8_right.bind (run row11145Orientation.signs 1 0x3041) = box11145_0_gram12_run0 :=
  box11145_0_gram12_run0_eq

def box11145_0_gram12 : Tree 12 := .close 1 0x3041
private theorem box11145_0_gram12_checked : box11145_0_gram12.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box11145_0_gram12_run (by decide +kernel)

def box11145_0_gram8 : Tree 12 := .split 2 0xb4a772a4 3 4 (98629372087334) box11145_0_gram9 box11145_0_gram12
private theorem box11145_0_gram8_checked : box11145_0_gram8.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box11145_0_gram8_run box11145_0_gram8_left_eq box11145_0_gram8_right_eq box11145_0_gram9_checked box11145_0_gram12_checked

def box11145_0_gram0 : Tree 12 := .split 7 0x321093879241214097a8a897b176 4 7 (-111320701832466) box11145_0_gram1 box11145_0_gram8
private theorem box11145_0_gram0_checked : box11145_0_gram0.checkToFrom row11145Orientation.signs (fun _ => false) box11145_0_start = true :=
  Tree.checkToFrom_split_eq box11145_0_gram0_run box11145_0_gram0_left_eq box11145_0_gram0_right_eq box11145_0_gram1_checked box11145_0_gram8_checked

def box11145_0 : CoherenceTree 12 := .box box11145_0_gram0

theorem box11145_0_checked : box11145_0.withAngles row11145Pattern row11145Orientation.signs row11145Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11145Pattern) (s := row11145Orientation.signs) (cuts := row11145Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11145_0_gram0)
    box11145_0_start_eq box11145_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
