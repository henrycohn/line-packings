module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box8291_6_start : Option (Grid 12) := box8291_6_startRows.map Grid.ofRows
private theorem box8291_6_start_eq : (some (angleStart row8291Pattern row8291Cuts (206004498580110, 206373934487043))) = box8291_6_start := by decide +kernel

private def box8291_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_start.bind (run row8291Orientation.signs 12 0x70314021321087a9b4a892a682a651a4a86471438341a041))).map Grid.toRows)
private def box8291_6_gram0_run0 : Option (Grid 12) := box8291_6_gram0_run0Rows.map Grid.ofRows
private theorem box8291_6_gram0_run0_eq : (box8291_6_start.bind (run row8291Orientation.signs 12 0x70314021321087a9b4a892a682a651a4a86471438341a041)) = box8291_6_gram0_run0 := by decide +kernel

private theorem box8291_6_gram0_run : box8291_6_start.bind (run row8291Orientation.signs 12 0x70314021321087a9b4a892a682a651a4a86471438341a041) = box8291_6_gram0_run0 :=
  box8291_6_gram0_run0_eq

private def box8291_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram0_run0 0 0 0 6 (113219021286510) false).map Grid.toRows)
private def box8291_6_gram0_left : Option (Grid 12) := box8291_6_gram0_leftRows.map Grid.ofRows
private theorem box8291_6_gram0_left_eq : splitChild? row8291Orientation.signs box8291_6_gram0_run0 0 0 0 6 (113219021286510) false = box8291_6_gram0_left := by decide +kernel

private def box8291_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram0_run0 0 0 0 6 (113219021286510) true).map Grid.toRows)
private def box8291_6_gram0_right : Option (Grid 12) := box8291_6_gram0_rightRows.map Grid.ofRows
private theorem box8291_6_gram0_right_eq : splitChild? row8291Orientation.signs box8291_6_gram0_run0 0 0 0 6 (113219021286510) true = box8291_6_gram0_right := by decide +kernel

private theorem box8291_6_gram1_run : box8291_6_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_6_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_6_gram0_left

private def box8291_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram0_left 0 0 0 4 (79199230906519) false).map Grid.toRows)
private def box8291_6_gram1_left : Option (Grid 12) := box8291_6_gram1_leftRows.map Grid.ofRows
private theorem box8291_6_gram1_left_eq : splitChild? row8291Orientation.signs box8291_6_gram0_left 0 0 0 4 (79199230906519) false = box8291_6_gram1_left := by decide +kernel

private def box8291_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram0_left 0 0 0 4 (79199230906519) true).map Grid.toRows)
private def box8291_6_gram1_right : Option (Grid 12) := box8291_6_gram1_rightRows.map Grid.ofRows
private theorem box8291_6_gram1_right_eq : splitChild? row8291Orientation.signs box8291_6_gram0_left 0 0 0 4 (79199230906519) true = box8291_6_gram1_right := by decide +kernel

private def box8291_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_6_gram2_run0 : Option (Grid 12) := box8291_6_gram2_run0Rows.map Grid.ofRows
private theorem box8291_6_gram2_run0_eq : (box8291_6_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_6_gram2_run0 := by decide +kernel

private theorem box8291_6_gram2_run : box8291_6_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_6_gram2_run0 :=
  box8291_6_gram2_run0_eq

private def box8291_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram2_run0 0 0 0 6 (66641564686244) false).map Grid.toRows)
private def box8291_6_gram2_left : Option (Grid 12) := box8291_6_gram2_leftRows.map Grid.ofRows
private theorem box8291_6_gram2_left_eq : splitChild? row8291Orientation.signs box8291_6_gram2_run0 0 0 0 6 (66641564686244) false = box8291_6_gram2_left := by decide +kernel

private def box8291_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram2_run0 0 0 0 6 (66641564686244) true).map Grid.toRows)
private def box8291_6_gram2_right : Option (Grid 12) := box8291_6_gram2_rightRows.map Grid.ofRows
private theorem box8291_6_gram2_right_eq : splitChild? row8291Orientation.signs box8291_6_gram2_run0 0 0 0 6 (66641564686244) true = box8291_6_gram2_right := by decide +kernel

private def box8291_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram2_left.bind (run row8291Orientation.signs 5 0xa610a098a08680949064))).map Grid.toRows)
private def box8291_6_gram3_run0 : Option (Grid 12) := box8291_6_gram3_run0Rows.map Grid.ofRows
private theorem box8291_6_gram3_run0_eq : (box8291_6_gram2_left.bind (run row8291Orientation.signs 5 0xa610a098a08680949064)) = box8291_6_gram3_run0 := by decide +kernel

private theorem box8291_6_gram3_run : box8291_6_gram2_left.bind (run row8291Orientation.signs 5 0xa610a098a08680949064) = box8291_6_gram3_run0 :=
  box8291_6_gram3_run0_eq

def box8291_6_gram3 : Tree 12 := .close 5 0xa610a098a08680949064
private theorem box8291_6_gram3_checked : box8291_6_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_6_gram3_run (by decide +kernel)

private def box8291_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062))).map Grid.toRows)
private def box8291_6_gram4_run0 : Option (Grid 12) := box8291_6_gram4_run0Rows.map Grid.ofRows
private theorem box8291_6_gram4_run0_eq : (box8291_6_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062)) = box8291_6_gram4_run0 := by decide +kernel

private theorem box8291_6_gram4_run : box8291_6_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062) = box8291_6_gram4_run0 :=
  box8291_6_gram4_run0_eq

private def box8291_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram4_run0 0 0 0 4 (49631669496248) false).map Grid.toRows)
private def box8291_6_gram4_left : Option (Grid 12) := box8291_6_gram4_leftRows.map Grid.ofRows
private theorem box8291_6_gram4_left_eq : splitChild? row8291Orientation.signs box8291_6_gram4_run0 0 0 0 4 (49631669496248) false = box8291_6_gram4_left := by decide +kernel

private def box8291_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram4_run0 0 0 0 4 (49631669496248) true).map Grid.toRows)
private def box8291_6_gram4_right : Option (Grid 12) := box8291_6_gram4_rightRows.map Grid.ofRows
private theorem box8291_6_gram4_right_eq : splitChild? row8291Orientation.signs box8291_6_gram4_run0 0 0 0 4 (49631669496248) true = box8291_6_gram4_right := by decide +kernel

private def box8291_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram4_left.bind (run row8291Orientation.signs 22 0x631063a860a86184a361803163a0a3808130a320831083a680a6a064a361a3206320a0848064804132404310))).map Grid.toRows)
private def box8291_6_gram5_run0 : Option (Grid 12) := box8291_6_gram5_run0Rows.map Grid.ofRows
private theorem box8291_6_gram5_run0_eq : (box8291_6_gram4_left.bind (run row8291Orientation.signs 22 0x631063a860a86184a361803163a0a3808130a320831083a680a6a064a361a3206320a0848064804132404310)) = box8291_6_gram5_run0 := by decide +kernel

private theorem box8291_6_gram5_run : box8291_6_gram4_left.bind (run row8291Orientation.signs 22 0x631063a860a86184a361803163a0a3808130a320831083a680a6a064a361a3206320a0848064804132404310) = box8291_6_gram5_run0 :=
  box8291_6_gram5_run0_eq

def box8291_6_gram5 : Tree 12 := .close 22 0x631063a860a86184a361803163a0a3808130a320831083a680a6a064a361a3206320a0848064804132404310
private theorem box8291_6_gram5_checked : box8291_6_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_6_gram5_run (by decide +kernel)

private def box8291_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram4_right.bind (run row8291Orientation.signs 13 0x6140613063206310409690869084608480646341804132404310))).map Grid.toRows)
private def box8291_6_gram6_run0 : Option (Grid 12) := box8291_6_gram6_run0Rows.map Grid.ofRows
private theorem box8291_6_gram6_run0_eq : (box8291_6_gram4_right.bind (run row8291Orientation.signs 13 0x6140613063206310409690869084608480646341804132404310)) = box8291_6_gram6_run0 := by decide +kernel

private theorem box8291_6_gram6_run : box8291_6_gram4_right.bind (run row8291Orientation.signs 13 0x6140613063206310409690869084608480646341804132404310) = box8291_6_gram6_run0 :=
  box8291_6_gram6_run0_eq

def box8291_6_gram6 : Tree 12 := .close 13 0x6140613063206310409690869084608480646341804132404310
private theorem box8291_6_gram6_checked : box8291_6_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram6_run (by decide +kernel)

def box8291_6_gram4 : Tree 12 := .split 2 0x80a68062 0 4 (49631669496248) box8291_6_gram5 box8291_6_gram6
private theorem box8291_6_gram4_checked : box8291_6_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_6_gram4_run box8291_6_gram4_left_eq box8291_6_gram4_right_eq box8291_6_gram5_checked box8291_6_gram6_checked

def box8291_6_gram2 : Tree 12 := .split 2 0x90418041 0 6 (66641564686244) box8291_6_gram3 box8291_6_gram4
private theorem box8291_6_gram2_checked : box8291_6_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram2_run box8291_6_gram2_left_eq box8291_6_gram2_right_eq box8291_6_gram3_checked box8291_6_gram4_checked

private def box8291_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram1_right.bind (run row8291Orientation.signs 32 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a582945074724354a29142904292618041729032402140a286908642a570434031431090a880a68296a286a0868294926140312140431060a890a4804140314310))).map Grid.toRows)
private def box8291_6_gram7_run0 : Option (Grid 12) := box8291_6_gram7_run0Rows.map Grid.ofRows
private theorem box8291_6_gram7_run0_eq : (box8291_6_gram1_right.bind (run row8291Orientation.signs 32 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a582945074724354a29142904292618041729032402140a286908642a570434031431090a880a68296a286a0868294926140312140431060a890a4804140314310)) = box8291_6_gram7_run0 := by decide +kernel

private def box8291_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram7_run0.bind (run row8291Orientation.signs 18 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a5))).map Grid.toRows)
private def box8291_6_gram7_run32 : Option (Grid 12) := box8291_6_gram7_run32Rows.map Grid.ofRows
private theorem box8291_6_gram7_run32_eq : (box8291_6_gram7_run0.bind (run row8291Orientation.signs 18 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a5)) = box8291_6_gram7_run32 := by decide +kernel

private theorem box8291_6_gram7_run : box8291_6_gram1_right.bind (run row8291Orientation.signs 50 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a582945074724354a29142904292618041729032402140a286908642a570434031431090a880a68296a286a0868294926140312140431060a890a4804140314310) = box8291_6_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 18 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a582945074724354a29142904292618041729032402140a286908642a570434031431090a880a68296a286a0868294926140312140431060a890a4804140314310 box8291_6_gram7_run0_eq (box8291_6_gram7_run32_eq)

def box8291_6_gram7 : Tree 12 := .close 50 0x50a8a098509885b795a454a250a280927542926190618790754060988096a286908642a582945074724354a29142904292618041729032402140a286908642a570434031431090a880a68296a286a0868294926140312140431060a890a4804140314310
private theorem box8291_6_gram7_checked : box8291_6_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram7_run (by decide +kernel)

def box8291_6_gram1 : Tree 12 := .split 0 0x0 0 4 (79199230906519) box8291_6_gram2 box8291_6_gram7
private theorem box8291_6_gram1_checked : box8291_6_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram1_run box8291_6_gram1_left_eq box8291_6_gram1_right_eq box8291_6_gram2_checked box8291_6_gram7_checked

private def box8291_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram0_right.bind (run row8291Orientation.signs 1 0x4061))).map Grid.toRows)
private def box8291_6_gram8_run0 : Option (Grid 12) := box8291_6_gram8_run0Rows.map Grid.ofRows
private theorem box8291_6_gram8_run0_eq : (box8291_6_gram0_right.bind (run row8291Orientation.signs 1 0x4061)) = box8291_6_gram8_run0 := by decide +kernel

private theorem box8291_6_gram8_run : box8291_6_gram0_right.bind (run row8291Orientation.signs 1 0x4061) = box8291_6_gram8_run0 :=
  box8291_6_gram8_run0_eq

private def box8291_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram8_run0 0 0 0 4 (76303220445738) false).map Grid.toRows)
private def box8291_6_gram8_left : Option (Grid 12) := box8291_6_gram8_leftRows.map Grid.ofRows
private theorem box8291_6_gram8_left_eq : splitChild? row8291Orientation.signs box8291_6_gram8_run0 0 0 0 4 (76303220445738) false = box8291_6_gram8_left := by decide +kernel

private def box8291_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram8_run0 0 0 0 4 (76303220445738) true).map Grid.toRows)
private def box8291_6_gram8_right : Option (Grid 12) := box8291_6_gram8_rightRows.map Grid.ofRows
private theorem box8291_6_gram8_right_eq : splitChild? row8291Orientation.signs box8291_6_gram8_run0 0 0 0 4 (76303220445738) true = box8291_6_gram8_right := by decide +kernel

private theorem box8291_6_gram9_run : box8291_6_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_6_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_6_gram8_left

private def box8291_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram8_left 0 0 0 6 (159796477886776) false).map Grid.toRows)
private def box8291_6_gram9_left : Option (Grid 12) := box8291_6_gram9_leftRows.map Grid.ofRows
private theorem box8291_6_gram9_left_eq : splitChild? row8291Orientation.signs box8291_6_gram8_left 0 0 0 6 (159796477886776) false = box8291_6_gram9_left := by decide +kernel

private def box8291_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram8_left 0 0 0 6 (159796477886776) true).map Grid.toRows)
private def box8291_6_gram9_right : Option (Grid 12) := box8291_6_gram9_rightRows.map Grid.ofRows
private theorem box8291_6_gram9_right_eq : splitChild? row8291Orientation.signs box8291_6_gram8_left 0 0 0 6 (159796477886776) true = box8291_6_gram9_right := by decide +kernel

private def box8291_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram9_left.bind (run row8291Orientation.signs 1 0x9062))).map Grid.toRows)
private def box8291_6_gram10_run0 : Option (Grid 12) := box8291_6_gram10_run0Rows.map Grid.ofRows
private theorem box8291_6_gram10_run0_eq : (box8291_6_gram9_left.bind (run row8291Orientation.signs 1 0x9062)) = box8291_6_gram10_run0 := by decide +kernel

private theorem box8291_6_gram10_run : box8291_6_gram9_left.bind (run row8291Orientation.signs 1 0x9062) = box8291_6_gram10_run0 :=
  box8291_6_gram10_run0_eq

private def box8291_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram10_run0 0 0 0 4 (48183664265858) false).map Grid.toRows)
private def box8291_6_gram10_left : Option (Grid 12) := box8291_6_gram10_leftRows.map Grid.ofRows
private theorem box8291_6_gram10_left_eq : splitChild? row8291Orientation.signs box8291_6_gram10_run0 0 0 0 4 (48183664265858) false = box8291_6_gram10_left := by decide +kernel

private def box8291_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram10_run0 0 0 0 4 (48183664265858) true).map Grid.toRows)
private def box8291_6_gram10_right : Option (Grid 12) := box8291_6_gram10_rightRows.map Grid.ofRows
private theorem box8291_6_gram10_right_eq : splitChild? row8291Orientation.signs box8291_6_gram10_run0 0 0 0 4 (48183664265858) true = box8291_6_gram10_right := by decide +kernel

private def box8291_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram10_left.bind (run row8291Orientation.signs 6 0x7031213090a4714332404310))).map Grid.toRows)
private def box8291_6_gram11_run0 : Option (Grid 12) := box8291_6_gram11_run0Rows.map Grid.ofRows
private theorem box8291_6_gram11_run0_eq : (box8291_6_gram10_left.bind (run row8291Orientation.signs 6 0x7031213090a4714332404310)) = box8291_6_gram11_run0 := by decide +kernel

private theorem box8291_6_gram11_run : box8291_6_gram10_left.bind (run row8291Orientation.signs 6 0x7031213090a4714332404310) = box8291_6_gram11_run0 :=
  box8291_6_gram11_run0_eq

private def box8291_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram11_run0 0 0 0 6 (136507749586643) false).map Grid.toRows)
private def box8291_6_gram11_left : Option (Grid 12) := box8291_6_gram11_leftRows.map Grid.ofRows
private theorem box8291_6_gram11_left_eq : splitChild? row8291Orientation.signs box8291_6_gram11_run0 0 0 0 6 (136507749586643) false = box8291_6_gram11_left := by decide +kernel

private def box8291_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram11_run0 0 0 0 6 (136507749586643) true).map Grid.toRows)
private def box8291_6_gram11_right : Option (Grid 12) := box8291_6_gram11_rightRows.map Grid.ofRows
private theorem box8291_6_gram11_right_eq : splitChild? row8291Orientation.signs box8291_6_gram11_run0 0 0 0 6 (136507749586643) true = box8291_6_gram11_right := by decide +kernel

private def box8291_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram11_left.bind (run row8291Orientation.signs 16 0x87a970a650a276a97698a740874080a68296a2868294a06492619260a0969064))).map Grid.toRows)
private def box8291_6_gram12_run0 : Option (Grid 12) := box8291_6_gram12_run0Rows.map Grid.ofRows
private theorem box8291_6_gram12_run0_eq : (box8291_6_gram11_left.bind (run row8291Orientation.signs 16 0x87a970a650a276a97698a740874080a68296a2868294a06492619260a0969064)) = box8291_6_gram12_run0 := by decide +kernel

private theorem box8291_6_gram12_run : box8291_6_gram11_left.bind (run row8291Orientation.signs 16 0x87a970a650a276a97698a740874080a68296a2868294a06492619260a0969064) = box8291_6_gram12_run0 :=
  box8291_6_gram12_run0_eq

private def box8291_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram12_run0 0 0 0 4 (34123886175918) false).map Grid.toRows)
private def box8291_6_gram12_left : Option (Grid 12) := box8291_6_gram12_leftRows.map Grid.ofRows
private theorem box8291_6_gram12_left_eq : splitChild? row8291Orientation.signs box8291_6_gram12_run0 0 0 0 4 (34123886175918) false = box8291_6_gram12_left := by decide +kernel

private def box8291_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram12_run0 0 0 0 4 (34123886175918) true).map Grid.toRows)
private def box8291_6_gram12_right : Option (Grid 12) := box8291_6_gram12_rightRows.map Grid.ofRows
private theorem box8291_6_gram12_right_eq : splitChild? row8291Orientation.signs box8291_6_gram12_run0 0 0 0 4 (34123886175918) true = box8291_6_gram12_right := by decide +kernel

private def box8291_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram12_left.bind (run row8291Orientation.signs 32 0x207672b5b2a56074b2737542b342703154a0ba80b48074607640b2407240324072307130b098b08780a6a286a07690a4a0647064b0737043b342426032404310))).map Grid.toRows)
private def box8291_6_gram13_run0 : Option (Grid 12) := box8291_6_gram13_run0Rows.map Grid.ofRows
private theorem box8291_6_gram13_run0_eq : (box8291_6_gram12_left.bind (run row8291Orientation.signs 32 0x207672b5b2a56074b2737542b342703154a0ba80b48074607640b2407240324072307130b098b08780a6a286a07690a4a0647064b0737043b342426032404310)) = box8291_6_gram13_run0 := by decide +kernel

private theorem box8291_6_gram13_run : box8291_6_gram12_left.bind (run row8291Orientation.signs 32 0x207672b5b2a56074b2737542b342703154a0ba80b48074607640b2407240324072307130b098b08780a6a286a07690a4a0647064b0737043b342426032404310) = box8291_6_gram13_run0 :=
  box8291_6_gram13_run0_eq

def box8291_6_gram13 : Tree 12 := .close 32 0x207672b5b2a56074b2737542b342703154a0ba80b48074607640b2407240324072307130b098b08780a6a286a07690a4a0647064b0737043b342426032404310
private theorem box8291_6_gram13_checked : box8291_6_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box8291_6_gram13_run (by decide +kernel)

private def box8291_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram12_right.bind (run row8291Orientation.signs 7 0x7640743070969084907470434310))).map Grid.toRows)
private def box8291_6_gram14_run0 : Option (Grid 12) := box8291_6_gram14_run0Rows.map Grid.ofRows
private theorem box8291_6_gram14_run0_eq : (box8291_6_gram12_right.bind (run row8291Orientation.signs 7 0x7640743070969084907470434310)) = box8291_6_gram14_run0 := by decide +kernel

private theorem box8291_6_gram14_run : box8291_6_gram12_right.bind (run row8291Orientation.signs 7 0x7640743070969084907470434310) = box8291_6_gram14_run0 :=
  box8291_6_gram14_run0_eq

def box8291_6_gram14 : Tree 12 := .close 7 0x7640743070969084907470434310
private theorem box8291_6_gram14_checked : box8291_6_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram14_run (by decide +kernel)

def box8291_6_gram12 : Tree 12 := .split 16 0x87a970a650a276a97698a740874080a68296a2868294a06492619260a0969064 0 4 (34123886175918) box8291_6_gram13 box8291_6_gram14
private theorem box8291_6_gram12_checked : box8291_6_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram12_run box8291_6_gram12_left_eq box8291_6_gram12_right_eq box8291_6_gram13_checked box8291_6_gram14_checked

private def box8291_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram11_right.bind (run row8291Orientation.signs 14 0xa28682408062824080628240806282969261926080a6a06490625062))).map Grid.toRows)
private def box8291_6_gram15_run0 : Option (Grid 12) := box8291_6_gram15_run0Rows.map Grid.ofRows
private theorem box8291_6_gram15_run0_eq : (box8291_6_gram11_right.bind (run row8291Orientation.signs 14 0xa28682408062824080628240806282969261926080a6a06490625062)) = box8291_6_gram15_run0 := by decide +kernel

private theorem box8291_6_gram15_run : box8291_6_gram11_right.bind (run row8291Orientation.signs 14 0xa28682408062824080628240806282969261926080a6a06490625062) = box8291_6_gram15_run0 :=
  box8291_6_gram15_run0_eq

private def box8291_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram15_run0 0 0 0 4 (34123886175918) false).map Grid.toRows)
private def box8291_6_gram15_left : Option (Grid 12) := box8291_6_gram15_leftRows.map Grid.ofRows
private theorem box8291_6_gram15_left_eq : splitChild? row8291Orientation.signs box8291_6_gram15_run0 0 0 0 4 (34123886175918) false = box8291_6_gram15_left := by decide +kernel

private def box8291_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram15_run0 0 0 0 4 (34123886175918) true).map Grid.toRows)
private def box8291_6_gram15_right : Option (Grid 12) := box8291_6_gram15_rightRows.map Grid.ofRows
private theorem box8291_6_gram15_right_eq : splitChild? row8291Orientation.signs box8291_6_gram15_run0 0 0 0 4 (34123886175918) true = box8291_6_gram15_right := by decide +kernel

private def box8291_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram15_left.bind (run row8291Orientation.signs 25 0x74507540542075b850a885b750a285a054a0754087a980a6a286a06454a250a2a7408240a098a28690848064704382404310))).map Grid.toRows)
private def box8291_6_gram16_run0 : Option (Grid 12) := box8291_6_gram16_run0Rows.map Grid.ofRows
private theorem box8291_6_gram16_run0_eq : (box8291_6_gram15_left.bind (run row8291Orientation.signs 25 0x74507540542075b850a885b750a285a054a0754087a980a6a286a06454a250a2a7408240a098a28690848064704382404310)) = box8291_6_gram16_run0 := by decide +kernel

private theorem box8291_6_gram16_run : box8291_6_gram15_left.bind (run row8291Orientation.signs 25 0x74507540542075b850a885b750a285a054a0754087a980a6a286a06454a250a2a7408240a098a28690848064704382404310) = box8291_6_gram16_run0 :=
  box8291_6_gram16_run0_eq

def box8291_6_gram16 : Tree 12 := .close 25 0x74507540542075b850a885b750a285a054a0754087a980a6a286a06454a250a2a7408240a098a28690848064704382404310
private theorem box8291_6_gram16_checked : box8291_6_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box8291_6_gram16_run (by decide +kernel)

private def box8291_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram15_right.bind (run row8291Orientation.signs 32 0x54a3547375a253a25472a372a752a3527432754053407240324053b7a397a28672b5b2a542a55074b24354a250a2a792b342754072407230b3978296a2868294a0945074b243704354a2b342934290429261324021404310))).map Grid.toRows)
private def box8291_6_gram17_run0 : Option (Grid 12) := box8291_6_gram17_run0Rows.map Grid.ofRows
private theorem box8291_6_gram17_run0_eq : (box8291_6_gram15_right.bind (run row8291Orientation.signs 32 0x54a3547375a253a25472a372a752a3527432754053407240324053b7a397a28672b5b2a542a55074b24354a250a2a792b342754072407230b3978296a2868294a0945074b243704354a2b342934290429261324021404310)) = box8291_6_gram17_run0 := by decide +kernel

private def box8291_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram17_run0.bind (run row8291Orientation.signs 12 0x54a3547375a253a25472a372a752a3527432754053407240))).map Grid.toRows)
private def box8291_6_gram17_run32 : Option (Grid 12) := box8291_6_gram17_run32Rows.map Grid.ofRows
private theorem box8291_6_gram17_run32_eq : (box8291_6_gram17_run0.bind (run row8291Orientation.signs 12 0x54a3547375a253a25472a372a752a3527432754053407240)) = box8291_6_gram17_run32 := by decide +kernel

private theorem box8291_6_gram17_run : box8291_6_gram15_right.bind (run row8291Orientation.signs 44 0x54a3547375a253a25472a372a752a3527432754053407240324053b7a397a28672b5b2a542a55074b24354a250a2a792b342754072407230b3978296a2868294a0945074b243704354a2b342934290429261324021404310) = box8291_6_gram17_run32 :=
  run_from_eq row8291Orientation.signs 32 12 0x54a3547375a253a25472a372a752a3527432754053407240324053b7a397a28672b5b2a542a55074b24354a250a2a792b342754072407230b3978296a2868294a0945074b243704354a2b342934290429261324021404310 box8291_6_gram17_run0_eq (box8291_6_gram17_run32_eq)

def box8291_6_gram17 : Tree 12 := .close 44 0x54a3547375a253a25472a372a752a3527432754053407240324053b7a397a28672b5b2a542a55074b24354a250a2a792b342754072407230b3978296a2868294a0945074b243704354a2b342934290429261324021404310
private theorem box8291_6_gram17_checked : box8291_6_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram17_run (by decide +kernel)

def box8291_6_gram15 : Tree 12 := .split 14 0xa28682408062824080628240806282969261926080a6a06490625062 0 4 (34123886175918) box8291_6_gram16 box8291_6_gram17
private theorem box8291_6_gram15_checked : box8291_6_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_6_gram15_run box8291_6_gram15_left_eq box8291_6_gram15_right_eq box8291_6_gram16_checked box8291_6_gram17_checked

def box8291_6_gram11 : Tree 12 := .split 6 0x7031213090a4714332404310 0 6 (136507749586643) box8291_6_gram12 box8291_6_gram15
private theorem box8291_6_gram11_checked : box8291_6_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram11_run box8291_6_gram11_left_eq box8291_6_gram11_right_eq box8291_6_gram12_checked box8291_6_gram15_checked

private def box8291_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram10_right.bind (run row8291Orientation.signs 31 0x605265a850a8a09885b7507454a29042754087a942a5507454a250a2a792806272407230a098a28682949084704380629042829192618041324021404310))).map Grid.toRows)
private def box8291_6_gram18_run0 : Option (Grid 12) := box8291_6_gram18_run0Rows.map Grid.ofRows
private theorem box8291_6_gram18_run0_eq : (box8291_6_gram10_right.bind (run row8291Orientation.signs 31 0x605265a850a8a09885b7507454a29042754087a942a5507454a250a2a792806272407230a098a28682949084704380629042829192618041324021404310)) = box8291_6_gram18_run0 := by decide +kernel

private theorem box8291_6_gram18_run : box8291_6_gram10_right.bind (run row8291Orientation.signs 31 0x605265a850a8a09885b7507454a29042754087a942a5507454a250a2a792806272407230a098a28682949084704380629042829192618041324021404310) = box8291_6_gram18_run0 :=
  box8291_6_gram18_run0_eq

def box8291_6_gram18 : Tree 12 := .close 31 0x605265a850a8a09885b7507454a29042754087a942a5507454a250a2a792806272407230a098a28682949084704380629042829192618041324021404310
private theorem box8291_6_gram18_checked : box8291_6_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram18_run (by decide +kernel)

def box8291_6_gram10 : Tree 12 := .split 1 0x9062 0 4 (48183664265858) box8291_6_gram11 box8291_6_gram18
private theorem box8291_6_gram10_checked : box8291_6_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram10_run box8291_6_gram10_left_eq box8291_6_gram10_right_eq box8291_6_gram11_checked box8291_6_gram18_checked

private def box8291_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram9_right.bind (run row8291Orientation.signs 32 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310a286928642a582948094a28642a590628290a2869286809450a290628290a0984096a28692868094906282909286809490628290926080949084906280a6a064))).map Grid.toRows)
private def box8291_6_gram19_run0 : Option (Grid 12) := box8291_6_gram19_run0Rows.map Grid.ofRows
private theorem box8291_6_gram19_run0_eq : (box8291_6_gram9_right.bind (run row8291Orientation.signs 32 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310a286928642a582948094a28642a590628290a2869286809450a290628290a0984096a28692868094906282909286809490628290926080949084906280a6a064)) = box8291_6_gram19_run0 := by decide +kernel

private def box8291_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram19_run0.bind (run row8291Orientation.signs 32 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310))).map Grid.toRows)
private def box8291_6_gram19_run32 : Option (Grid 12) := box8291_6_gram19_run32Rows.map Grid.ofRows
private theorem box8291_6_gram19_run32_eq : (box8291_6_gram19_run0.bind (run row8291Orientation.signs 32 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310)) = box8291_6_gram19_run32 := by decide +kernel

private def box8291_6_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram19_run32.bind (run row8291Orientation.signs 29 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240))).map Grid.toRows)
private def box8291_6_gram19_run64 : Option (Grid 12) := box8291_6_gram19_run64Rows.map Grid.ofRows
private theorem box8291_6_gram19_run64_eq : (box8291_6_gram19_run32.bind (run row8291Orientation.signs 29 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240)) = box8291_6_gram19_run64 := by decide +kernel

private theorem box8291_6_gram19_run : box8291_6_gram9_right.bind (run row8291Orientation.signs 93 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310a286928642a582948094a28642a590628290a2869286809450a290628290a0984096a28692868094906282909286809490628290926080949084906280a6a064) = box8291_6_gram19_run64 :=
  run_from_eq row8291Orientation.signs 32 61 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310a286928642a582948094a28642a590628290a2869286809450a290628290a0984096a28692868094906282909286809490628290926080949084906280a6a064 box8291_6_gram19_run0_eq (run_from_eq row8291Orientation.signs 32 29 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310 box8291_6_gram19_run32_eq (box8291_6_gram19_run64_eq))

private def box8291_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram19_run64 0 0 0 4 (36685422720885) false).map Grid.toRows)
private def box8291_6_gram19_left : Option (Grid 12) := box8291_6_gram19_leftRows.map Grid.ofRows
private theorem box8291_6_gram19_left_eq : splitChild? row8291Orientation.signs box8291_6_gram19_run64 0 0 0 4 (36685422720885) false = box8291_6_gram19_left := by decide +kernel

private def box8291_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_6_gram19_run64 0 0 0 4 (36685422720885) true).map Grid.toRows)
private def box8291_6_gram19_right : Option (Grid 12) := box8291_6_gram19_rightRows.map Grid.ofRows
private theorem box8291_6_gram19_right_eq : splitChild? row8291Orientation.signs box8291_6_gram19_run64 0 0 0 4 (36685422720885) true = box8291_6_gram19_right := by decide +kernel

private def box8291_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram19_left.bind (run row8291Orientation.signs 16 0x745254a072407430432042a550747054704354a27542a0425042723043204310))).map Grid.toRows)
private def box8291_6_gram20_run0 : Option (Grid 12) := box8291_6_gram20_run0Rows.map Grid.ofRows
private theorem box8291_6_gram20_run0_eq : (box8291_6_gram19_left.bind (run row8291Orientation.signs 16 0x745254a072407430432042a550747054704354a27542a0425042723043204310)) = box8291_6_gram20_run0 := by decide +kernel

private theorem box8291_6_gram20_run : box8291_6_gram19_left.bind (run row8291Orientation.signs 16 0x745254a072407430432042a550747054704354a27542a0425042723043204310) = box8291_6_gram20_run0 :=
  box8291_6_gram20_run0_eq

def box8291_6_gram20 : Tree 12 := .close 16 0x745254a072407430432042a550747054704354a27542a0425042723043204310
private theorem box8291_6_gram20_checked : box8291_6_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box8291_6_gram20_run (by decide +kernel)

private def box8291_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram19_right.bind (run row8291Orientation.signs 7 0x5473754354a25342534032404310))).map Grid.toRows)
private def box8291_6_gram21_run0 : Option (Grid 12) := box8291_6_gram21_run0Rows.map Grid.ofRows
private theorem box8291_6_gram21_run0_eq : (box8291_6_gram19_right.bind (run row8291Orientation.signs 7 0x5473754354a25342534032404310)) = box8291_6_gram21_run0 := by decide +kernel

private theorem box8291_6_gram21_run : box8291_6_gram19_right.bind (run row8291Orientation.signs 7 0x5473754354a25342534032404310) = box8291_6_gram21_run0 :=
  box8291_6_gram21_run0_eq

def box8291_6_gram21 : Tree 12 := .close 7 0x5473754354a25342534032404310
private theorem box8291_6_gram21_checked : box8291_6_gram21.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram21_run (by decide +kernel)

def box8291_6_gram19 : Tree 12 := .split 93 0x53b7a28642a582647054724354a240627542b342504243217540824032402130a286b2a542a582947264724354a2806240626042504243218240724032402130a28642a5705454a2806250427290754082403240a286829454a280624062604250427031829042a58294714354a2906280626042829053204310a286928642a582948094a28642a590628290a2869286809450a290628290a0984096a28692868094906282909286809490628290926080949084906280a6a064 0 4 (36685422720885) box8291_6_gram20 box8291_6_gram21
private theorem box8291_6_gram19_checked : box8291_6_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_6_gram19_run box8291_6_gram19_left_eq box8291_6_gram19_right_eq box8291_6_gram20_checked box8291_6_gram21_checked

def box8291_6_gram9 : Tree 12 := .split 0 0x0 0 6 (159796477886776) box8291_6_gram10 box8291_6_gram19
private theorem box8291_6_gram9_checked : box8291_6_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_6_gram9_run box8291_6_gram9_left_eq box8291_6_gram9_right_eq box8291_6_gram10_checked box8291_6_gram19_checked

private def box8291_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram8_right.bind (run row8291Orientation.signs 32 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b34291425142604292617540324021404310b487b387a286b2a542a590848374507454a250a28041403187908290729083404310a2868294908470439261804140312140431080949062604240314310))).map Grid.toRows)
private def box8291_6_gram22_run0 : Option (Grid 12) := box8291_6_gram22_run0Rows.map Grid.ofRows
private theorem box8291_6_gram22_run0_eq : (box8291_6_gram8_right.bind (run row8291Orientation.signs 32 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b34291425142604292617540324021404310b487b387a286b2a542a590848374507454a250a28041403187908290729083404310a2868294908470439261804140312140431080949062604240314310)) = box8291_6_gram22_run0 := by decide +kernel

private def box8291_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram22_run0.bind (run row8291Orientation.signs 32 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b3429142514260429261754032402140))).map Grid.toRows)
private def box8291_6_gram22_run32 : Option (Grid 12) := box8291_6_gram22_run32Rows.map Grid.ofRows
private theorem box8291_6_gram22_run32_eq : (box8291_6_gram22_run0.bind (run row8291Orientation.signs 32 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b3429142514260429261754032402140)) = box8291_6_gram22_run32 := by decide +kernel

private def box8291_6_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_6_gram22_run32.bind (run row8291Orientation.signs 3 0x6521519065a9))).map Grid.toRows)
private def box8291_6_gram22_run64 : Option (Grid 12) := box8291_6_gram22_run64Rows.map Grid.ofRows
private theorem box8291_6_gram22_run64_eq : (box8291_6_gram22_run32.bind (run row8291Orientation.signs 3 0x6521519065a9)) = box8291_6_gram22_run64 := by decide +kernel

private theorem box8291_6_gram22_run : box8291_6_gram8_right.bind (run row8291Orientation.signs 67 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b34291425142604292617540324021404310b487b387a286b2a542a590848374507454a250a28041403187908290729083404310a2868294908470439261804140312140431080949062604240314310) = box8291_6_gram22_run64 :=
  run_from_eq row8291Orientation.signs 32 35 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b34291425142604292617540324021404310b487b387a286b2a542a590848374507454a250a28041403187908290729083404310a2868294908470439261804140312140431080949062604240314310 box8291_6_gram22_run0_eq (run_from_eq row8291Orientation.signs 32 3 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b3429142514260429261754032402140 box8291_6_gram22_run32_eq (box8291_6_gram22_run64_eq))

def box8291_6_gram22 : Tree 12 := .close 67 0x6521519065a995a865a8519885b750a295427542914251429261952187902140a28672b5b2a542a595a48294b2437243704354a28062b34291425142604292617540324021404310b487b387a286b2a542a590848374507454a250a28041403187908290729083404310a2868294908470439261804140312140431080949062604240314310
private theorem box8291_6_gram22_checked : box8291_6_gram22.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_6_gram22_run (by decide +kernel)

def box8291_6_gram8 : Tree 12 := .split 1 0x4061 0 4 (76303220445738) box8291_6_gram9 box8291_6_gram22
private theorem box8291_6_gram8_checked : box8291_6_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_6_gram8_run box8291_6_gram8_left_eq box8291_6_gram8_right_eq box8291_6_gram9_checked box8291_6_gram22_checked

def box8291_6_gram0 : Tree 12 := .split 12 0x70314021321087a9b4a892a682a651a4a86471438341a041 0 6 (113219021286510) box8291_6_gram1 box8291_6_gram8
private theorem box8291_6_gram0_checked : box8291_6_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_6_start = true :=
  Tree.checkToFrom_split_eq box8291_6_gram0_run box8291_6_gram0_left_eq box8291_6_gram0_right_eq box8291_6_gram1_checked box8291_6_gram8_checked

def box8291_6 : CoherenceTree 12 := .box box8291_6_gram0

theorem box8291_6_checked : box8291_6.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box8291_6_gram0)
    box8291_6_start_eq box8291_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
