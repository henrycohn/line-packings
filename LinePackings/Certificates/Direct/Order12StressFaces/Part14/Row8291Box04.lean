module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 8291 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box8291_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row8291Pattern row8291Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box8291_4_start : Option (Grid 12) := box8291_4_startRows.map Grid.ofRows
private theorem box8291_4_start_eq : (some (angleStart row8291Pattern row8291Cuts (205265626766245, 205635062673177))) = box8291_4_start := by decide +kernel

private def box8291_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_start.bind (run row8291Orientation.signs 15 0x703140212140321087a9b4a854a892a675b451a4b184a86471438341a041))).map Grid.toRows)
private def box8291_4_gram0_run0 : Option (Grid 12) := box8291_4_gram0_run0Rows.map Grid.ofRows
private theorem box8291_4_gram0_run0_eq : (box8291_4_start.bind (run row8291Orientation.signs 15 0x703140212140321087a9b4a854a892a675b451a4b184a86471438341a041)) = box8291_4_gram0_run0 := by decide +kernel

private theorem box8291_4_gram0_run : box8291_4_start.bind (run row8291Orientation.signs 15 0x703140212140321087a9b4a854a892a675b451a4b184a86471438341a041) = box8291_4_gram0_run0 :=
  box8291_4_gram0_run0_eq

private def box8291_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram0_run0 0 0 0 6 (111770001300543) false).map Grid.toRows)
private def box8291_4_gram0_left : Option (Grid 12) := box8291_4_gram0_leftRows.map Grid.ofRows
private theorem box8291_4_gram0_left_eq : splitChild? row8291Orientation.signs box8291_4_gram0_run0 0 0 0 6 (111770001300543) false = box8291_4_gram0_left := by decide +kernel

private def box8291_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram0_run0 0 0 0 6 (111770001300543) true).map Grid.toRows)
private def box8291_4_gram0_right : Option (Grid 12) := box8291_4_gram0_rightRows.map Grid.ofRows
private theorem box8291_4_gram0_right_eq : splitChild? row8291Orientation.signs box8291_4_gram0_run0 0 0 0 6 (111770001300543) true = box8291_4_gram0_right := by decide +kernel

private theorem box8291_4_gram1_run : box8291_4_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_4_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_4_gram0_left

private def box8291_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram0_left 0 0 0 4 (78329575373334) false).map Grid.toRows)
private def box8291_4_gram1_left : Option (Grid 12) := box8291_4_gram1_leftRows.map Grid.ofRows
private theorem box8291_4_gram1_left_eq : splitChild? row8291Orientation.signs box8291_4_gram0_left 0 0 0 4 (78329575373334) false = box8291_4_gram1_left := by decide +kernel

private def box8291_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram0_left 0 0 0 4 (78329575373334) true).map Grid.toRows)
private def box8291_4_gram1_right : Option (Grid 12) := box8291_4_gram1_rightRows.map Grid.ofRows
private theorem box8291_4_gram1_right_eq : splitChild? row8291Orientation.signs box8291_4_gram0_left 0 0 0 4 (78329575373334) true = box8291_4_gram1_right := by decide +kernel

private def box8291_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_4_gram2_run0 : Option (Grid 12) := box8291_4_gram2_run0Rows.map Grid.ofRows
private theorem box8291_4_gram2_run0_eq : (box8291_4_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_4_gram2_run0 := by decide +kernel

private theorem box8291_4_gram2_run : box8291_4_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_4_gram2_run0 :=
  box8291_4_gram2_run0_eq

private def box8291_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram2_run0 0 0 0 6 (64837470614226) false).map Grid.toRows)
private def box8291_4_gram2_left : Option (Grid 12) := box8291_4_gram2_leftRows.map Grid.ofRows
private theorem box8291_4_gram2_left_eq : splitChild? row8291Orientation.signs box8291_4_gram2_run0 0 0 0 6 (64837470614226) false = box8291_4_gram2_left := by decide +kernel

private def box8291_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram2_run0 0 0 0 6 (64837470614226) true).map Grid.toRows)
private def box8291_4_gram2_right : Option (Grid 12) := box8291_4_gram2_rightRows.map Grid.ofRows
private theorem box8291_4_gram2_right_eq : splitChild? row8291Orientation.signs box8291_4_gram2_run0 0 0 0 6 (64837470614226) true = box8291_4_gram2_right := by decide +kernel

private def box8291_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064))).map Grid.toRows)
private def box8291_4_gram3_run0 : Option (Grid 12) := box8291_4_gram3_run0Rows.map Grid.ofRows
private theorem box8291_4_gram3_run0_eq : (box8291_4_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064)) = box8291_4_gram3_run0 := by decide +kernel

private theorem box8291_4_gram3_run : box8291_4_gram2_left.bind (run row8291Orientation.signs 4 0x40a6a096a0869064) = box8291_4_gram3_run0 :=
  box8291_4_gram3_run0_eq

def box8291_4_gram3 : Tree 12 := .close 4 0x40a6a096a0869064
private theorem box8291_4_gram3_checked : box8291_4_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_4_gram3_run (by decide +kernel)

private def box8291_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram2_right.bind (run row8291Orientation.signs 8 0xa09880a6a09690619064908480a68062))).map Grid.toRows)
private def box8291_4_gram4_run0 : Option (Grid 12) := box8291_4_gram4_run0Rows.map Grid.ofRows
private theorem box8291_4_gram4_run0_eq : (box8291_4_gram2_right.bind (run row8291Orientation.signs 8 0xa09880a6a09690619064908480a68062)) = box8291_4_gram4_run0 := by decide +kernel

private theorem box8291_4_gram4_run : box8291_4_gram2_right.bind (run row8291Orientation.signs 8 0xa09880a6a09690619064908480a68062) = box8291_4_gram4_run0 :=
  box8291_4_gram4_run0_eq

private def box8291_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram4_run0 0 0 0 4 (48117257650622) false).map Grid.toRows)
private def box8291_4_gram4_left : Option (Grid 12) := box8291_4_gram4_leftRows.map Grid.ofRows
private theorem box8291_4_gram4_left_eq : splitChild? row8291Orientation.signs box8291_4_gram4_run0 0 0 0 4 (48117257650622) false = box8291_4_gram4_left := by decide +kernel

private def box8291_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram4_run0 0 0 0 4 (48117257650622) true).map Grid.toRows)
private def box8291_4_gram4_right : Option (Grid 12) := box8291_4_gram4_rightRows.map Grid.ofRows
private theorem box8291_4_gram4_right_eq : splitChild? row8291Orientation.signs box8291_4_gram4_run0 0 0 0 4 (48117257650622) true = box8291_4_gram4_right := by decide +kernel

private def box8291_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram4_left.bind (run row8291Orientation.signs 17 0x631063a861a4a36183a063a0a380a140a3206320a31060a880a6a064804132404310))).map Grid.toRows)
private def box8291_4_gram5_run0 : Option (Grid 12) := box8291_4_gram5_run0Rows.map Grid.ofRows
private theorem box8291_4_gram5_run0_eq : (box8291_4_gram4_left.bind (run row8291Orientation.signs 17 0x631063a861a4a36183a063a0a380a140a3206320a31060a880a6a064804132404310)) = box8291_4_gram5_run0 := by decide +kernel

private theorem box8291_4_gram5_run : box8291_4_gram4_left.bind (run row8291Orientation.signs 17 0x631063a861a4a36183a063a0a380a140a3206320a31060a880a6a064804132404310) = box8291_4_gram5_run0 :=
  box8291_4_gram5_run0_eq

def box8291_4_gram5 : Tree 12 := .close 17 0x631063a861a4a36183a063a0a380a140a3206320a31060a880a6a064804132404310
private theorem box8291_4_gram5_checked : box8291_4_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_4_gram5_run (by decide +kernel)

private def box8291_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140))).map Grid.toRows)
private def box8291_4_gram6_run0 : Option (Grid 12) := box8291_4_gram6_run0Rows.map Grid.ofRows
private theorem box8291_4_gram6_run0_eq : (box8291_4_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140)) = box8291_4_gram6_run0 := by decide +kernel

private theorem box8291_4_gram6_run : box8291_4_gram4_right.bind (run row8291Orientation.signs 4 0xa064a061a041a140) = box8291_4_gram6_run0 :=
  box8291_4_gram6_run0_eq

def box8291_4_gram6 : Tree 12 := .close 4 0xa064a061a041a140
private theorem box8291_4_gram6_checked : box8291_4_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram6_run (by decide +kernel)

def box8291_4_gram4 : Tree 12 := .split 8 0xa09880a6a09690619064908480a68062 0 4 (48117257650622) box8291_4_gram5 box8291_4_gram6
private theorem box8291_4_gram4_checked : box8291_4_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_4_gram4_run box8291_4_gram4_left_eq box8291_4_gram4_right_eq box8291_4_gram5_checked box8291_4_gram6_checked

def box8291_4_gram2 : Tree 12 := .split 2 0x90418041 0 6 (64837470614226) box8291_4_gram3 box8291_4_gram4
private theorem box8291_4_gram2_checked : box8291_4_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_4_gram2_run box8291_4_gram2_left_eq box8291_4_gram2_right_eq box8291_4_gram3_checked box8291_4_gram4_checked

private def box8291_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram1_right.bind (run row8291Orientation.signs 32 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a2904292619061804140318790219043103210b38783a6a28690868294704390429261a34180414031879083402140723063104310321090a860a880a6a08660a49084b07470436341a041804140314310))).map Grid.toRows)
private def box8291_4_gram7_run0 : Option (Grid 12) := box8291_4_gram7_run0Rows.map Grid.ofRows
private theorem box8291_4_gram7_run0_eq : (box8291_4_gram1_right.bind (run row8291Orientation.signs 32 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a2904292619061804140318790219043103210b38783a6a28690868294704390429261a34180414031879083402140723063104310321090a860a880a6a08660a49084b07470436341a041804140314310)) = box8291_4_gram7_run0 := by decide +kernel

private def box8291_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram7_run0.bind (run row8291Orientation.signs 32 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a290429261906180414031879021904310))).map Grid.toRows)
private def box8291_4_gram7_run32 : Option (Grid 12) := box8291_4_gram7_run32Rows.map Grid.ofRows
private theorem box8291_4_gram7_run32_eq : (box8291_4_gram7_run0.bind (run row8291Orientation.signs 32 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a290429261906180414031879021904310)) = box8291_4_gram7_run32 := by decide +kernel

private def box8291_4_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram7_run32.bind (run row8291Orientation.signs 2 0x80b77043))).map Grid.toRows)
private def box8291_4_gram7_run64 : Option (Grid 12) := box8291_4_gram7_run64Rows.map Grid.ofRows
private theorem box8291_4_gram7_run64_eq : (box8291_4_gram7_run32.bind (run row8291Orientation.signs 2 0x80b77043)) = box8291_4_gram7_run64 := by decide +kernel

private theorem box8291_4_gram7_run : box8291_4_gram1_right.bind (run row8291Orientation.signs 66 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a2904292619061804140318790219043103210b38783a6a28690868294704390429261a34180414031879083402140723063104310321090a860a880a6a08660a49084b07470436341a041804140314310) = box8291_4_gram7_run64 :=
  run_from_eq row8291Orientation.signs 32 34 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a2904292619061804140318790219043103210b38783a6a28690868294704390429261a34180414031879083402140723063104310321090a860a880a6a08660a49084b07470436341a041804140314310 box8291_4_gram7_run0_eq (run_from_eq row8291Orientation.signs 32 2 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a290429261906180414031879021904310 box8291_4_gram7_run32_eq (box8291_4_gram7_run64_eq))

def box8291_4_gram7 : Tree 12 := .close 66 0x80b77043b052b2718041403187907290b19021909240724071407130431074b8b087b2a542a55074b073b2437243704354a250a2904292619061804140318790219043103210b38783a6a28690868294704390429261a34180414031879083402140723063104310321090a860a880a6a08660a49084b07470436341a041804140314310
private theorem box8291_4_gram7_checked : box8291_4_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram7_run (by decide +kernel)

def box8291_4_gram1 : Tree 12 := .split 0 0x0 0 4 (78329575373334) box8291_4_gram2 box8291_4_gram7
private theorem box8291_4_gram1_checked : box8291_4_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_4_gram1_run box8291_4_gram1_left_eq box8291_4_gram1_right_eq box8291_4_gram2_checked box8291_4_gram7_checked

private def box8291_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram0_right.bind (run row8291Orientation.signs 1 0x5062))).map Grid.toRows)
private def box8291_4_gram8_run0 : Option (Grid 12) := box8291_4_gram8_run0Rows.map Grid.ofRows
private theorem box8291_4_gram8_run0_eq : (box8291_4_gram0_right.bind (run row8291Orientation.signs 1 0x5062)) = box8291_4_gram8_run0 := by decide +kernel

private theorem box8291_4_gram8_run : box8291_4_gram0_right.bind (run row8291Orientation.signs 1 0x5062) = box8291_4_gram8_run0 :=
  box8291_4_gram8_run0_eq

private def box8291_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram8_run0 0 0 0 4 (76191571296807) false).map Grid.toRows)
private def box8291_4_gram8_left : Option (Grid 12) := box8291_4_gram8_leftRows.map Grid.ofRows
private theorem box8291_4_gram8_left_eq : splitChild? row8291Orientation.signs box8291_4_gram8_run0 0 0 0 4 (76191571296807) false = box8291_4_gram8_left := by decide +kernel

private def box8291_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram8_run0 0 0 0 4 (76191571296807) true).map Grid.toRows)
private def box8291_4_gram8_right : Option (Grid 12) := box8291_4_gram8_rightRows.map Grid.ofRows
private theorem box8291_4_gram8_right_eq : splitChild? row8291Orientation.signs box8291_4_gram8_run0 0 0 0 4 (76191571296807) true = box8291_4_gram8_right := by decide +kernel

private theorem box8291_4_gram9_run : box8291_4_gram8_left.bind (run row8291Orientation.signs 0 0x0) = box8291_4_gram8_left :=
  run_from_zero row8291Orientation.signs 0 box8291_4_gram8_left

private def box8291_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram8_left 0 0 0 6 (158702531986860) false).map Grid.toRows)
private def box8291_4_gram9_left : Option (Grid 12) := box8291_4_gram9_leftRows.map Grid.ofRows
private theorem box8291_4_gram9_left_eq : splitChild? row8291Orientation.signs box8291_4_gram8_left 0 0 0 6 (158702531986860) false = box8291_4_gram9_left := by decide +kernel

private def box8291_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram8_left 0 0 0 6 (158702531986860) true).map Grid.toRows)
private def box8291_4_gram9_right : Option (Grid 12) := box8291_4_gram9_rightRows.map Grid.ofRows
private theorem box8291_4_gram9_right_eq : splitChild? row8291Orientation.signs box8291_4_gram8_left 0 0 0 6 (158702531986860) true = box8291_4_gram9_right := by decide +kernel

private theorem box8291_4_gram10_run : box8291_4_gram9_left.bind (run row8291Orientation.signs 0 0x0) = box8291_4_gram9_left :=
  run_from_zero row8291Orientation.signs 0 box8291_4_gram9_left

private def box8291_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram9_left 0 0 0 4 (47048255612358) false).map Grid.toRows)
private def box8291_4_gram10_left : Option (Grid 12) := box8291_4_gram10_leftRows.map Grid.ofRows
private theorem box8291_4_gram10_left_eq : splitChild? row8291Orientation.signs box8291_4_gram9_left 0 0 0 4 (47048255612358) false = box8291_4_gram10_left := by decide +kernel

private def box8291_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram9_left 0 0 0 4 (47048255612358) true).map Grid.toRows)
private def box8291_4_gram10_right : Option (Grid 12) := box8291_4_gram10_rightRows.map Grid.ofRows
private theorem box8291_4_gram10_right_eq : splitChild? row8291Orientation.signs box8291_4_gram9_left 0 0 0 4 (47048255612358) true = box8291_4_gram10_right := by decide +kernel

private def box8291_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram10_left.bind (run row8291Orientation.signs 14 0x8296a286829492619276724072307043703121307143904132404310))).map Grid.toRows)
private def box8291_4_gram11_run0 : Option (Grid 12) := box8291_4_gram11_run0Rows.map Grid.ofRows
private theorem box8291_4_gram11_run0_eq : (box8291_4_gram10_left.bind (run row8291Orientation.signs 14 0x8296a286829492619276724072307043703121307143904132404310)) = box8291_4_gram11_run0 := by decide +kernel

private theorem box8291_4_gram11_run : box8291_4_gram10_left.bind (run row8291Orientation.signs 14 0x8296a286829492619276724072307043703121307143904132404310) = box8291_4_gram11_run0 :=
  box8291_4_gram11_run0_eq

private def box8291_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram11_run0 0 0 0 6 (135236266643701) false).map Grid.toRows)
private def box8291_4_gram11_left : Option (Grid 12) := box8291_4_gram11_leftRows.map Grid.ofRows
private theorem box8291_4_gram11_left_eq : splitChild? row8291Orientation.signs box8291_4_gram11_run0 0 0 0 6 (135236266643701) false = box8291_4_gram11_left := by decide +kernel

private def box8291_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram11_run0 0 0 0 6 (135236266643701) true).map Grid.toRows)
private def box8291_4_gram11_right : Option (Grid 12) := box8291_4_gram11_rightRows.map Grid.ofRows
private theorem box8291_4_gram11_right_eq : splitChild? row8291Orientation.signs box8291_4_gram11_run0 0 0 0 6 (135236266643701) true = box8291_4_gram11_right := by decide +kernel

private def box8291_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram11_left.bind (run row8291Orientation.signs 31 0x652065a850a885b780a6a076a764704385a07640754087a976a974b8a07650a254a0a76087a976a97698a286a06450a2a7408240a09880a6906480648062))).map Grid.toRows)
private def box8291_4_gram12_run0 : Option (Grid 12) := box8291_4_gram12_run0Rows.map Grid.ofRows
private theorem box8291_4_gram12_run0_eq : (box8291_4_gram11_left.bind (run row8291Orientation.signs 31 0x652065a850a885b780a6a076a764704385a07640754087a976a974b8a07650a254a0a76087a976a97698a286a06450a2a7408240a09880a6906480648062)) = box8291_4_gram12_run0 := by decide +kernel

private theorem box8291_4_gram12_run : box8291_4_gram11_left.bind (run row8291Orientation.signs 31 0x652065a850a885b780a6a076a764704385a07640754087a976a974b8a07650a254a0a76087a976a97698a286a06450a2a7408240a09880a6906480648062) = box8291_4_gram12_run0 :=
  box8291_4_gram12_run0_eq

def box8291_4_gram12 : Tree 12 := .close 31 0x652065a850a885b780a6a076a764704385a07640754087a976a974b8a07650a254a0a76087a976a97698a286a06450a2a7408240a09880a6906480648062
private theorem box8291_4_gram12_checked : box8291_4_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_4_gram12_run (by decide +kernel)

private def box8291_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram11_right.bind (run row8291Orientation.signs 4 0x80a6a06480625062))).map Grid.toRows)
private def box8291_4_gram13_run0 : Option (Grid 12) := box8291_4_gram13_run0Rows.map Grid.ofRows
private theorem box8291_4_gram13_run0_eq : (box8291_4_gram11_right.bind (run row8291Orientation.signs 4 0x80a6a06480625062)) = box8291_4_gram13_run0 := by decide +kernel

private theorem box8291_4_gram13_run : box8291_4_gram11_right.bind (run row8291Orientation.signs 4 0x80a6a06480625062) = box8291_4_gram13_run0 :=
  box8291_4_gram13_run0_eq

private def box8291_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram13_run0 0 0 0 4 (32476597770134) false).map Grid.toRows)
private def box8291_4_gram13_left : Option (Grid 12) := box8291_4_gram13_leftRows.map Grid.ofRows
private theorem box8291_4_gram13_left_eq : splitChild? row8291Orientation.signs box8291_4_gram13_run0 0 0 0 4 (32476597770134) false = box8291_4_gram13_left := by decide +kernel

private def box8291_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram13_run0 0 0 0 4 (32476597770134) true).map Grid.toRows)
private def box8291_4_gram13_right : Option (Grid 12) := box8291_4_gram13_rightRows.map Grid.ofRows
private theorem box8291_4_gram13_right_eq : splitChild? row8291Orientation.signs box8291_4_gram13_run0 0 0 0 4 (32476597770134) true = box8291_4_gram13_right := by decide +kernel

private def box8291_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram13_left.bind (run row8291Orientation.signs 16 0x75b885b785a0754087a9a06450a254a0a780a098a28690848064704382404310))).map Grid.toRows)
private def box8291_4_gram14_run0 : Option (Grid 12) := box8291_4_gram14_run0Rows.map Grid.ofRows
private theorem box8291_4_gram14_run0_eq : (box8291_4_gram13_left.bind (run row8291Orientation.signs 16 0x75b885b785a0754087a9a06450a254a0a780a098a28690848064704382404310)) = box8291_4_gram14_run0 := by decide +kernel

private theorem box8291_4_gram14_run : box8291_4_gram13_left.bind (run row8291Orientation.signs 16 0x75b885b785a0754087a9a06450a254a0a780a098a28690848064704382404310) = box8291_4_gram14_run0 :=
  box8291_4_gram14_run0_eq

def box8291_4_gram14 : Tree 12 := .close 16 0x75b885b785a0754087a9a06450a254a0a780a098a28690848064704382404310
private theorem box8291_4_gram14_checked : box8291_4_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_4_gram14_run (by decide +kernel)

private def box8291_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram13_right.bind (run row8291Orientation.signs 15 0x742072b5b2a542a5b2437540b397a2868294704393429261324021404310))).map Grid.toRows)
private def box8291_4_gram15_run0 : Option (Grid 12) := box8291_4_gram15_run0Rows.map Grid.ofRows
private theorem box8291_4_gram15_run0_eq : (box8291_4_gram13_right.bind (run row8291Orientation.signs 15 0x742072b5b2a542a5b2437540b397a2868294704393429261324021404310)) = box8291_4_gram15_run0 := by decide +kernel

private theorem box8291_4_gram15_run : box8291_4_gram13_right.bind (run row8291Orientation.signs 15 0x742072b5b2a542a5b2437540b397a2868294704393429261324021404310) = box8291_4_gram15_run0 :=
  box8291_4_gram15_run0_eq

def box8291_4_gram15 : Tree 12 := .close 15 0x742072b5b2a542a5b2437540b397a2868294704393429261324021404310
private theorem box8291_4_gram15_checked : box8291_4_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram15_run (by decide +kernel)

def box8291_4_gram13 : Tree 12 := .split 4 0x80a6a06480625062 0 4 (32476597770134) box8291_4_gram14 box8291_4_gram15
private theorem box8291_4_gram13_checked : box8291_4_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_4_gram13_run box8291_4_gram13_left_eq box8291_4_gram13_right_eq box8291_4_gram14_checked box8291_4_gram15_checked

def box8291_4_gram11 : Tree 12 := .split 14 0x8296a286829492619276724072307043703121307143904132404310 0 6 (135236266643701) box8291_4_gram12 box8291_4_gram13
private theorem box8291_4_gram11_checked : box8291_4_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box8291_4_gram11_run box8291_4_gram11_left_eq box8291_4_gram11_right_eq box8291_4_gram12_checked box8291_4_gram13_checked

private def box8291_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram10_right.bind (run row8291Orientation.signs 20 0x42a554727540724072b5b2a542a5b24354a275407230b397a2868294704393429261324021404310))).map Grid.toRows)
private def box8291_4_gram16_run0 : Option (Grid 12) := box8291_4_gram16_run0Rows.map Grid.ofRows
private theorem box8291_4_gram16_run0_eq : (box8291_4_gram10_right.bind (run row8291Orientation.signs 20 0x42a554727540724072b5b2a542a5b24354a275407230b397a2868294704393429261324021404310)) = box8291_4_gram16_run0 := by decide +kernel

private theorem box8291_4_gram16_run : box8291_4_gram10_right.bind (run row8291Orientation.signs 20 0x42a554727540724072b5b2a542a5b24354a275407230b397a2868294704393429261324021404310) = box8291_4_gram16_run0 :=
  box8291_4_gram16_run0_eq

def box8291_4_gram16 : Tree 12 := .close 20 0x42a554727540724072b5b2a542a5b24354a275407230b397a2868294704393429261324021404310
private theorem box8291_4_gram16_checked : box8291_4_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram16_run (by decide +kernel)

def box8291_4_gram10 : Tree 12 := .split 0 0x0 0 4 (47048255612358) box8291_4_gram11 box8291_4_gram16
private theorem box8291_4_gram10_checked : box8291_4_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box8291_4_gram10_run box8291_4_gram10_left_eq box8291_4_gram10_right_eq box8291_4_gram11_checked box8291_4_gram16_checked

private def box8291_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram9_right.bind (run row8291Orientation.signs 21 0x928680947143906282904310928690628290928682909286829092868290926080949084906280a6a064))).map Grid.toRows)
private def box8291_4_gram17_run0 : Option (Grid 12) := box8291_4_gram17_run0Rows.map Grid.ofRows
private theorem box8291_4_gram17_run0_eq : (box8291_4_gram9_right.bind (run row8291Orientation.signs 21 0x928680947143906282904310928690628290928682909286829092868290926080949084906280a6a064)) = box8291_4_gram17_run0 := by decide +kernel

private theorem box8291_4_gram17_run : box8291_4_gram9_right.bind (run row8291Orientation.signs 21 0x928680947143906282904310928690628290928682909286829092868290926080949084906280a6a064) = box8291_4_gram17_run0 :=
  box8291_4_gram17_run0_eq

private def box8291_4_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram17_run0 0 0 0 4 (44657758390703) false).map Grid.toRows)
private def box8291_4_gram17_left : Option (Grid 12) := box8291_4_gram17_leftRows.map Grid.ofRows
private theorem box8291_4_gram17_left_eq : splitChild? row8291Orientation.signs box8291_4_gram17_run0 0 0 0 4 (44657758390703) false = box8291_4_gram17_left := by decide +kernel

private def box8291_4_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_4_gram17_run0 0 0 0 4 (44657758390703) true).map Grid.toRows)
private def box8291_4_gram17_right : Option (Grid 12) := box8291_4_gram17_rightRows.map Grid.ofRows
private theorem box8291_4_gram17_right_eq : splitChild? row8291Orientation.signs box8291_4_gram17_run0 0 0 0 4 (44657758390703) true = box8291_4_gram17_right := by decide +kernel

private def box8291_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram17_left.bind (run row8291Orientation.signs 32 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a7928062a0426042432182407240324021402130a28642a582948094904282403240a286928642a58094906282407230a28692868094704390627031824032404310))).map Grid.toRows)
private def box8291_4_gram18_run0 : Option (Grid 12) := box8291_4_gram18_run0Rows.map Grid.ofRows
private theorem box8291_4_gram18_run0_eq : (box8291_4_gram17_left.bind (run row8291Orientation.signs 32 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a7928062a0426042432182407240324021402130a28642a582948094904282403240a286928642a58094906282407230a28692868094704390627031824032404310)) = box8291_4_gram18_run0 := by decide +kernel

private def box8291_4_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram18_run0.bind (run row8291Orientation.signs 31 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a792))).map Grid.toRows)
private def box8291_4_gram18_run32 : Option (Grid 12) := box8291_4_gram18_run32Rows.map Grid.ofRows
private theorem box8291_4_gram18_run32_eq : (box8291_4_gram18_run0.bind (run row8291Orientation.signs 31 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a792)) = box8291_4_gram18_run32 := by decide +kernel

private theorem box8291_4_gram18_run : box8291_4_gram17_left.bind (run row8291Orientation.signs 63 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a7928062a0426042432182407240324021402130a28642a582948094904282403240a286928642a58094906282407230a28692868094704390627031824032404310) = box8291_4_gram18_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a7928062a0426042432182407240324021402130a28642a582948094904282403240a286928642a58094906282407230a28692868094704390627031824032404310 box8291_4_gram18_run0_eq (box8291_4_gram18_run32_eq)

def box8291_4_gram18 : Tree 12 := .close 63 0x652065a995a865a850a885b795a45074704354a250a280629542a0426042432185a0754082402140213087a9a286928642a582945074704354a250a2a7928062a0426042432182407240324021402130a28642a582948094904282403240a286928642a58094906282407230a28692868094704390627031824032404310
private theorem box8291_4_gram18_checked : box8291_4_gram18.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram17_left = true :=
  Tree.checkToFrom_close_eq box8291_4_gram18_run (by decide +kernel)

private def box8291_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram17_right.bind (run row8291Orientation.signs 1 0x6140))).map Grid.toRows)
private def box8291_4_gram19_run0 : Option (Grid 12) := box8291_4_gram19_run0Rows.map Grid.ofRows
private theorem box8291_4_gram19_run0_eq : (box8291_4_gram17_right.bind (run row8291Orientation.signs 1 0x6140)) = box8291_4_gram19_run0 := by decide +kernel

private theorem box8291_4_gram19_run : box8291_4_gram17_right.bind (run row8291Orientation.signs 1 0x6140) = box8291_4_gram19_run0 :=
  box8291_4_gram19_run0_eq

def box8291_4_gram19 : Tree 12 := .close 1 0x6140
private theorem box8291_4_gram19_checked : box8291_4_gram19.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram17_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram19_run (by decide +kernel)

def box8291_4_gram17 : Tree 12 := .split 21 0x928680947143906282904310928690628290928682909286829092868290926080949084906280a6a064 0 4 (44657758390703) box8291_4_gram18 box8291_4_gram19
private theorem box8291_4_gram17_checked : box8291_4_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box8291_4_gram17_run box8291_4_gram17_left_eq box8291_4_gram17_right_eq box8291_4_gram18_checked box8291_4_gram19_checked

def box8291_4_gram9 : Tree 12 := .split 0 0x0 0 6 (158702531986860) box8291_4_gram10 box8291_4_gram17
private theorem box8291_4_gram9_checked : box8291_4_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box8291_4_gram9_run box8291_4_gram9_left_eq box8291_4_gram9_right_eq box8291_4_gram10_checked box8291_4_gram17_checked

private def box8291_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram8_right.bind (run row8291Orientation.signs 32 0x95215190214095a885b795a49084507454a291425142926180414031879075402140431042a590845074704354a250a2a286829492618041403121404310809490626042a04140314310))).map Grid.toRows)
private def box8291_4_gram20_run0 : Option (Grid 12) := box8291_4_gram20_run0Rows.map Grid.ofRows
private theorem box8291_4_gram20_run0_eq : (box8291_4_gram8_right.bind (run row8291Orientation.signs 32 0x95215190214095a885b795a49084507454a291425142926180414031879075402140431042a590845074704354a250a2a286829492618041403121404310809490626042a04140314310)) = box8291_4_gram20_run0 := by decide +kernel

private def box8291_4_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_4_gram20_run0.bind (run row8291Orientation.signs 5 0x95215190214095a885b7))).map Grid.toRows)
private def box8291_4_gram20_run32 : Option (Grid 12) := box8291_4_gram20_run32Rows.map Grid.ofRows
private theorem box8291_4_gram20_run32_eq : (box8291_4_gram20_run0.bind (run row8291Orientation.signs 5 0x95215190214095a885b7)) = box8291_4_gram20_run32 := by decide +kernel

private theorem box8291_4_gram20_run : box8291_4_gram8_right.bind (run row8291Orientation.signs 37 0x95215190214095a885b795a49084507454a291425142926180414031879075402140431042a590845074704354a250a2a286829492618041403121404310809490626042a04140314310) = box8291_4_gram20_run32 :=
  run_from_eq row8291Orientation.signs 32 5 0x95215190214095a885b795a49084507454a291425142926180414031879075402140431042a590845074704354a250a2a286829492618041403121404310809490626042a04140314310 box8291_4_gram20_run0_eq (box8291_4_gram20_run32_eq)

def box8291_4_gram20 : Tree 12 := .close 37 0x95215190214095a885b795a49084507454a291425142926180414031879075402140431042a590845074704354a250a2a286829492618041403121404310809490626042a04140314310
private theorem box8291_4_gram20_checked : box8291_4_gram20.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_4_gram20_run (by decide +kernel)

def box8291_4_gram8 : Tree 12 := .split 1 0x5062 0 4 (76191571296807) box8291_4_gram9 box8291_4_gram20
private theorem box8291_4_gram8_checked : box8291_4_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box8291_4_gram8_run box8291_4_gram8_left_eq box8291_4_gram8_right_eq box8291_4_gram9_checked box8291_4_gram20_checked

def box8291_4_gram0 : Tree 12 := .split 15 0x703140212140321087a9b4a854a892a675b451a4b184a86471438341a041 0 6 (111770001300543) box8291_4_gram1 box8291_4_gram8
private theorem box8291_4_gram0_checked : box8291_4_gram0.checkToFrom row8291Orientation.signs (fun _ => false) box8291_4_start = true :=
  Tree.checkToFrom_split_eq box8291_4_gram0_run box8291_4_gram0_left_eq box8291_4_gram0_right_eq box8291_4_gram1_checked box8291_4_gram8_checked

def box8291_4 : CoherenceTree 12 := .box box8291_4_gram0

theorem box8291_4_checked : box8291_4.withAngles row8291Pattern row8291Orientation.signs row8291Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row8291Pattern) (s := row8291Orientation.signs) (cuts := row8291Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box8291_4_gram0)
    box8291_4_start_eq box8291_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
