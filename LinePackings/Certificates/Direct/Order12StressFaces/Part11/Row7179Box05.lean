module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7179Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7179 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7179_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7179Pattern row7179Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box7179_5_start : Option (Grid 12) := box7179_5_startRows.map Grid.ofRows
private theorem box7179_5_start_eq : (some (angleStart row7179Pattern row7179Cuts (205635062673177, 206004498580110))) = box7179_5_start := by decide +kernel

private def box7179_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_start.bind (run row7179Orientation.signs 12 0xb06253613210b28651a45163a6318270217053a8a183a073))).map Grid.toRows)
private def box7179_5_gram0_run0 : Option (Grid 12) := box7179_5_gram0_run0Rows.map Grid.ofRows
private theorem box7179_5_gram0_run0_eq : (box7179_5_start.bind (run row7179Orientation.signs 12 0xb06253613210b28651a45163a6318270217053a8a183a073)) = box7179_5_gram0_run0 := by decide +kernel

private theorem box7179_5_gram0_run : box7179_5_start.bind (run row7179Orientation.signs 12 0xb06253613210b28651a45163a6318270217053a8a183a073) = box7179_5_gram0_run0 :=
  box7179_5_gram0_run0_eq

private def box7179_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram0_run0 0 0 3 5 (-109445463290175) false).map Grid.toRows)
private def box7179_5_gram0_left : Option (Grid 12) := box7179_5_gram0_leftRows.map Grid.ofRows
private theorem box7179_5_gram0_left_eq : splitChild? row7179Orientation.signs box7179_5_gram0_run0 0 0 3 5 (-109445463290175) false = box7179_5_gram0_left := by decide +kernel

private def box7179_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram0_run0 0 0 3 5 (-109445463290175) true).map Grid.toRows)
private def box7179_5_gram0_right : Option (Grid 12) := box7179_5_gram0_rightRows.map Grid.ofRows
private theorem box7179_5_gram0_right_eq : splitChild? row7179Orientation.signs box7179_5_gram0_run0 0 0 3 5 (-109445463290175) true = box7179_5_gram0_right := by decide +kernel

private def box7179_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram0_left.bind (run row7179Orientation.signs 21 0x8651653161a85186a6856185a8758175a15471838673875354a1536176516531a1547183518351638753))).map Grid.toRows)
private def box7179_5_gram1_run0 : Option (Grid 12) := box7179_5_gram1_run0Rows.map Grid.ofRows
private theorem box7179_5_gram1_run0_eq : (box7179_5_gram0_left.bind (run row7179Orientation.signs 21 0x8651653161a85186a6856185a8758175a15471838673875354a1536176516531a1547183518351638753)) = box7179_5_gram1_run0 := by decide +kernel

private theorem box7179_5_gram1_run : box7179_5_gram0_left.bind (run row7179Orientation.signs 21 0x8651653161a85186a6856185a8758175a15471838673875354a1536176516531a1547183518351638753) = box7179_5_gram1_run0 :=
  box7179_5_gram1_run0_eq

def box7179_5_gram1 : Tree 12 := .close 21 0x8651653161a85186a6856185a8758175a15471838673875354a1536176516531a1547183518351638753
private theorem box7179_5_gram1_checked : box7179_5_gram1.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box7179_5_gram1_run (by decide +kernel)

private theorem box7179_5_gram2_run : box7179_5_gram0_right.bind (run row7179Orientation.signs 0 0x0) = box7179_5_gram0_right :=
  run_from_zero row7179Orientation.signs 0 box7179_5_gram0_right

private def box7179_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram0_right 0 0 2 3 (80229589405622) false).map Grid.toRows)
private def box7179_5_gram2_left : Option (Grid 12) := box7179_5_gram2_leftRows.map Grid.ofRows
private theorem box7179_5_gram2_left_eq : splitChild? row7179Orientation.signs box7179_5_gram0_right 0 0 2 3 (80229589405622) false = box7179_5_gram2_left := by decide +kernel

private def box7179_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram0_right 0 0 2 3 (80229589405622) true).map Grid.toRows)
private def box7179_5_gram2_right : Option (Grid 12) := box7179_5_gram2_rightRows.map Grid.ofRows
private theorem box7179_5_gram2_right_eq : splitChild? row7179Orientation.signs box7179_5_gram0_right 0 0 2 3 (80229589405622) true = box7179_5_gram2_right := by decide +kernel

private def box7179_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram2_left.bind (run row7179Orientation.signs 2 0x21303261))).map Grid.toRows)
private def box7179_5_gram3_run0 : Option (Grid 12) := box7179_5_gram3_run0Rows.map Grid.ofRows
private theorem box7179_5_gram3_run0_eq : (box7179_5_gram2_left.bind (run row7179Orientation.signs 2 0x21303261)) = box7179_5_gram3_run0 := by decide +kernel

private theorem box7179_5_gram3_run : box7179_5_gram2_left.bind (run row7179Orientation.signs 2 0x21303261) = box7179_5_gram3_run0 :=
  box7179_5_gram3_run0_eq

private def box7179_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram3_run0 0 0 3 5 (-79484057504239) false).map Grid.toRows)
private def box7179_5_gram3_left : Option (Grid 12) := box7179_5_gram3_leftRows.map Grid.ofRows
private theorem box7179_5_gram3_left_eq : splitChild? row7179Orientation.signs box7179_5_gram3_run0 0 0 3 5 (-79484057504239) false = box7179_5_gram3_left := by decide +kernel

private def box7179_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7179Orientation.signs box7179_5_gram3_run0 0 0 3 5 (-79484057504239) true).map Grid.toRows)
private def box7179_5_gram3_right : Option (Grid 12) := box7179_5_gram3_rightRows.map Grid.ofRows
private theorem box7179_5_gram3_right_eq : splitChild? row7179Orientation.signs box7179_5_gram3_run0 0 0 3 5 (-79484057504239) true = box7179_5_gram3_right := by decide +kernel

private def box7179_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a354a1546164314321421064b9b4a996b842a5a285b8658265a154ba5354a140a1439193619651a941b365916591a4a154a183a083a0639651652196b895b8a6b7a875a375b86551835163ba5387536521))).map Grid.toRows)
private def box7179_5_gram4_run0 : Option (Grid 12) := box7179_5_gram4_run0Rows.map Grid.ofRows
private theorem box7179_5_gram4_run0_eq : (box7179_5_gram3_left.bind (run row7179Orientation.signs 32 0xa15454a354a1546164314321421064b9b4a996b842a5a285b8658265a154ba5354a140a1439193619651a941b365916591a4a154a183a083a0639651652196b895b8a6b7a875a375b86551835163ba5387536521)) = box7179_5_gram4_run0 := by decide +kernel

private def box7179_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram4_run0.bind (run row7179Orientation.signs 10 0xa15454a354a1546164314321421064b9b4a996b8))).map Grid.toRows)
private def box7179_5_gram4_run32 : Option (Grid 12) := box7179_5_gram4_run32Rows.map Grid.ofRows
private theorem box7179_5_gram4_run32_eq : (box7179_5_gram4_run0.bind (run row7179Orientation.signs 10 0xa15454a354a1546164314321421064b9b4a996b8)) = box7179_5_gram4_run32 := by decide +kernel

private theorem box7179_5_gram4_run : box7179_5_gram3_left.bind (run row7179Orientation.signs 42 0xa15454a354a1546164314321421064b9b4a996b842a5a285b8658265a154ba5354a140a1439193619651a941b365916591a4a154a183a083a0639651652196b895b8a6b7a875a375b86551835163ba5387536521) = box7179_5_gram4_run32 :=
  run_from_eq row7179Orientation.signs 32 10 0xa15454a354a1546164314321421064b9b4a996b842a5a285b8658265a154ba5354a140a1439193619651a941b365916591a4a154a183a083a0639651652196b895b8a6b7a875a375b86551835163ba5387536521 box7179_5_gram4_run0_eq (box7179_5_gram4_run32_eq)

def box7179_5_gram4 : Tree 12 := .close 42 0xa15454a354a1546164314321421064b9b4a996b842a5a285b8658265a154ba5354a140a1439193619651a941b365916591a4a154a183a083a0639651652196b895b8a6b7a875a375b86551835163ba5387536521
private theorem box7179_5_gram4_checked : box7179_5_gram4.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box7179_5_gram4_run (by decide +kernel)

private def box7179_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram3_right.bind (run row7179Orientation.signs 2 0x90878753))).map Grid.toRows)
private def box7179_5_gram5_run0 : Option (Grid 12) := box7179_5_gram5_run0Rows.map Grid.ofRows
private theorem box7179_5_gram5_run0_eq : (box7179_5_gram3_right.bind (run row7179Orientation.signs 2 0x90878753)) = box7179_5_gram5_run0 := by decide +kernel

private theorem box7179_5_gram5_run : box7179_5_gram3_right.bind (run row7179Orientation.signs 2 0x90878753) = box7179_5_gram5_run0 :=
  box7179_5_gram5_run0_eq

def box7179_5_gram5 : Tree 12 := .close 2 0x90878753
private theorem box7179_5_gram5_checked : box7179_5_gram5.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box7179_5_gram5_run (by decide +kernel)

def box7179_5_gram3 : Tree 12 := .split 2 0x21303261 3 5 (-79484057504239) box7179_5_gram4 box7179_5_gram5
private theorem box7179_5_gram3_checked : box7179_5_gram3.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box7179_5_gram3_run box7179_5_gram3_left_eq box7179_5_gram3_right_eq box7179_5_gram4_checked box7179_5_gram5_checked

private def box7179_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram2_right.bind (run row7179Orientation.signs 32 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063ba535132603243714031762165217421a6802130b12042103210b2865186b086a08642a5a285b865b365826586737132513260327621652121303210a6b72130))).map Grid.toRows)
private def box7179_5_gram6_run0 : Option (Grid 12) := box7179_5_gram6_run0Rows.map Grid.ofRows
private theorem box7179_5_gram6_run0_eq : (box7179_5_gram2_right.bind (run row7179Orientation.signs 32 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063ba535132603243714031762165217421a6802130b12042103210b2865186b086a08642a5a285b865b365826586737132513260327621652121303210a6b72130)) = box7179_5_gram6_run0 := by decide +kernel

private def box7179_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram6_run0.bind (run row7179Orientation.signs 32 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063))).map Grid.toRows)
private def box7179_5_gram6_run32 : Option (Grid 12) := box7179_5_gram6_run32Rows.map Grid.ofRows
private theorem box7179_5_gram6_run32_eq : (box7179_5_gram6_run0.bind (run row7179Orientation.signs 32 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063)) = box7179_5_gram6_run32 := by decide +kernel

private def box7179_5_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7179_5_gram6_run32.bind (run row7179Orientation.signs 27 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b7))).map Grid.toRows)
private def box7179_5_gram6_run64 : Option (Grid 12) := box7179_5_gram6_run64Rows.map Grid.ofRows
private theorem box7179_5_gram6_run64_eq : (box7179_5_gram6_run32.bind (run row7179Orientation.signs 27 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b7)) = box7179_5_gram6_run64 := by decide +kernel

private theorem box7179_5_gram6_run : box7179_5_gram2_right.bind (run row7179Orientation.signs 91 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063ba535132603243714031762165217421a6802130b12042103210b2865186b086a08642a5a285b865b365826586737132513260327621652121303210a6b72130) = box7179_5_gram6_run64 :=
  run_from_eq row7179Orientation.signs 32 59 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063ba535132603243714031762165217421a6802130b12042103210b2865186b086a08642a5a285b865b365826586737132513260327621652121303210a6b72130 box7179_5_gram6_run0_eq (run_from_eq row7179Orientation.signs 32 27 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063 box7179_5_gram6_run32_eq (box7179_5_gram6_run64_eq))

def box7179_5_gram6 : Tree 12 := .close 91 0xb263b243b372b362b241b4214321b450423040b542a5a2858265b165b1a4a15454a3ba53403165214321b45021304210321053b751b754a7b2865186b086508642a5a285b365b2658265b16586a3a653b37250627132437140316521742182708730213042103210a6b7518642a5a285826581737063ba535132603243714031762165217421a6802130b12042103210b2865186b086a08642a5a285b865b365826586737132513260327621652121303210a6b72130
private theorem box7179_5_gram6_checked : box7179_5_gram6.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box7179_5_gram6_run (by decide +kernel)

def box7179_5_gram2 : Tree 12 := .split 0 0x0 2 3 (80229589405622) box7179_5_gram3 box7179_5_gram6
private theorem box7179_5_gram2_checked : box7179_5_gram2.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box7179_5_gram2_run box7179_5_gram2_left_eq box7179_5_gram2_right_eq box7179_5_gram3_checked box7179_5_gram6_checked

def box7179_5_gram0 : Tree 12 := .split 12 0xb06253613210b28651a45163a6318270217053a8a183a073 3 5 (-109445463290175) box7179_5_gram1 box7179_5_gram2
private theorem box7179_5_gram0_checked : box7179_5_gram0.checkToFrom row7179Orientation.signs (fun _ => false) box7179_5_start = true :=
  Tree.checkToFrom_split_eq box7179_5_gram0_run box7179_5_gram0_left_eq box7179_5_gram0_right_eq box7179_5_gram1_checked box7179_5_gram2_checked

def box7179_5 : CoherenceTree 12 := .box box7179_5_gram0

theorem box7179_5_checked : box7179_5.withAngles row7179Pattern row7179Orientation.signs row7179Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7179Pattern) (s := row7179Orientation.signs) (cuts := row7179Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box7179_5_gram0)
    box7179_5_start_eq box7179_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
