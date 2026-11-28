module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box14.Bounds

/-! # Gram checks for row 8291 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_14_gram1_run : box8291_14_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram0_left

private def box8291_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram0_left 0 0 0 4 (82542569906521) false).map Grid.toRows)
private def box8291_14_gram1_left : Option (Grid 12) := box8291_14_gram1_leftRows.map Grid.ofRows
private theorem box8291_14_gram1_left_eq : splitChild? row8291Orientation.signs box8291_14_gram0_left 0 0 0 4 (82542569906521) false = box8291_14_gram1_left := by decide +kernel

private def box8291_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram0_left 0 0 0 4 (82542569906521) true).map Grid.toRows)
private def box8291_14_gram1_right : Option (Grid 12) := box8291_14_gram1_rightRows.map Grid.ofRows
private theorem box8291_14_gram1_right_eq : splitChild? row8291Orientation.signs box8291_14_gram0_left 0 0 0 4 (82542569906521) true = box8291_14_gram1_right := by decide +kernel

private def box8291_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_14_gram2_run0 : Option (Grid 12) := box8291_14_gram2_run0Rows.map Grid.ofRows
private theorem box8291_14_gram2_run0_eq : (box8291_14_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_14_gram2_run0 := by decide +kernel

private theorem box8291_14_gram2_run : box8291_14_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_14_gram2_run0 :=
  box8291_14_gram2_run0_eq

private def box8291_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram2_run0 0 0 0 6 (72029283308753) false).map Grid.toRows)
private def box8291_14_gram2_left : Option (Grid 12) := box8291_14_gram2_leftRows.map Grid.ofRows
private theorem box8291_14_gram2_left_eq : splitChild? row8291Orientation.signs box8291_14_gram2_run0 0 0 0 6 (72029283308753) false = box8291_14_gram2_left := by decide +kernel

private def box8291_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram2_run0 0 0 0 6 (72029283308753) true).map Grid.toRows)
private def box8291_14_gram2_right : Option (Grid 12) := box8291_14_gram2_rightRows.map Grid.ofRows
private theorem box8291_14_gram2_right_eq : splitChild? row8291Orientation.signs box8291_14_gram2_run0 0 0 0 6 (72029283308753) true = box8291_14_gram2_right := by decide +kernel

private def box8291_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram2_left.bind (run row8291Orientation.signs 11 0x421040a62196a0868041926040a6a096a08690649062))).map Grid.toRows)
private def box8291_14_gram3_run0 : Option (Grid 12) := box8291_14_gram3_run0Rows.map Grid.ofRows
private theorem box8291_14_gram3_run0_eq : (box8291_14_gram2_left.bind (run row8291Orientation.signs 11 0x421040a62196a0868041926040a6a096a08690649062)) = box8291_14_gram3_run0 := by decide +kernel

private theorem box8291_14_gram3_run : box8291_14_gram2_left.bind (run row8291Orientation.signs 11 0x421040a62196a0868041926040a6a096a08690649062) = box8291_14_gram3_run0 :=
  box8291_14_gram3_run0_eq

def box8291_14_gram3 : Tree 12 := .close 11 0x421040a62196a0868041926040a6a096a08690649062
private theorem box8291_14_gram3_checked : box8291_14_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram3_run (by decide +kernel)

private def box8291_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062))).map Grid.toRows)
private def box8291_14_gram4_run0 : Option (Grid 12) := box8291_14_gram4_run0Rows.map Grid.ofRows
private theorem box8291_14_gram4_run0_eq : (box8291_14_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062)) = box8291_14_gram4_run0 := by decide +kernel

private theorem box8291_14_gram4_run : box8291_14_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062) = box8291_14_gram4_run0 :=
  box8291_14_gram4_run0_eq

private def box8291_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram4_run0 0 0 0 4 (55660466082615) false).map Grid.toRows)
private def box8291_14_gram4_left : Option (Grid 12) := box8291_14_gram4_leftRows.map Grid.ofRows
private theorem box8291_14_gram4_left_eq : splitChild? row8291Orientation.signs box8291_14_gram4_run0 0 0 0 4 (55660466082615) false = box8291_14_gram4_left := by decide +kernel

private def box8291_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram4_run0 0 0 0 4 (55660466082615) true).map Grid.toRows)
private def box8291_14_gram4_right : Option (Grid 12) := box8291_14_gram4_rightRows.map Grid.ofRows
private theorem box8291_14_gram4_right_eq : splitChild? row8291Orientation.signs box8291_14_gram4_run0 0 0 0 4 (55660466082615) true = box8291_14_gram4_right := by decide +kernel

private def box8291_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram4_left.bind (run row8291Orientation.signs 32 0x74b887647460764074b860a880737031713087a970647031a7607640713070647083831087a976a976a483a0a740a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310))).map Grid.toRows)
private def box8291_14_gram5_run0 : Option (Grid 12) := box8291_14_gram5_run0Rows.map Grid.ofRows
private theorem box8291_14_gram5_run0_eq : (box8291_14_gram4_left.bind (run row8291Orientation.signs 32 0x74b887647460764074b860a880737031713087a970647031a7607640713070647083831087a976a976a483a0a740a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310)) = box8291_14_gram5_run0 := by decide +kernel

private def box8291_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram5_run0.bind (run row8291Orientation.signs 7 0x74b887647460764074b860a88073))).map Grid.toRows)
private def box8291_14_gram5_run32 : Option (Grid 12) := box8291_14_gram5_run32Rows.map Grid.ofRows
private theorem box8291_14_gram5_run32_eq : (box8291_14_gram5_run0.bind (run row8291Orientation.signs 7 0x74b887647460764074b860a88073)) = box8291_14_gram5_run32 := by decide +kernel

private theorem box8291_14_gram5_run : box8291_14_gram4_left.bind (run row8291Orientation.signs 39 0x74b887647460764074b860a880737031713087a970647031a7607640713070647083831087a976a976a483a0a740a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310) = box8291_14_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 7 0x74b887647460764074b860a880737031713087a970647031a7607640713070647083831087a976a976a483a0a740a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310 box8291_14_gram5_run0_eq (box8291_14_gram5_run32_eq)

def box8291_14_gram5 : Tree 12 := .close 39 0x74b887647460764074b860a880737031713087a970647031a7607640713070647083831087a976a976a483a0a740a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310
private theorem box8291_14_gram5_checked : box8291_14_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram5_run (by decide +kernel)

private def box8291_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram4_right.bind (run row8291Orientation.signs 3 0x634132404310))).map Grid.toRows)
private def box8291_14_gram6_run0 : Option (Grid 12) := box8291_14_gram6_run0Rows.map Grid.ofRows
private theorem box8291_14_gram6_run0_eq : (box8291_14_gram4_right.bind (run row8291Orientation.signs 3 0x634132404310)) = box8291_14_gram6_run0 := by decide +kernel

private theorem box8291_14_gram6_run : box8291_14_gram4_right.bind (run row8291Orientation.signs 3 0x634132404310) = box8291_14_gram6_run0 :=
  box8291_14_gram6_run0_eq

private def box8291_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram6_run0 0 0 0 6 (93654743833775) false).map Grid.toRows)
private def box8291_14_gram6_left : Option (Grid 12) := box8291_14_gram6_leftRows.map Grid.ofRows
private theorem box8291_14_gram6_left_eq : splitChild? row8291Orientation.signs box8291_14_gram6_run0 0 0 0 6 (93654743833775) false = box8291_14_gram6_left := by decide +kernel

private def box8291_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram6_run0 0 0 0 6 (93654743833775) true).map Grid.toRows)
private def box8291_14_gram6_right : Option (Grid 12) := box8291_14_gram6_rightRows.map Grid.ofRows
private theorem box8291_14_gram6_right_eq : splitChild? row8291Orientation.signs box8291_14_gram6_run0 0 0 0 6 (93654743833775) true = box8291_14_gram6_right := by decide +kernel

private def box8291_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310))).map Grid.toRows)
private def box8291_14_gram7_run0 : Option (Grid 12) := box8291_14_gram7_run0Rows.map Grid.ofRows
private theorem box8291_14_gram7_run0_eq : (box8291_14_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310)) = box8291_14_gram7_run0 := by decide +kernel

private theorem box8291_14_gram7_run : box8291_14_gram6_left.bind (run row8291Orientation.signs 4 0x4031436063206310) = box8291_14_gram7_run0 :=
  box8291_14_gram7_run0_eq

def box8291_14_gram7 : Tree 12 := .close 4 0x4031436063206310
private theorem box8291_14_gram7_checked : box8291_14_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram6_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram7_run (by decide +kernel)

private theorem box8291_14_gram8_run : box8291_14_gram6_right.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram6_right :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram6_right

private def box8291_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram6_right 0 0 0 4 (69101517994568) false).map Grid.toRows)
private def box8291_14_gram8_left : Option (Grid 12) := box8291_14_gram8_leftRows.map Grid.ofRows
private theorem box8291_14_gram8_left_eq : splitChild? row8291Orientation.signs box8291_14_gram6_right 0 0 0 4 (69101517994568) false = box8291_14_gram8_left := by decide +kernel

private def box8291_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram6_right 0 0 0 4 (69101517994568) true).map Grid.toRows)
private def box8291_14_gram8_right : Option (Grid 12) := box8291_14_gram8_rightRows.map Grid.ofRows
private theorem box8291_14_gram8_right_eq : splitChild? row8291Orientation.signs box8291_14_gram6_right 0 0 0 4 (69101517994568) true = box8291_14_gram8_right := by decide +kernel

private def box8291_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram8_left.bind (run row8291Orientation.signs 9 0x643063206310608480648041632132402140))).map Grid.toRows)
private def box8291_14_gram9_run0 : Option (Grid 12) := box8291_14_gram9_run0Rows.map Grid.ofRows
private theorem box8291_14_gram9_run0_eq : (box8291_14_gram8_left.bind (run row8291Orientation.signs 9 0x643063206310608480648041632132402140)) = box8291_14_gram9_run0 := by decide +kernel

private theorem box8291_14_gram9_run : box8291_14_gram8_left.bind (run row8291Orientation.signs 9 0x643063206310608480648041632132402140) = box8291_14_gram9_run0 :=
  box8291_14_gram9_run0_eq

def box8291_14_gram9 : Tree 12 := .close 9 0x643063206310608480648041632132402140
private theorem box8291_14_gram9_checked : box8291_14_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram9_run (by decide +kernel)

private def box8291_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram8_right.bind (run row8291Orientation.signs 32 0xb2a5b243b387ba86b486a28682948790b6808260b08780969064b0439042324087a9b38783a642a5a764a3648790769083406310b0978096a286908682947043904292616341804121404310))).map Grid.toRows)
private def box8291_14_gram10_run0 : Option (Grid 12) := box8291_14_gram10_run0Rows.map Grid.ofRows
private theorem box8291_14_gram10_run0_eq : (box8291_14_gram8_right.bind (run row8291Orientation.signs 32 0xb2a5b243b387ba86b486a28682948790b6808260b08780969064b0439042324087a9b38783a642a5a764a3648790769083406310b0978096a286908682947043904292616341804121404310)) = box8291_14_gram10_run0 := by decide +kernel

private def box8291_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram10_run0.bind (run row8291Orientation.signs 6 0xb2a5b243b387ba86b486a286))).map Grid.toRows)
private def box8291_14_gram10_run32 : Option (Grid 12) := box8291_14_gram10_run32Rows.map Grid.ofRows
private theorem box8291_14_gram10_run32_eq : (box8291_14_gram10_run0.bind (run row8291Orientation.signs 6 0xb2a5b243b387ba86b486a286)) = box8291_14_gram10_run32 := by decide +kernel

private theorem box8291_14_gram10_run : box8291_14_gram8_right.bind (run row8291Orientation.signs 38 0xb2a5b243b387ba86b486a28682948790b6808260b08780969064b0439042324087a9b38783a642a5a764a3648790769083406310b0978096a286908682947043904292616341804121404310) = box8291_14_gram10_run32 :=
  run_from_eq row8291Orientation.signs 32 6 0xb2a5b243b387ba86b486a28682948790b6808260b08780969064b0439042324087a9b38783a642a5a764a3648790769083406310b0978096a286908682947043904292616341804121404310 box8291_14_gram10_run0_eq (box8291_14_gram10_run32_eq)

def box8291_14_gram10 : Tree 12 := .close 38 0xb2a5b243b387ba86b486a28682948790b6808260b08780969064b0439042324087a9b38783a642a5a764a3648790769083406310b0978096a286908682947043904292616341804121404310
private theorem box8291_14_gram10_checked : box8291_14_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram10_run (by decide +kernel)

def box8291_14_gram8 : Tree 12 := .split 0 0x0 0 4 (69101517994568) box8291_14_gram9 box8291_14_gram10
private theorem box8291_14_gram8_checked : box8291_14_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram8_run box8291_14_gram8_left_eq box8291_14_gram8_right_eq box8291_14_gram9_checked box8291_14_gram10_checked

def box8291_14_gram6 : Tree 12 := .split 3 0x634132404310 0 6 (93654743833775) box8291_14_gram7 box8291_14_gram8
private theorem box8291_14_gram6_checked : box8291_14_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram6_run box8291_14_gram6_left_eq box8291_14_gram6_right_eq box8291_14_gram7_checked box8291_14_gram8_checked

def box8291_14_gram4 : Tree 12 := .split 2 0x80a68062 0 4 (55660466082615) box8291_14_gram5 box8291_14_gram6
private theorem box8291_14_gram4_checked : box8291_14_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram4_run box8291_14_gram4_left_eq box8291_14_gram4_right_eq box8291_14_gram5_checked box8291_14_gram6_checked

def box8291_14_gram2 : Tree 12 := .split 2 0x90418041 0 6 (72029283308753) box8291_14_gram3 box8291_14_gram4
private theorem box8291_14_gram2_checked : box8291_14_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram2_run box8291_14_gram2_left_eq box8291_14_gram2_right_eq box8291_14_gram3_checked box8291_14_gram4_checked

private def box8291_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram1_right.bind (run row8291Orientation.signs 12 0x214090a46341403143107031403143107143a04140212140))).map Grid.toRows)
private def box8291_14_gram11_run0 : Option (Grid 12) := box8291_14_gram11_run0Rows.map Grid.ofRows
private theorem box8291_14_gram11_run0_eq : (box8291_14_gram1_right.bind (run row8291Orientation.signs 12 0x214090a46341403143107031403143107143a04140212140)) = box8291_14_gram11_run0 := by decide +kernel

private theorem box8291_14_gram11_run : box8291_14_gram1_right.bind (run row8291Orientation.signs 12 0x214090a46341403143107031403143107143a04140212140) = box8291_14_gram11_run0 :=
  box8291_14_gram11_run0_eq

private def box8291_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram11_run0 0 0 0 6 (72029283308753) false).map Grid.toRows)
private def box8291_14_gram11_left : Option (Grid 12) := box8291_14_gram11_leftRows.map Grid.ofRows
private theorem box8291_14_gram11_left_eq : splitChild? row8291Orientation.signs box8291_14_gram11_run0 0 0 0 6 (72029283308753) false = box8291_14_gram11_left := by decide +kernel

private def box8291_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram11_run0 0 0 0 6 (72029283308753) true).map Grid.toRows)
private def box8291_14_gram11_right : Option (Grid 12) := box8291_14_gram11_rightRows.map Grid.ofRows
private theorem box8291_14_gram11_right_eq : splitChild? row8291Orientation.signs box8291_14_gram11_run0 0 0 0 6 (72029283308753) true = box8291_14_gram11_right := by decide +kernel

private def box8291_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210))).map Grid.toRows)
private def box8291_14_gram12_run0 : Option (Grid 12) := box8291_14_gram12_run0Rows.map Grid.ofRows
private theorem box8291_14_gram12_run0_eq : (box8291_14_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210)) = box8291_14_gram12_run0 := by decide +kernel

private theorem box8291_14_gram12_run : box8291_14_gram11_left.bind (run row8291Orientation.signs 8 0x90649061406160416130632063103210) = box8291_14_gram12_run0 :=
  box8291_14_gram12_run0_eq

def box8291_14_gram12 : Tree 12 := .close 8 0x90649061406160416130632063103210
private theorem box8291_14_gram12_checked : box8291_14_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram12_run (by decide +kernel)

private def box8291_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram11_right.bind (run row8291Orientation.signs 9 0x704343104031431090847143804140314310))).map Grid.toRows)
private def box8291_14_gram13_run0 : Option (Grid 12) := box8291_14_gram13_run0Rows.map Grid.ofRows
private theorem box8291_14_gram13_run0_eq : (box8291_14_gram11_right.bind (run row8291Orientation.signs 9 0x704343104031431090847143804140314310)) = box8291_14_gram13_run0 := by decide +kernel

private theorem box8291_14_gram13_run : box8291_14_gram11_right.bind (run row8291Orientation.signs 9 0x704343104031431090847143804140314310) = box8291_14_gram13_run0 :=
  box8291_14_gram13_run0_eq

private def box8291_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram13_run0 0 0 0 6 (93654743833775) false).map Grid.toRows)
private def box8291_14_gram13_left : Option (Grid 12) := box8291_14_gram13_leftRows.map Grid.ofRows
private theorem box8291_14_gram13_left_eq : splitChild? row8291Orientation.signs box8291_14_gram13_run0 0 0 0 6 (93654743833775) false = box8291_14_gram13_left := by decide +kernel

private def box8291_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram13_run0 0 0 0 6 (93654743833775) true).map Grid.toRows)
private def box8291_14_gram13_right : Option (Grid 12) := box8291_14_gram13_rightRows.map Grid.ofRows
private theorem box8291_14_gram13_right_eq : splitChild? row8291Orientation.signs box8291_14_gram13_run0 0 0 0 6 (93654743833775) true = box8291_14_gram13_right := by decide +kernel

private def box8291_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram13_left.bind (run row8291Orientation.signs 32 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130213063203210829642a591a4a1647063926190616130213063203210a28691a48294a16492617690613021306320321090a680a6a086a3649061326021606310))).map Grid.toRows)
private def box8291_14_gram14_run0 : Option (Grid 12) := box8291_14_gram14_run0Rows.map Grid.ofRows
private theorem box8291_14_gram14_run0_eq : (box8291_14_gram13_left.bind (run row8291Orientation.signs 32 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130213063203210829642a591a4a1647063926190616130213063203210a28691a48294a16492617690613021306320321090a680a6a086a3649061326021606310)) = box8291_14_gram14_run0 := by decide +kernel

private def box8291_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram14_run0.bind (run row8291Orientation.signs 30 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130))).map Grid.toRows)
private def box8291_14_gram14_run32 : Option (Grid 12) := box8291_14_gram14_run32Rows.map Grid.ofRows
private theorem box8291_14_gram14_run32_eq : (box8291_14_gram14_run0.bind (run row8291Orientation.signs 30 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130)) = box8291_14_gram14_run32 := by decide +kernel

private theorem box8291_14_gram14_run : box8291_14_gram13_left.bind (run row8291Orientation.signs 62 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130213063203210829642a591a4a1647063926190616130213063203210a28691a48294a16492617690613021306320321090a680a6a086a3649061326021606310) = box8291_14_gram14_run32 :=
  run_from_eq row8291Orientation.signs 32 30 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130213063203210829642a591a4a1647063926190616130213063203210a28691a48294a16492617690613021306320321090a680a6a086a3649061326021606310 box8291_14_gram14_run0_eq (box8291_14_gram14_run32_eq)

def box8291_14_gram14 : Tree 12 := .close 62 0x42b3b483b243b43243212130b3874286b2a542a5ba83a32187903210b38783a68296a2868294a16490737063769192619061a3219321879071906130213063203210829642a591a4a1647063926190616130213063203210a28691a48294a16492617690613021306320321090a680a6a086a3649061326021606310
private theorem box8291_14_gram14_checked : box8291_14_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram14_run (by decide +kernel)

private theorem box8291_14_gram15_run : box8291_14_gram13_right.bind (run row8291Orientation.signs 0 0x0) = box8291_14_gram13_right :=
  run_from_zero row8291Orientation.signs 0 box8291_14_gram13_right

private def box8291_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram13_right 0 0 0 4 (98277897800755) false).map Grid.toRows)
private def box8291_14_gram15_left : Option (Grid 12) := box8291_14_gram15_leftRows.map Grid.ofRows
private theorem box8291_14_gram15_left_eq : splitChild? row8291Orientation.signs box8291_14_gram13_right 0 0 0 4 (98277897800755) false = box8291_14_gram15_left := by decide +kernel

private def box8291_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_14_gram13_right 0 0 0 4 (98277897800755) true).map Grid.toRows)
private def box8291_14_gram15_right : Option (Grid 12) := box8291_14_gram15_rightRows.map Grid.ofRows
private theorem box8291_14_gram15_right_eq : splitChild? row8291Orientation.signs box8291_14_gram13_right 0 0 0 4 (98277897800755) true = box8291_14_gram15_right := by decide +kernel

private def box8291_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram15_left.bind (run row8291Orientation.signs 32 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a5829454a250a2806290425042926121408296a28642a58294926121408296a28642a5829492612140a28642a553208296a28682949084704392618041324021404310))).map Grid.toRows)
private def box8291_14_gram16_run0 : Option (Grid 12) := box8291_14_gram16_run0Rows.map Grid.ofRows
private theorem box8291_14_gram16_run0_eq : (box8291_14_gram15_left.bind (run row8291Orientation.signs 32 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a5829454a250a2806290425042926121408296a28642a58294926121408296a28642a5829492612140a28642a553208296a28682949084704392618041324021404310)) = box8291_14_gram16_run0 := by decide +kernel

private def box8291_14_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram16_run0.bind (run row8291Orientation.signs 32 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a58294))).map Grid.toRows)
private def box8291_14_gram16_run32 : Option (Grid 12) := box8291_14_gram16_run32Rows.map Grid.ofRows
private theorem box8291_14_gram16_run32_eq : (box8291_14_gram16_run0.bind (run row8291Orientation.signs 32 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a58294)) = box8291_14_gram16_run32 := by decide +kernel

private def box8291_14_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram16_run32.bind (run row8291Orientation.signs 12 0x75b885b785a68543754354a2534265218790834032402140))).map Grid.toRows)
private def box8291_14_gram16_run64 : Option (Grid 12) := box8291_14_gram16_run64Rows.map Grid.ofRows
private theorem box8291_14_gram16_run64_eq : (box8291_14_gram16_run32.bind (run row8291Orientation.signs 12 0x75b885b785a68543754354a2534265218790834032402140)) = box8291_14_gram16_run64 := by decide +kernel

private theorem box8291_14_gram16_run : box8291_14_gram15_left.bind (run row8291Orientation.signs 76 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a5829454a250a2806290425042926121408296a28642a58294926121408296a28642a5829492612140a28642a553208296a28682949084704392618041324021404310) = box8291_14_gram16_run64 :=
  run_from_eq row8291Orientation.signs 32 44 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a5829454a250a2806290425042926121408296a28642a58294926121408296a28642a5829492612140a28642a553208296a28682949084704392618041324021404310 box8291_14_gram16_run0_eq (run_from_eq row8291Orientation.signs 32 12 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a58294 box8291_14_gram16_run32_eq (box8291_14_gram16_run64_eq))

def box8291_14_gram16 : Tree 12 := .close 76 0x75b885b785a68543754354a2534265218790834032402140a28642a58294537454a251a28062a142514290427540214053b7b387a28642a5829465a254a28296a28642a58294926187907540834021408296a28642a5829454a250a2806290425042926121408296a28642a58294926121408296a28642a5829492612140a28642a553208296a28682949084704392618041324021404310
private theorem box8291_14_gram16_checked : box8291_14_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box8291_14_gram16_run (by decide +kernel)

private def box8291_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram15_right.bind (run row8291Orientation.signs 32 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a2904250429261a04180414031879072908340a14021404310a28642a59084704354a280629042a04180414031a31043108296a28691a4829492614031a140214043104210))).map Grid.toRows)
private def box8291_14_gram17_run0 : Option (Grid 12) := box8291_14_gram17_run0Rows.map Grid.ofRows
private theorem box8291_14_gram17_run0_eq : (box8291_14_gram15_right.bind (run row8291Orientation.signs 32 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a2904250429261a04180414031879072908340a14021404310a28642a59084704354a280629042a04180414031a31043108296a28691a4829492614031a140214043104210)) = box8291_14_gram17_run0 := by decide +kernel

private def box8291_14_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_14_gram17_run0.bind (run row8291Orientation.signs 23 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a290425042))).map Grid.toRows)
private def box8291_14_gram17_run32 : Option (Grid 12) := box8291_14_gram17_run32Rows.map Grid.ofRows
private theorem box8291_14_gram17_run32_eq : (box8291_14_gram17_run0.bind (run row8291Orientation.signs 23 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a290425042)) = box8291_14_gram17_run32 := by decide +kernel

private theorem box8291_14_gram17_run : box8291_14_gram15_right.bind (run row8291Orientation.signs 55 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a2904250429261a04180414031879072908340a14021404310a28642a59084704354a280629042a04180414031a31043108296a28691a4829492614031a140214043104210) = box8291_14_gram17_run32 :=
  run_from_eq row8291Orientation.signs 32 23 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a2904250429261a04180414031879072908340a14021404310a28642a59084704354a280629042a04180414031a31043108296a28691a4829492614031a140214043104210 box8291_14_gram17_run0_eq (box8291_14_gram17_run32_eq)

def box8291_14_gram17 : Tree 12 := .close 55 0x82b7b28772b5b2a5ba83b2437243879082907540a34083403240431074b8b387a28642a58294809450a2904250429261a04180414031879072908340a14021404310a28642a59084704354a280629042a04180414031a31043108296a28691a4829492614031a140214043104210
private theorem box8291_14_gram17_checked : box8291_14_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_14_gram17_run (by decide +kernel)

def box8291_14_gram15 : Tree 12 := .split 0 0x0 0 4 (98277897800755) box8291_14_gram16 box8291_14_gram17
private theorem box8291_14_gram15_checked : box8291_14_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram15_run box8291_14_gram15_left_eq box8291_14_gram15_right_eq box8291_14_gram16_checked box8291_14_gram17_checked

def box8291_14_gram13 : Tree 12 := .split 9 0x704343104031431090847143804140314310 0 6 (93654743833775) box8291_14_gram14 box8291_14_gram15
private theorem box8291_14_gram13_checked : box8291_14_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram13_run box8291_14_gram13_left_eq box8291_14_gram13_right_eq box8291_14_gram14_checked box8291_14_gram15_checked

def box8291_14_gram11 : Tree 12 := .split 12 0x214090a46341403143107031403143107143a04140212140 0 6 (72029283308753) box8291_14_gram12 box8291_14_gram13
private theorem box8291_14_gram11_checked : box8291_14_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box8291_14_gram11_run box8291_14_gram11_left_eq box8291_14_gram11_right_eq box8291_14_gram12_checked box8291_14_gram13_checked

def box8291_14_gram1 : Tree 12 := .split 0 0x0 0 4 (82542569906521) box8291_14_gram2 box8291_14_gram11
theorem box8291_14_gram1_checked : box8291_14_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_14_gram1_run box8291_14_gram1_left_eq box8291_14_gram1_right_eq box8291_14_gram2_checked box8291_14_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
