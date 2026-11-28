module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box13.Bounds

/-! # Gram checks for row 8291 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_13_gram1_run : box8291_13_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram0_left

private def box8291_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram0_left 0 0 0 4 (82138144406005) false).map Grid.toRows)
private def box8291_13_gram1_left : Option (Grid 12) := box8291_13_gram1_leftRows.map Grid.ofRows
private theorem box8291_13_gram1_left_eq : splitChild? row8291Orientation.signs box8291_13_gram0_left 0 0 0 4 (82138144406005) false = box8291_13_gram1_left := by decide +kernel

private def box8291_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram0_left 0 0 0 4 (82138144406005) true).map Grid.toRows)
private def box8291_13_gram1_right : Option (Grid 12) := box8291_13_gram1_rightRows.map Grid.ofRows
private theorem box8291_13_gram1_right_eq : splitChild? row8291Orientation.signs box8291_13_gram0_left 0 0 0 4 (82138144406005) true = box8291_13_gram1_right := by decide +kernel

private def box8291_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram1_left.bind (run row8291Orientation.signs 2 0x90418041))).map Grid.toRows)
private def box8291_13_gram2_run0 : Option (Grid 12) := box8291_13_gram2_run0Rows.map Grid.ofRows
private theorem box8291_13_gram2_run0_eq : (box8291_13_gram1_left.bind (run row8291Orientation.signs 2 0x90418041)) = box8291_13_gram2_run0 := by decide +kernel

private theorem box8291_13_gram2_run : box8291_13_gram1_left.bind (run row8291Orientation.signs 2 0x90418041) = box8291_13_gram2_run0 :=
  box8291_13_gram2_run0_eq

private def box8291_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram2_run0 0 0 0 6 (71446237879838) false).map Grid.toRows)
private def box8291_13_gram2_left : Option (Grid 12) := box8291_13_gram2_leftRows.map Grid.ofRows
private theorem box8291_13_gram2_left_eq : splitChild? row8291Orientation.signs box8291_13_gram2_run0 0 0 0 6 (71446237879838) false = box8291_13_gram2_left := by decide +kernel

private def box8291_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram2_run0 0 0 0 6 (71446237879838) true).map Grid.toRows)
private def box8291_13_gram2_right : Option (Grid 12) := box8291_13_gram2_rightRows.map Grid.ofRows
private theorem box8291_13_gram2_right_eq : splitChild? row8291Orientation.signs box8291_13_gram2_run0 0 0 0 6 (71446237879838) true = box8291_13_gram2_right := by decide +kernel

private def box8291_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram2_left.bind (run row8291Orientation.signs 6 0x804180a640a6a096a0869064))).map Grid.toRows)
private def box8291_13_gram3_run0 : Option (Grid 12) := box8291_13_gram3_run0Rows.map Grid.ofRows
private theorem box8291_13_gram3_run0_eq : (box8291_13_gram2_left.bind (run row8291Orientation.signs 6 0x804180a640a6a096a0869064)) = box8291_13_gram3_run0 := by decide +kernel

private theorem box8291_13_gram3_run : box8291_13_gram2_left.bind (run row8291Orientation.signs 6 0x804180a640a6a096a0869064) = box8291_13_gram3_run0 :=
  box8291_13_gram3_run0_eq

def box8291_13_gram3 : Tree 12 := .close 6 0x804180a640a6a096a0869064
private theorem box8291_13_gram3_checked : box8291_13_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram3_run (by decide +kernel)

private def box8291_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062))).map Grid.toRows)
private def box8291_13_gram4_run0 : Option (Grid 12) := box8291_13_gram4_run0Rows.map Grid.ofRows
private theorem box8291_13_gram4_run0_eq : (box8291_13_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062)) = box8291_13_gram4_run0 := by decide +kernel

private theorem box8291_13_gram4_run : box8291_13_gram2_right.bind (run row8291Orientation.signs 2 0x80a68062) = box8291_13_gram4_run0 :=
  box8291_13_gram4_run0_eq

private def box8291_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram4_run0 0 0 0 4 (54910218254166) false).map Grid.toRows)
private def box8291_13_gram4_left : Option (Grid 12) := box8291_13_gram4_leftRows.map Grid.ofRows
private theorem box8291_13_gram4_left_eq : splitChild? row8291Orientation.signs box8291_13_gram4_run0 0 0 0 4 (54910218254166) false = box8291_13_gram4_left := by decide +kernel

private def box8291_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram4_run0 0 0 0 4 (54910218254166) true).map Grid.toRows)
private def box8291_13_gram4_right : Option (Grid 12) := box8291_13_gram4_rightRows.map Grid.ofRows
private theorem box8291_13_gram4_right_eq : splitChild? row8291Orientation.signs box8291_13_gram4_run0 0 0 0 4 (54910218254166) true = box8291_13_gram4_right := by decide +kernel

private def box8291_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram4_left.bind (run row8291Orientation.signs 32 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160764081307130831063a8706470838130831087a976a981a683a0a740a340a140a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310))).map Grid.toRows)
private def box8291_13_gram5_run0 : Option (Grid 12) := box8291_13_gram5_run0Rows.map Grid.ofRows
private theorem box8291_13_gram5_run0_eq : (box8291_13_gram4_left.bind (run row8291Orientation.signs 32 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160764081307130831063a8706470838130831087a976a981a683a0a740a340a140a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310)) = box8291_13_gram5_run0 := by decide +kernel

private def box8291_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram5_run0.bind (run row8291Orientation.signs 24 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160))).map Grid.toRows)
private def box8291_13_gram5_run32 : Option (Grid 12) := box8291_13_gram5_run32Rows.map Grid.ofRows
private theorem box8291_13_gram5_run32_eq : (box8291_13_gram5_run0.bind (run row8291Orientation.signs 24 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160)) = box8291_13_gram5_run32 := by decide +kernel

private theorem box8291_13_gram5_run : box8291_13_gram4_left.bind (run row8291Orientation.signs 56 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160764081307130831063a8706470838130831087a976a981a683a0a740a340a140a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310) = box8291_13_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 24 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160764081307130831063a8706470838130831087a976a981a683a0a740a340a140a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310 box8291_13_gram5_run0_eq (box8291_13_gram5_run32_eq)

def box8291_13_gram5 : Tree 12 := .close 56 0x70644073746370437061603143706170716076406310431063a8a37640766184607470647031a3806370a76074607160764081307130831063a8706470838130831087a976a981a683a0a740a340a140a32083a680a6709690a4a064a3617031a3206320a08480647143804132404310
private theorem box8291_13_gram5_checked : box8291_13_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram5_run (by decide +kernel)

private def box8291_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram4_right.bind (run row8291Orientation.signs 14 0x76909042908454a28062a28690868294908470439261804121404310))).map Grid.toRows)
private def box8291_13_gram6_run0 : Option (Grid 12) := box8291_13_gram6_run0Rows.map Grid.ofRows
private theorem box8291_13_gram6_run0_eq : (box8291_13_gram4_right.bind (run row8291Orientation.signs 14 0x76909042908454a28062a28690868294908470439261804121404310)) = box8291_13_gram6_run0 := by decide +kernel

private theorem box8291_13_gram6_run : box8291_13_gram4_right.bind (run row8291Orientation.signs 14 0x76909042908454a28062a28690868294908470439261804121404310) = box8291_13_gram6_run0 :=
  box8291_13_gram6_run0_eq

private def box8291_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram6_run0 0 0 0 6 (93328210768593) false).map Grid.toRows)
private def box8291_13_gram6_left : Option (Grid 12) := box8291_13_gram6_leftRows.map Grid.ofRows
private theorem box8291_13_gram6_left_eq : splitChild? row8291Orientation.signs box8291_13_gram6_run0 0 0 0 6 (93328210768593) false = box8291_13_gram6_left := by decide +kernel

private def box8291_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram6_run0 0 0 0 6 (93328210768593) true).map Grid.toRows)
private def box8291_13_gram6_right : Option (Grid 12) := box8291_13_gram6_rightRows.map Grid.ofRows
private theorem box8291_13_gram6_right_eq : splitChild? row8291Orientation.signs box8291_13_gram6_run0 0 0 0 6 (93328210768593) true = box8291_13_gram6_right := by decide +kernel

private def box8291_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram6_left.bind (run row8291Orientation.signs 2 0x74607640))).map Grid.toRows)
private def box8291_13_gram7_run0 : Option (Grid 12) := box8291_13_gram7_run0Rows.map Grid.ofRows
private theorem box8291_13_gram7_run0_eq : (box8291_13_gram6_left.bind (run row8291Orientation.signs 2 0x74607640)) = box8291_13_gram7_run0 := by decide +kernel

private theorem box8291_13_gram7_run : box8291_13_gram6_left.bind (run row8291Orientation.signs 2 0x74607640) = box8291_13_gram7_run0 :=
  box8291_13_gram7_run0_eq

def box8291_13_gram7 : Tree 12 := .close 2 0x74607640
private theorem box8291_13_gram7_checked : box8291_13_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram7_run (by decide +kernel)

private theorem box8291_13_gram8_run : box8291_13_gram6_right.bind (run row8291Orientation.signs 0 0x0) = box8291_13_gram6_right :=
  run_from_zero row8291Orientation.signs 0 box8291_13_gram6_right

private def box8291_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram6_right 0 0 0 4 (68524181330085) false).map Grid.toRows)
private def box8291_13_gram8_left : Option (Grid 12) := box8291_13_gram8_leftRows.map Grid.ofRows
private theorem box8291_13_gram8_left_eq : splitChild? row8291Orientation.signs box8291_13_gram6_right 0 0 0 4 (68524181330085) false = box8291_13_gram8_left := by decide +kernel

private def box8291_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram6_right 0 0 0 4 (68524181330085) true).map Grid.toRows)
private def box8291_13_gram8_right : Option (Grid 12) := box8291_13_gram8_rightRows.map Grid.ofRows
private theorem box8291_13_gram8_right_eq : splitChild? row8291Orientation.signs box8291_13_gram6_right 0 0 0 4 (68524181330085) true = box8291_13_gram8_right := by decide +kernel

private def box8291_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram8_left.bind (run row8291Orientation.signs 7 0x6430632063106084806463413240))).map Grid.toRows)
private def box8291_13_gram9_run0 : Option (Grid 12) := box8291_13_gram9_run0Rows.map Grid.ofRows
private theorem box8291_13_gram9_run0_eq : (box8291_13_gram8_left.bind (run row8291Orientation.signs 7 0x6430632063106084806463413240)) = box8291_13_gram9_run0 := by decide +kernel

private theorem box8291_13_gram9_run : box8291_13_gram8_left.bind (run row8291Orientation.signs 7 0x6430632063106084806463413240) = box8291_13_gram9_run0 :=
  box8291_13_gram9_run0_eq

def box8291_13_gram9 : Tree 12 := .close 7 0x6430632063106084806463413240
private theorem box8291_13_gram9_checked : box8291_13_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram8_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram9_run (by decide +kernel)

private def box8291_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram8_right.bind (run row8291Orientation.signs 32 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b08783a680a6a28642a590a4a364a06450a287908260754063205320a3106310a098b0978096a286a086908682949064704390425042926163418041324021404310))).map Grid.toRows)
private def box8291_13_gram10_run0 : Option (Grid 12) := box8291_13_gram10_run0Rows.map Grid.ofRows
private theorem box8291_13_gram10_run0_eq : (box8291_13_gram8_right.bind (run row8291Orientation.signs 32 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b08783a680a6a28642a590a4a364a06450a287908260754063205320a3106310a098b0978096a286a086908682949064704390425042926163418041324021404310)) = box8291_13_gram10_run0 := by decide +kernel

private def box8291_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram10_run0.bind (run row8291Orientation.signs 23 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b087))).map Grid.toRows)
private def box8291_13_gram10_run32 : Option (Grid 12) := box8291_13_gram10_run32Rows.map Grid.ofRows
private theorem box8291_13_gram10_run32_eq : (box8291_13_gram10_run0.bind (run row8291Orientation.signs 23 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b087)) = box8291_13_gram10_run32 := by decide +kernel

private theorem box8291_13_gram10_run : box8291_13_gram8_right.bind (run row8291Orientation.signs 55 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b08783a680a6a28642a590a4a364a06450a287908260754063205320a3106310a098b0978096a286a086908682949064704390425042926163418041324021404310) = box8291_13_gram10_run32 :=
  run_from_eq row8291Orientation.signs 32 23 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b08783a680a6a28642a590a4a364a06450a287908260754063205320a3106310a098b0978096a286a086908682949064704390425042926163418041324021404310 box8291_13_gram10_run0_eq (box8291_13_gram10_run32_eq)

def box8291_13_gram10 : Tree 12 := .close 55 0xb09595a454b354a3b48353a250a2b052b342952151a0b290b980b480a340834053403240a140b09853b7b387b08783a680a6a28642a590a4a364a06450a287908260754063205320a3106310a098b0978096a286a086908682949064704390425042926163418041324021404310
private theorem box8291_13_gram10_checked : box8291_13_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram8_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram10_run (by decide +kernel)

def box8291_13_gram8 : Tree 12 := .split 0 0x0 0 4 (68524181330085) box8291_13_gram9 box8291_13_gram10
private theorem box8291_13_gram8_checked : box8291_13_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram8_run box8291_13_gram8_left_eq box8291_13_gram8_right_eq box8291_13_gram9_checked box8291_13_gram10_checked

def box8291_13_gram6 : Tree 12 := .split 14 0x76909042908454a28062a28690868294908470439261804121404310 0 6 (93328210768593) box8291_13_gram7 box8291_13_gram8
private theorem box8291_13_gram6_checked : box8291_13_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram6_run box8291_13_gram6_left_eq box8291_13_gram6_right_eq box8291_13_gram7_checked box8291_13_gram8_checked

def box8291_13_gram4 : Tree 12 := .split 2 0x80a68062 0 4 (54910218254166) box8291_13_gram5 box8291_13_gram6
private theorem box8291_13_gram4_checked : box8291_13_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram4_run box8291_13_gram4_left_eq box8291_13_gram4_right_eq box8291_13_gram5_checked box8291_13_gram6_checked

def box8291_13_gram2 : Tree 12 := .split 2 0x90418041 0 6 (71446237879838) box8291_13_gram3 box8291_13_gram4
private theorem box8291_13_gram2_checked : box8291_13_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram2_run box8291_13_gram2_left_eq box8291_13_gram2_right_eq box8291_13_gram3_checked box8291_13_gram4_checked

private def box8291_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram1_right.bind (run row8291Orientation.signs 12 0x214040314310634170314031431071435042a04140212140))).map Grid.toRows)
private def box8291_13_gram11_run0 : Option (Grid 12) := box8291_13_gram11_run0Rows.map Grid.ofRows
private theorem box8291_13_gram11_run0_eq : (box8291_13_gram1_right.bind (run row8291Orientation.signs 12 0x214040314310634170314031431071435042a04140212140)) = box8291_13_gram11_run0 := by decide +kernel

private theorem box8291_13_gram11_run : box8291_13_gram1_right.bind (run row8291Orientation.signs 12 0x214040314310634170314031431071435042a04140212140) = box8291_13_gram11_run0 :=
  box8291_13_gram11_run0_eq

private def box8291_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram11_run0 0 0 0 6 (71668443424138) false).map Grid.toRows)
private def box8291_13_gram11_left : Option (Grid 12) := box8291_13_gram11_leftRows.map Grid.ofRows
private theorem box8291_13_gram11_left_eq : splitChild? row8291Orientation.signs box8291_13_gram11_run0 0 0 0 6 (71668443424138) false = box8291_13_gram11_left := by decide +kernel

private def box8291_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram11_run0 0 0 0 6 (71668443424138) true).map Grid.toRows)
private def box8291_13_gram11_right : Option (Grid 12) := box8291_13_gram11_rightRows.map Grid.ofRows
private theorem box8291_13_gram11_right_eq : splitChild? row8291Orientation.signs box8291_13_gram11_run0 0 0 0 6 (71668443424138) true = box8291_13_gram11_right := by decide +kernel

private def box8291_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram11_left.bind (run row8291Orientation.signs 5 0x30616031632063103210))).map Grid.toRows)
private def box8291_13_gram12_run0 : Option (Grid 12) := box8291_13_gram12_run0Rows.map Grid.ofRows
private theorem box8291_13_gram12_run0_eq : (box8291_13_gram11_left.bind (run row8291Orientation.signs 5 0x30616031632063103210)) = box8291_13_gram12_run0 := by decide +kernel

private theorem box8291_13_gram12_run : box8291_13_gram11_left.bind (run row8291Orientation.signs 5 0x30616031632063103210) = box8291_13_gram12_run0 :=
  box8291_13_gram12_run0_eq

def box8291_13_gram12 : Tree 12 := .close 5 0x30616031632063103210
private theorem box8291_13_gram12_checked : box8291_13_gram12.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram12_run (by decide +kernel)

private def box8291_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram11_right.bind (run row8291Orientation.signs 14 0xa28670434310403132404310829690a490849261a341804140314310))).map Grid.toRows)
private def box8291_13_gram13_run0 : Option (Grid 12) := box8291_13_gram13_run0Rows.map Grid.ofRows
private theorem box8291_13_gram13_run0_eq : (box8291_13_gram11_right.bind (run row8291Orientation.signs 14 0xa28670434310403132404310829690a490849261a341804140314310)) = box8291_13_gram13_run0 := by decide +kernel

private theorem box8291_13_gram13_run : box8291_13_gram11_right.bind (run row8291Orientation.signs 14 0xa28670434310403132404310829690a490849261a341804140314310) = box8291_13_gram13_run0 :=
  box8291_13_gram13_run0_eq

private def box8291_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram13_run0 0 0 0 6 (93439313540743) false).map Grid.toRows)
private def box8291_13_gram13_left : Option (Grid 12) := box8291_13_gram13_leftRows.map Grid.ofRows
private theorem box8291_13_gram13_left_eq : splitChild? row8291Orientation.signs box8291_13_gram13_run0 0 0 0 6 (93439313540743) false = box8291_13_gram13_left := by decide +kernel

private def box8291_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram13_run0 0 0 0 6 (93439313540743) true).map Grid.toRows)
private def box8291_13_gram13_right : Option (Grid 12) := box8291_13_gram13_rightRows.map Grid.ofRows
private theorem box8291_13_gram13_right_eq : splitChild? row8291Orientation.signs box8291_13_gram13_run0 0 0 0 6 (93439313540743) true = box8291_13_gram13_right := by decide +kernel

private def box8291_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram13_left.bind (run row8291Orientation.signs 32 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a36075406130213063203210a098b3878296a28642a58294908454a2926190618790834072306130213063205320321083a690a680a6a286a0868294a36492619061326021606310))).map Grid.toRows)
private def box8291_13_gram14_run0 : Option (Grid 12) := box8291_13_gram14_run0Rows.map Grid.ofRows
private theorem box8291_13_gram14_run0_eq : (box8291_13_gram13_left.bind (run row8291Orientation.signs 32 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a36075406130213063203210a098b3878296a28642a58294908454a2926190618790834072306130213063205320321083a690a680a6a286a0868294a36492619061326021606310)) = box8291_13_gram14_run0 := by decide +kernel

private def box8291_13_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram14_run0.bind (run row8291Orientation.signs 31 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a360754061302130))).map Grid.toRows)
private def box8291_13_gram14_run32 : Option (Grid 12) := box8291_13_gram14_run32Rows.map Grid.ofRows
private theorem box8291_13_gram14_run32_eq : (box8291_13_gram14_run0.bind (run row8291Orientation.signs 31 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a360754061302130)) = box8291_13_gram14_run32 := by decide +kernel

private theorem box8291_13_gram14_run : box8291_13_gram13_left.bind (run row8291Orientation.signs 63 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a36075406130213063203210a098b3878296a28642a58294908454a2926190618790834072306130213063205320321083a690a680a6a286a0868294a36492619061326021606310) = box8291_13_gram14_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a36075406130213063203210a098b3878296a28642a58294908454a2926190618790834072306130213063205320321083a690a680a6a286a0868294a36492619061326021606310 box8291_13_gram14_run0_eq (box8291_13_gram14_run32_eq)

def box8291_13_gram14 : Tree 12 := .close 63 0x72b882b772b5b2a58294ba837543b243724354a253a2a321879021303210b38783a6a286428642a58294a164b4837063532187907690a36075406130213063203210a098b3878296a28642a58294908454a2926190618790834072306130213063205320321083a690a680a6a286a0868294a36492619061326021606310
private theorem box8291_13_gram14_checked : box8291_13_gram14.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram14_run (by decide +kernel)

private def box8291_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram13_right.bind (run row8291Orientation.signs 1 0x5320))).map Grid.toRows)
private def box8291_13_gram15_run0 : Option (Grid 12) := box8291_13_gram15_run0Rows.map Grid.ofRows
private theorem box8291_13_gram15_run0_eq : (box8291_13_gram13_right.bind (run row8291Orientation.signs 1 0x5320)) = box8291_13_gram15_run0 := by decide +kernel

private theorem box8291_13_gram15_run : box8291_13_gram13_right.bind (run row8291Orientation.signs 1 0x5320) = box8291_13_gram15_run0 :=
  box8291_13_gram15_run0_eq

private def box8291_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram15_run0 0 0 0 4 (97590935407737) false).map Grid.toRows)
private def box8291_13_gram15_left : Option (Grid 12) := box8291_13_gram15_leftRows.map Grid.ofRows
private theorem box8291_13_gram15_left_eq : splitChild? row8291Orientation.signs box8291_13_gram15_run0 0 0 0 4 (97590935407737) false = box8291_13_gram15_left := by decide +kernel

private def box8291_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_13_gram15_run0 0 0 0 4 (97590935407737) true).map Grid.toRows)
private def box8291_13_gram15_right : Option (Grid 12) := box8291_13_gram15_rightRows.map Grid.ofRows
private theorem box8291_13_gram15_right_eq : splitChild? row8291Orientation.signs box8291_13_gram15_run0 0 0 0 4 (97590935407737) true = box8291_13_gram15_right := by decide +kernel

private def box8291_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram15_left.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b24354a250a2879075403240b3878296a28642a5829454a250a290429261879083402140a28642a58296a28682949084704380629042829192618041a34021404310))).map Grid.toRows)
private def box8291_13_gram16_run0 : Option (Grid 12) := box8291_13_gram16_run0Rows.map Grid.ofRows
private theorem box8291_13_gram16_run0_eq : (box8291_13_gram15_left.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b24354a250a2879075403240b3878296a28642a5829454a250a290429261879083402140a28642a58296a28682949084704380629042829192618041a34021404310)) = box8291_13_gram16_run0 := by decide +kernel

private def box8291_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram16_run0.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b243))).map Grid.toRows)
private def box8291_13_gram16_run32 : Option (Grid 12) := box8291_13_gram16_run32Rows.map Grid.ofRows
private theorem box8291_13_gram16_run32_eq : (box8291_13_gram16_run0.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b243)) = box8291_13_gram16_run32 := by decide +kernel

private def box8291_13_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram16_run32.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140))).map Grid.toRows)
private def box8291_13_gram16_run64 : Option (Grid 12) := box8291_13_gram16_run64Rows.map Grid.ofRows
private theorem box8291_13_gram16_run64_eq : (box8291_13_gram16_run32.bind (run row8291Orientation.signs 32 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140)) = box8291_13_gram16_run64 := by decide +kernel

private def box8291_13_gram16_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram16_run64.bind (run row8291Orientation.signs 5 0x509454a2509290629052))).map Grid.toRows)
private def box8291_13_gram16_run96 : Option (Grid 12) := box8291_13_gram16_run96Rows.map Grid.ofRows
private theorem box8291_13_gram16_run96_eq : (box8291_13_gram16_run64.bind (run row8291Orientation.signs 5 0x509454a2509290629052)) = box8291_13_gram16_run96 := by decide +kernel

private theorem box8291_13_gram16_run : box8291_13_gram15_left.bind (run row8291Orientation.signs 101 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b24354a250a2879075403240b3878296a28642a5829454a250a290429261879083402140a28642a58296a28682949084704380629042829192618041a34021404310) = box8291_13_gram16_run96 :=
  run_from_eq row8291Orientation.signs 32 69 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b24354a250a2879075403240b3878296a28642a5829454a250a290429261879083402140a28642a58296a28682949084704380629042829192618041a34021404310 box8291_13_gram16_run0_eq (run_from_eq row8291Orientation.signs 32 37 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b243 box8291_13_gram16_run32_eq (run_from_eq row8291Orientation.signs 32 5 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140 box8291_13_gram16_run64_eq (box8291_13_gram16_run96_eq)))

def box8291_13_gram16 : Tree 12 := .close 101 0x509454a2509290629052926192519521214050b9b9a895a885b7b087a28642a595a4829485a3754354a253a251a28062ba52b052a342a14291425142904292618790b970a34032402140a098b087a286b2a542a5829453745074b0737543b24354a253a250a28062b052914290429261b98053403240214053b7b487b387a28642a582945074b073b24354a250a2879075403240b3878296a28642a5829454a250a290429261879083402140a28642a58296a28682949084704380629042829192618041a34021404310
private theorem box8291_13_gram16_checked : box8291_13_gram16.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box8291_13_gram16_run (by decide +kernel)

private def box8291_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram15_right.bind (run row8291Orientation.signs 32 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6a28642a563a4704380629042a04180414031879082607540a3408340a1404310a286829480949084704354a2904250429261a04180414031a140214043104210))).map Grid.toRows)
private def box8291_13_gram17_run0 : Option (Grid 12) := box8291_13_gram17_run0Rows.map Grid.ofRows
private theorem box8291_13_gram17_run0_eq : (box8291_13_gram15_right.bind (run row8291Orientation.signs 32 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6a28642a563a4704380629042a04180414031879082607540a3408340a1404310a286829480949084704354a2904250429261a04180414031a140214043104210)) = box8291_13_gram17_run0 := by decide +kernel

private def box8291_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram17_run0.bind (run row8291Orientation.signs 32 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6))).map Grid.toRows)
private def box8291_13_gram17_run32 : Option (Grid 12) := box8291_13_gram17_run32Rows.map Grid.ofRows
private theorem box8291_13_gram17_run32_eq : (box8291_13_gram17_run0.bind (run row8291Orientation.signs 32 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6)) = box8291_13_gram17_run32 := by decide +kernel

private def box8291_13_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_13_gram17_run32.bind (run row8291Orientation.signs 4 0x98529261859095a8))).map Grid.toRows)
private def box8291_13_gram17_run64 : Option (Grid 12) := box8291_13_gram17_run64Rows.map Grid.ofRows
private theorem box8291_13_gram17_run64_eq : (box8291_13_gram17_run32.bind (run row8291Orientation.signs 4 0x98529261859095a8)) = box8291_13_gram17_run64 := by decide +kernel

private theorem box8291_13_gram17_run : box8291_13_gram15_right.bind (run row8291Orientation.signs 68 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6a28642a563a4704380629042a04180414031879082607540a3408340a1404310a286829480949084704354a2904250429261a04180414031a140214043104210) = box8291_13_gram17_run64 :=
  run_from_eq row8291Orientation.signs 32 36 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6a28642a563a4704380629042a04180414031879082607540a3408340a1404310a286829480949084704354a2904250429261a04180414031a140214043104210 box8291_13_gram17_run0_eq (run_from_eq row8291Orientation.signs 32 4 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6 box8291_13_gram17_run32_eq (box8291_13_gram17_run64_eq))

def box8291_13_gram17 : Tree 12 := .close 68 0x98529261859095a885b782b7829672b5b2a595a491a48294908485a3ba837543b243724354a253a250a2926187907290a340834053403240a14021405320431053b7b487b38783a6a28642a563a4704380629042a04180414031879082607540a3408340a1404310a286829480949084704354a2904250429261a04180414031a140214043104210
private theorem box8291_13_gram17_checked : box8291_13_gram17.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box8291_13_gram17_run (by decide +kernel)

def box8291_13_gram15 : Tree 12 := .split 1 0x5320 0 4 (97590935407737) box8291_13_gram16 box8291_13_gram17
private theorem box8291_13_gram15_checked : box8291_13_gram15.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram15_run box8291_13_gram15_left_eq box8291_13_gram15_right_eq box8291_13_gram16_checked box8291_13_gram17_checked

def box8291_13_gram13 : Tree 12 := .split 14 0xa28670434310403132404310829690a490849261a341804140314310 0 6 (93439313540743) box8291_13_gram14 box8291_13_gram15
private theorem box8291_13_gram13_checked : box8291_13_gram13.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram13_run box8291_13_gram13_left_eq box8291_13_gram13_right_eq box8291_13_gram14_checked box8291_13_gram15_checked

def box8291_13_gram11 : Tree 12 := .split 12 0x214040314310634170314031431071435042a04140212140 0 6 (71668443424138) box8291_13_gram12 box8291_13_gram13
private theorem box8291_13_gram11_checked : box8291_13_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box8291_13_gram11_run box8291_13_gram11_left_eq box8291_13_gram11_right_eq box8291_13_gram12_checked box8291_13_gram13_checked

def box8291_13_gram1 : Tree 12 := .split 0 0x0 0 4 (82138144406005) box8291_13_gram2 box8291_13_gram11
theorem box8291_13_gram1_checked : box8291_13_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_13_gram1_run box8291_13_gram1_left_eq box8291_13_gram1_right_eq box8291_13_gram2_checked box8291_13_gram11_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
