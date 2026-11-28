module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box06.Bounds

/-! # Gram checks for row 29512 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_6_gram1_run : box29512_6_gram0_left.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram0_left :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram0_left

private def box29512_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram0_left 0 0 0 8 (115447380884958) false).map Grid.toRows)
private def box29512_6_gram1_left : Option (Grid 12) := box29512_6_gram1_leftRows.map Grid.ofRows
private theorem box29512_6_gram1_left_eq : splitChild? row29512Orientation.signs box29512_6_gram0_left 0 0 0 8 (115447380884958) false = box29512_6_gram1_left := by decide +kernel

private def box29512_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram0_left 0 0 0 8 (115447380884958) true).map Grid.toRows)
private def box29512_6_gram1_right : Option (Grid 12) := box29512_6_gram1_rightRows.map Grid.ofRows
private theorem box29512_6_gram1_right_eq : splitChild? row29512Orientation.signs box29512_6_gram0_left 0 0 0 8 (115447380884958) true = box29512_6_gram1_right := by decide +kernel

private def box29512_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340))).map Grid.toRows)
private def box29512_6_gram2_run0 : Option (Grid 12) := box29512_6_gram2_run0Rows.map Grid.ofRows
private theorem box29512_6_gram2_run0_eq : (box29512_6_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340)) = box29512_6_gram2_run0 := by decide +kernel

private theorem box29512_6_gram2_run : box29512_6_gram1_left.bind (run row29512Orientation.signs 3 0x8130a0828340) = box29512_6_gram2_run0 :=
  box29512_6_gram2_run0_eq

private def box29512_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram2_run0 0 0 4 8 (-159796477886777) false).map Grid.toRows)
private def box29512_6_gram2_left : Option (Grid 12) := box29512_6_gram2_leftRows.map Grid.ofRows
private theorem box29512_6_gram2_left_eq : splitChild? row29512Orientation.signs box29512_6_gram2_run0 0 0 4 8 (-159796477886777) false = box29512_6_gram2_left := by decide +kernel

private def box29512_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram2_run0 0 0 4 8 (-159796477886777) true).map Grid.toRows)
private def box29512_6_gram2_right : Option (Grid 12) := box29512_6_gram2_rightRows.map Grid.ofRows
private theorem box29512_6_gram2_right_eq : splitChild? row29512Orientation.signs box29512_6_gram2_run0 0 0 4 8 (-159796477886777) true = box29512_6_gram2_right := by decide +kernel

private def box29512_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a05380535041541054a885a35083834085a380438340))).map Grid.toRows)
private def box29512_6_gram3_run0 : Option (Grid 12) := box29512_6_gram3_run0Rows.map Grid.ofRows
private theorem box29512_6_gram3_run0_eq : (box29512_6_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a05380535041541054a885a35083834085a380438340)) = box29512_6_gram3_run0 := by decide +kernel

private theorem box29512_6_gram3_run : box29512_6_gram2_left.bind (run row29512Orientation.signs 13 0x80a4a083a05380535041541054a885a35083834085a380438340) = box29512_6_gram3_run0 :=
  box29512_6_gram3_run0_eq

def box29512_6_gram3 : Tree 12 := .close 13 0x80a4a083a05380535041541054a885a35083834085a380438340
private theorem box29512_6_gram3_checked : box29512_6_gram3.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram3_run (by decide +kernel)

private def box29512_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram2_right.bind (run row29512Orientation.signs 8 0x84708740871087a481a4a740a140a084))).map Grid.toRows)
private def box29512_6_gram4_run0 : Option (Grid 12) := box29512_6_gram4_run0Rows.map Grid.ofRows
private theorem box29512_6_gram4_run0_eq : (box29512_6_gram2_right.bind (run row29512Orientation.signs 8 0x84708740871087a481a4a740a140a084)) = box29512_6_gram4_run0 := by decide +kernel

private theorem box29512_6_gram4_run : box29512_6_gram2_right.bind (run row29512Orientation.signs 8 0x84708740871087a481a4a740a140a084) = box29512_6_gram4_run0 :=
  box29512_6_gram4_run0_eq

def box29512_6_gram4 : Tree 12 := .close 8 0x84708740871087a481a4a740a140a084
private theorem box29512_6_gram4_checked : box29512_6_gram4.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram4_run (by decide +kernel)

def box29512_6_gram2 : Tree 12 := .split 3 0x8130a0828340 4 8 (-159796477886777) box29512_6_gram3 box29512_6_gram4
private theorem box29512_6_gram2_checked : box29512_6_gram2.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram2_run box29512_6_gram2_left_eq box29512_6_gram2_right_eq box29512_6_gram3_checked box29512_6_gram4_checked

private theorem box29512_6_gram5_run : box29512_6_gram1_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram1_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram1_right

private def box29512_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram1_right 0 0 4 8 (-159796477886777) false).map Grid.toRows)
private def box29512_6_gram5_left : Option (Grid 12) := box29512_6_gram5_leftRows.map Grid.ofRows
private theorem box29512_6_gram5_left_eq : splitChild? row29512Orientation.signs box29512_6_gram1_right 0 0 4 8 (-159796477886777) false = box29512_6_gram5_left := by decide +kernel

private def box29512_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram1_right 0 0 4 8 (-159796477886777) true).map Grid.toRows)
private def box29512_6_gram5_right : Option (Grid 12) := box29512_6_gram5_rightRows.map Grid.ofRows
private theorem box29512_6_gram5_right_eq : splitChild? row29512Orientation.signs box29512_6_gram1_right 0 0 4 8 (-159796477886777) true = box29512_6_gram5_right := by decide +kernel

private def box29512_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram5_left.bind (run row29512Orientation.signs 32 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a13280328791768196718761327097407340714021308374a283a253708280329781768187613280618581a48194a17485a394835283618390837632803263858194a784837485a39483639887a48374))).map Grid.toRows)
private def box29512_6_gram6_run0 : Option (Grid 12) := box29512_6_gram6_run0Rows.map Grid.ofRows
private theorem box29512_6_gram6_run0_eq : (box29512_6_gram5_left.bind (run row29512Orientation.signs 32 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a13280328791768196718761327097407340714021308374a283a253708280329781768187613280618581a48194a17485a394835283618390837632803263858194a784837485a39483639887a48374)) = box29512_6_gram6_run0 := by decide +kernel

private def box29512_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram6_run0.bind (run row29512Orientation.signs 32 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a1328032879176819671876132709740))).map Grid.toRows)
private def box29512_6_gram6_run32 : Option (Grid 12) := box29512_6_gram6_run32Rows.map Grid.ofRows
private theorem box29512_6_gram6_run32_eq : (box29512_6_gram6_run0.bind (run row29512Orientation.signs 32 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a1328032879176819671876132709740)) = box29512_6_gram6_run32 := by decide +kernel

private def box29512_6_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram6_run32.bind (run row29512Orientation.signs 5 0x60746093908364737692))).map Grid.toRows)
private def box29512_6_gram6_run64 : Option (Grid 12) := box29512_6_gram6_run64Rows.map Grid.ofRows
private theorem box29512_6_gram6_run64_eq : (box29512_6_gram6_run32.bind (run row29512Orientation.signs 5 0x60746093908364737692)) = box29512_6_gram6_run64 := by decide +kernel

private theorem box29512_6_gram6_run : box29512_6_gram5_left.bind (run row29512Orientation.signs 69 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a13280328791768196718761327097407340714021308374a283a253708280329781768187613280618581a48194a17485a394835283618390837632803263858194a784837485a39483639887a48374) = box29512_6_gram6_run64 :=
  run_from_eq row29512Orientation.signs 32 37 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a13280328791768196718761327097407340714021308374a283a253708280329781768187613280618581a48194a17485a394835283618390837632803263858194a784837485a39483639887a48374 box29512_6_gram6_run0_eq (run_from_eq row29512Orientation.signs 32 5 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a1328032879176819671876132709740 box29512_6_gram6_run32_eq (box29512_6_gram6_run64_eq))

def box29512_6_gram6 : Tree 12 := .close 69 0x607460939083647376929671976197407340714076b964b994a8649896b763b7b497b397a9866385618581a4837485a397839483928370828672a13280328791768196718761327097407340714021308374a283a253708280329781768187613280618581a48194a17485a394835283618390837632803263858194a784837485a39483639887a48374
private theorem box29512_6_gram6_checked : box29512_6_gram6.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram6_run (by decide +kernel)

private theorem box29512_6_gram7_run : box29512_6_gram5_right.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram5_right :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram5_right

private def box29512_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram5_right 0 0 0 8 (160910657686000) false).map Grid.toRows)
private def box29512_6_gram7_left : Option (Grid 12) := box29512_6_gram7_leftRows.map Grid.ofRows
private theorem box29512_6_gram7_left_eq : splitChild? row29512Orientation.signs box29512_6_gram5_right 0 0 0 8 (160910657686000) false = box29512_6_gram7_left := by decide +kernel

private def box29512_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram5_right 0 0 0 8 (160910657686000) true).map Grid.toRows)
private def box29512_6_gram7_right : Option (Grid 12) := box29512_6_gram7_rightRows.map Grid.ofRows
private theorem box29512_6_gram7_right_eq : splitChild? row29512Orientation.signs box29512_6_gram5_right 0 0 0 8 (160910657686000) true = box29512_6_gram7_right := by decide +kernel

private theorem box29512_6_gram8_run : box29512_6_gram7_left.bind (run row29512Orientation.signs 0 0x0) = box29512_6_gram7_left :=
  run_from_zero row29512Orientation.signs 0 box29512_6_gram7_left

private def box29512_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram7_left 0 0 4 8 (-136507749586644) false).map Grid.toRows)
private def box29512_6_gram8_left : Option (Grid 12) := box29512_6_gram8_leftRows.map Grid.ofRows
private theorem box29512_6_gram8_left_eq : splitChild? row29512Orientation.signs box29512_6_gram7_left 0 0 4 8 (-136507749586644) false = box29512_6_gram8_left := by decide +kernel

private def box29512_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram7_left 0 0 4 8 (-136507749586644) true).map Grid.toRows)
private def box29512_6_gram8_right : Option (Grid 12) := box29512_6_gram8_rightRows.map Grid.ofRows
private theorem box29512_6_gram8_right_eq : splitChild? row29512Orientation.signs box29512_6_gram7_left 0 0 4 8 (-136507749586644) true = box29512_6_gram8_right := by decide +kernel

private def box29512_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram8_left.bind (run row29512Orientation.signs 12 0x81a4a082a132213085a3a2833280837487a485a4a784a284))).map Grid.toRows)
private def box29512_6_gram9_run0 : Option (Grid 12) := box29512_6_gram9_run0Rows.map Grid.ofRows
private theorem box29512_6_gram9_run0_eq : (box29512_6_gram8_left.bind (run row29512Orientation.signs 12 0x81a4a082a132213085a3a2833280837487a485a4a784a284)) = box29512_6_gram9_run0 := by decide +kernel

private theorem box29512_6_gram9_run : box29512_6_gram8_left.bind (run row29512Orientation.signs 12 0x81a4a082a132213085a3a2833280837487a485a4a784a284) = box29512_6_gram9_run0 :=
  box29512_6_gram9_run0_eq

private def box29512_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram9_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box29512_6_gram9_left : Option (Grid 12) := box29512_6_gram9_leftRows.map Grid.ofRows
private theorem box29512_6_gram9_left_eq : splitChild? row29512Orientation.signs box29512_6_gram9_run0 0 0 0 8 (138179019285479) false = box29512_6_gram9_left := by decide +kernel

private def box29512_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram9_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box29512_6_gram9_right : Option (Grid 12) := box29512_6_gram9_rightRows.map Grid.ofRows
private theorem box29512_6_gram9_right_eq : splitChild? row29512Orientation.signs box29512_6_gram9_run0 0 0 0 8 (138179019285479) true = box29512_6_gram9_right := by decide +kernel

private def box29512_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram9_left.bind (run row29512Orientation.signs 6 0xa783a78287a0a78087408340))).map Grid.toRows)
private def box29512_6_gram10_run0 : Option (Grid 12) := box29512_6_gram10_run0Rows.map Grid.ofRows
private theorem box29512_6_gram10_run0_eq : (box29512_6_gram9_left.bind (run row29512Orientation.signs 6 0xa783a78287a0a78087408340)) = box29512_6_gram10_run0 := by decide +kernel

private theorem box29512_6_gram10_run : box29512_6_gram9_left.bind (run row29512Orientation.signs 6 0xa783a78287a0a78087408340) = box29512_6_gram10_run0 :=
  box29512_6_gram10_run0_eq

def box29512_6_gram10 : Tree 12 := .close 6 0xa783a78287a0a78087408340
private theorem box29512_6_gram10_checked : box29512_6_gram10.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram10_run (by decide +kernel)

private def box29512_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram9_right.bind (run row29512Orientation.signs 20 0x87408764708264727681648187616451618581a4a18485a342a3a283548142803280834081408130))).map Grid.toRows)
private def box29512_6_gram11_run0 : Option (Grid 12) := box29512_6_gram11_run0Rows.map Grid.ofRows
private theorem box29512_6_gram11_run0_eq : (box29512_6_gram9_right.bind (run row29512Orientation.signs 20 0x87408764708264727681648187616451618581a4a18485a342a3a283548142803280834081408130)) = box29512_6_gram11_run0 := by decide +kernel

private theorem box29512_6_gram11_run : box29512_6_gram9_right.bind (run row29512Orientation.signs 20 0x87408764708264727681648187616451618581a4a18485a342a3a283548142803280834081408130) = box29512_6_gram11_run0 :=
  box29512_6_gram11_run0_eq

def box29512_6_gram11 : Tree 12 := .close 20 0x87408764708264727681648187616451618581a4a18485a342a3a283548142803280834081408130
private theorem box29512_6_gram11_checked : box29512_6_gram11.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram11_run (by decide +kernel)

def box29512_6_gram9 : Tree 12 := .split 12 0x81a4a082a132213085a3a2833280837487a485a4a784a284 0 8 (138179019285479) box29512_6_gram10 box29512_6_gram11
private theorem box29512_6_gram9_checked : box29512_6_gram9.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram9_run box29512_6_gram9_left_eq box29512_6_gram9_right_eq box29512_6_gram10_checked box29512_6_gram11_checked

private def box29512_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram8_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_6_gram12_run0 : Option (Grid 12) := box29512_6_gram12_run0Rows.map Grid.ofRows
private theorem box29512_6_gram12_run0_eq : (box29512_6_gram8_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_6_gram12_run0 := by decide +kernel

private theorem box29512_6_gram12_run : box29512_6_gram8_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_6_gram12_run0 :=
  box29512_6_gram12_run0_eq

private def box29512_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram12_run0 0 0 0 8 (138179019285479) false).map Grid.toRows)
private def box29512_6_gram12_left : Option (Grid 12) := box29512_6_gram12_leftRows.map Grid.ofRows
private theorem box29512_6_gram12_left_eq : splitChild? row29512Orientation.signs box29512_6_gram12_run0 0 0 0 8 (138179019285479) false = box29512_6_gram12_left := by decide +kernel

private def box29512_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram12_run0 0 0 0 8 (138179019285479) true).map Grid.toRows)
private def box29512_6_gram12_right : Option (Grid 12) := box29512_6_gram12_rightRows.map Grid.ofRows
private theorem box29512_6_gram12_right_eq : splitChild? row29512Orientation.signs box29512_6_gram12_run0 0 0 0 8 (138179019285479) true = box29512_6_gram12_right := by decide +kernel

private def box29512_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram12_left.bind (run row29512Orientation.signs 8 0xa274a283a78042803280874083408720))).map Grid.toRows)
private def box29512_6_gram13_run0 : Option (Grid 12) := box29512_6_gram13_run0Rows.map Grid.ofRows
private theorem box29512_6_gram13_run0_eq : (box29512_6_gram12_left.bind (run row29512Orientation.signs 8 0xa274a283a78042803280874083408720)) = box29512_6_gram13_run0 := by decide +kernel

private theorem box29512_6_gram13_run : box29512_6_gram12_left.bind (run row29512Orientation.signs 8 0xa274a283a78042803280874083408720) = box29512_6_gram13_run0 :=
  box29512_6_gram13_run0_eq

def box29512_6_gram13 : Tree 12 := .close 8 0xa274a283a78042803280874083408720
private theorem box29512_6_gram13_checked : box29512_6_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram13_run (by decide +kernel)

private def box29512_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram12_right.bind (run row29512Orientation.signs 8 0xa08484a0a087a784a082874087424280))).map Grid.toRows)
private def box29512_6_gram14_run0 : Option (Grid 12) := box29512_6_gram14_run0Rows.map Grid.ofRows
private theorem box29512_6_gram14_run0_eq : (box29512_6_gram12_right.bind (run row29512Orientation.signs 8 0xa08484a0a087a784a082874087424280)) = box29512_6_gram14_run0 := by decide +kernel

private theorem box29512_6_gram14_run : box29512_6_gram12_right.bind (run row29512Orientation.signs 8 0xa08484a0a087a784a082874087424280) = box29512_6_gram14_run0 :=
  box29512_6_gram14_run0_eq

def box29512_6_gram14 : Tree 12 := .close 8 0xa08484a0a087a784a082874087424280
private theorem box29512_6_gram14_checked : box29512_6_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram14_run (by decide +kernel)

def box29512_6_gram12 : Tree 12 := .split 1 0xa284 0 8 (138179019285479) box29512_6_gram13 box29512_6_gram14
private theorem box29512_6_gram12_checked : box29512_6_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram12_run box29512_6_gram12_left_eq box29512_6_gram12_right_eq box29512_6_gram13_checked box29512_6_gram14_checked

def box29512_6_gram8 : Tree 12 := .split 0 0x0 4 8 (-136507749586644) box29512_6_gram9 box29512_6_gram12
private theorem box29512_6_gram8_checked : box29512_6_gram8.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram8_run box29512_6_gram8_left_eq box29512_6_gram8_right_eq box29512_6_gram9_checked box29512_6_gram12_checked

private def box29512_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram7_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_6_gram15_run0 : Option (Grid 12) := box29512_6_gram15_run0Rows.map Grid.ofRows
private theorem box29512_6_gram15_run0_eq : (box29512_6_gram7_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_6_gram15_run0 := by decide +kernel

private theorem box29512_6_gram15_run : box29512_6_gram7_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_6_gram15_run0 :=
  box29512_6_gram15_run0_eq

private def box29512_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram15_run0 0 0 4 8 (-136507749586644) false).map Grid.toRows)
private def box29512_6_gram15_left : Option (Grid 12) := box29512_6_gram15_leftRows.map Grid.ofRows
private theorem box29512_6_gram15_left_eq : splitChild? row29512Orientation.signs box29512_6_gram15_run0 0 0 4 8 (-136507749586644) false = box29512_6_gram15_left := by decide +kernel

private def box29512_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram15_run0 0 0 4 8 (-136507749586644) true).map Grid.toRows)
private def box29512_6_gram15_right : Option (Grid 12) := box29512_6_gram15_rightRows.map Grid.ofRows
private theorem box29512_6_gram15_right_eq : splitChild? row29512Orientation.signs box29512_6_gram15_run0 0 0 4 8 (-136507749586644) true = box29512_6_gram15_right := by decide +kernel

private def box29512_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084))).map Grid.toRows)
private def box29512_6_gram16_run0 : Option (Grid 12) := box29512_6_gram16_run0Rows.map Grid.ofRows
private theorem box29512_6_gram16_run0_eq : (box29512_6_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084)) = box29512_6_gram16_run0 := by decide +kernel

private theorem box29512_6_gram16_run : box29512_6_gram15_left.bind (run row29512Orientation.signs 3 0x85a4a2849084) = box29512_6_gram16_run0 :=
  box29512_6_gram16_run0_eq

private def box29512_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram16_run0 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box29512_6_gram16_left : Option (Grid 12) := box29512_6_gram16_leftRows.map Grid.ofRows
private theorem box29512_6_gram16_left_eq : splitChild? row29512Orientation.signs box29512_6_gram16_run0 0 0 0 8 (183642296086521) false = box29512_6_gram16_left := by decide +kernel

private def box29512_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram16_run0 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box29512_6_gram16_right : Option (Grid 12) := box29512_6_gram16_rightRows.map Grid.ofRows
private theorem box29512_6_gram16_right_eq : splitChild? row29512Orientation.signs box29512_6_gram16_run0 0 0 0 8 (183642296086521) true = box29512_6_gram16_right := by decide +kernel

private def box29512_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram16_left.bind (run row29512Orientation.signs 16 0xb1658791968197406185948161a581a4a13281302130632085a3a28332808340))).map Grid.toRows)
private def box29512_6_gram17_run0 : Option (Grid 12) := box29512_6_gram17_run0Rows.map Grid.ofRows
private theorem box29512_6_gram17_run0_eq : (box29512_6_gram16_left.bind (run row29512Orientation.signs 16 0xb1658791968197406185948161a581a4a13281302130632085a3a28332808340)) = box29512_6_gram17_run0 := by decide +kernel

private theorem box29512_6_gram17_run : box29512_6_gram16_left.bind (run row29512Orientation.signs 16 0xb1658791968197406185948161a581a4a13281302130632085a3a28332808340) = box29512_6_gram17_run0 :=
  box29512_6_gram17_run0_eq

private def box29512_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram17_run0 0 0 4 8 (-148152113736711) false).map Grid.toRows)
private def box29512_6_gram17_left : Option (Grid 12) := box29512_6_gram17_leftRows.map Grid.ofRows
private theorem box29512_6_gram17_left_eq : splitChild? row29512Orientation.signs box29512_6_gram17_run0 0 0 4 8 (-148152113736711) false = box29512_6_gram17_left := by decide +kernel

private def box29512_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram17_run0 0 0 4 8 (-148152113736711) true).map Grid.toRows)
private def box29512_6_gram17_right : Option (Grid 12) := box29512_6_gram17_rightRows.map Grid.ofRows
private theorem box29512_6_gram17_right_eq : splitChild? row29512Orientation.signs box29512_6_gram17_run0 0 0 4 8 (-148152113736711) true = box29512_6_gram17_right := by decide +kernel

private def box29512_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram17_left.bind (run row29512Orientation.signs 32 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b58364832183708286726172879197817681948163815381b8719671876197407340714094302130b186618581a48194908485a37082978176819481328087408340))).map Grid.toRows)
private def box29512_6_gram18_run0 : Option (Grid 12) := box29512_6_gram18_run0Rows.map Grid.ofRows
private theorem box29512_6_gram18_run0_eq : (box29512_6_gram17_left.bind (run row29512Orientation.signs 32 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b58364832183708286726172879197817681948163815381b8719671876197407340714094302130b186618581a48194908485a37082978176819481328087408340)) = box29512_6_gram18_run0 := by decide +kernel

private def box29512_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram18_run0.bind (run row29512Orientation.signs 31 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b583))).map Grid.toRows)
private def box29512_6_gram18_run32 : Option (Grid 12) := box29512_6_gram18_run32Rows.map Grid.ofRows
private theorem box29512_6_gram18_run32_eq : (box29512_6_gram18_run0.bind (run row29512Orientation.signs 31 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b583)) = box29512_6_gram18_run32 := by decide +kernel

private theorem box29512_6_gram18_run : box29512_6_gram17_left.bind (run row29512Orientation.signs 63 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b58364832183708286726172879197817681948163815381b8719671876197407340714094302130b186618581a48194908485a37082978176819481328087408340) = box29512_6_gram18_run32 :=
  run_from_eq row29512Orientation.signs 32 31 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b58364832183708286726172879197817681948163815381b8719671876197407340714094302130b186618581a48194908485a37082978176819481328087408340 box29512_6_gram18_run0_eq (box29512_6_gram18_run32_eq)

def box29512_6_gram18 : Tree 12 := .close 63 0x6094907460746473708260828791649176819481648163819671867197618761872176219740734071402130321063b996b7b38561858194837485a3b58364832183708286726172879197817681948163815381b8719671876197407340714094302130b186618581a48194908485a37082978176819481328087408340
private theorem box29512_6_gram18_checked : box29512_6_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram18_run (by decide +kernel)

private def box29512_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram17_right.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a084a283708276818761a341a0416185a18485a32183879176818140813081a432808340))).map Grid.toRows)
private def box29512_6_gram19_run0 : Option (Grid 12) := box29512_6_gram19_run0Rows.map Grid.ofRows
private theorem box29512_6_gram19_run0_eq : (box29512_6_gram17_right.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a084a283708276818761a341a0416185a18485a32183879176818140813081a432808340)) = box29512_6_gram19_run0 := by decide +kernel

private theorem box29512_6_gram19_run : box29512_6_gram17_right.bind (run row29512Orientation.signs 24 0xa165a6726172a740a1407140a084a283708276818761a341a0416185a18485a32183879176818140813081a432808340) = box29512_6_gram19_run0 :=
  box29512_6_gram19_run0_eq

def box29512_6_gram19 : Tree 12 := .close 24 0xa165a6726172a740a1407140a084a283708276818761a341a0416185a18485a32183879176818140813081a432808340
private theorem box29512_6_gram19_checked : box29512_6_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram19_run (by decide +kernel)

def box29512_6_gram17 : Tree 12 := .split 16 0xb1658791968197406185948161a581a4a13281302130632085a3a28332808340 4 8 (-148152113736711) box29512_6_gram18 box29512_6_gram19
private theorem box29512_6_gram17_checked : box29512_6_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram17_run box29512_6_gram17_left_eq box29512_6_gram17_right_eq box29512_6_gram18_checked box29512_6_gram19_checked

private def box29512_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram16_right.bind (run row29512Orientation.signs 32 0x8761872171402130321061858165216585a352838143708286726172768153818721834071408130213032106185218381437082803287919740834081302130908485a38032948132808740834081408320))).map Grid.toRows)
private def box29512_6_gram20_run0 : Option (Grid 12) := box29512_6_gram20_run0Rows.map Grid.ofRows
private theorem box29512_6_gram20_run0_eq : (box29512_6_gram16_right.bind (run row29512Orientation.signs 32 0x8761872171402130321061858165216585a352838143708286726172768153818721834071408130213032106185218381437082803287919740834081302130908485a38032948132808740834081408320)) = box29512_6_gram20_run0 := by decide +kernel

private def box29512_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram20_run0.bind (run row29512Orientation.signs 9 0x8761872171402130321061858165216585a3))).map Grid.toRows)
private def box29512_6_gram20_run32 : Option (Grid 12) := box29512_6_gram20_run32Rows.map Grid.ofRows
private theorem box29512_6_gram20_run32_eq : (box29512_6_gram20_run0.bind (run row29512Orientation.signs 9 0x8761872171402130321061858165216585a3)) = box29512_6_gram20_run32 := by decide +kernel

private theorem box29512_6_gram20_run : box29512_6_gram16_right.bind (run row29512Orientation.signs 41 0x8761872171402130321061858165216585a352838143708286726172768153818721834071408130213032106185218381437082803287919740834081302130908485a38032948132808740834081408320) = box29512_6_gram20_run32 :=
  run_from_eq row29512Orientation.signs 32 9 0x8761872171402130321061858165216585a352838143708286726172768153818721834071408130213032106185218381437082803287919740834081302130908485a38032948132808740834081408320 box29512_6_gram20_run0_eq (box29512_6_gram20_run32_eq)

def box29512_6_gram20 : Tree 12 := .close 41 0x8761872171402130321061858165216585a352838143708286726172768153818721834071408130213032106185218381437082803287919740834081302130908485a38032948132808740834081408320
private theorem box29512_6_gram20_checked : box29512_6_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram20_run (by decide +kernel)

def box29512_6_gram16 : Tree 12 := .split 3 0x85a4a2849084 0 8 (183642296086521) box29512_6_gram17 box29512_6_gram20
private theorem box29512_6_gram16_checked : box29512_6_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram16_run box29512_6_gram16_left_eq box29512_6_gram16_right_eq box29512_6_gram17_checked box29512_6_gram20_checked

private def box29512_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram15_right.bind (run row29512Orientation.signs 1 0x8374))).map Grid.toRows)
private def box29512_6_gram21_run0 : Option (Grid 12) := box29512_6_gram21_run0Rows.map Grid.ofRows
private theorem box29512_6_gram21_run0_eq : (box29512_6_gram15_right.bind (run row29512Orientation.signs 1 0x8374)) = box29512_6_gram21_run0 := by decide +kernel

private theorem box29512_6_gram21_run : box29512_6_gram15_right.bind (run row29512Orientation.signs 1 0x8374) = box29512_6_gram21_run0 :=
  box29512_6_gram21_run0_eq

private def box29512_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram21_run0 0 0 0 8 (183642296086521) false).map Grid.toRows)
private def box29512_6_gram21_left : Option (Grid 12) := box29512_6_gram21_leftRows.map Grid.ofRows
private theorem box29512_6_gram21_left_eq : splitChild? row29512Orientation.signs box29512_6_gram21_run0 0 0 0 8 (183642296086521) false = box29512_6_gram21_left := by decide +kernel

private def box29512_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram21_run0 0 0 0 8 (183642296086521) true).map Grid.toRows)
private def box29512_6_gram21_right : Option (Grid 12) := box29512_6_gram21_rightRows.map Grid.ofRows
private theorem box29512_6_gram21_right_eq : splitChild? row29512Orientation.signs box29512_6_gram21_run0 0 0 0 8 (183642296086521) true = box29512_6_gram21_right := by decide +kernel

private def box29512_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram21_left.bind (run row29512Orientation.signs 8 0x52a3a2832130a2844280328083408130))).map Grid.toRows)
private def box29512_6_gram22_run0 : Option (Grid 12) := box29512_6_gram22_run0Rows.map Grid.ofRows
private theorem box29512_6_gram22_run0_eq : (box29512_6_gram21_left.bind (run row29512Orientation.signs 8 0x52a3a2832130a2844280328083408130)) = box29512_6_gram22_run0 := by decide +kernel

private theorem box29512_6_gram22_run : box29512_6_gram21_left.bind (run row29512Orientation.signs 8 0x52a3a2832130a2844280328083408130) = box29512_6_gram22_run0 :=
  box29512_6_gram22_run0_eq

private def box29512_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram22_run0 0 0 4 8 (-124863385436578) false).map Grid.toRows)
private def box29512_6_gram22_left : Option (Grid 12) := box29512_6_gram22_leftRows.map Grid.ofRows
private theorem box29512_6_gram22_left_eq : splitChild? row29512Orientation.signs box29512_6_gram22_run0 0 0 4 8 (-124863385436578) false = box29512_6_gram22_left := by decide +kernel

private def box29512_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram22_run0 0 0 4 8 (-124863385436578) true).map Grid.toRows)
private def box29512_6_gram22_right : Option (Grid 12) := box29512_6_gram22_rightRows.map Grid.ofRows
private theorem box29512_6_gram22_right_eq : splitChild? row29512Orientation.signs box29512_6_gram22_run0 0 0 4 8 (-124863385436578) true = box29512_6_gram22_right := by decide +kernel

private def box29512_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram22_left.bind (run row29512Orientation.signs 32 0x8310817661a5a685a16587a46184a67264727681648142a0a740a1407140a084a283708264328791638187616351a341a0419740618581a4a18485a390838532a1327681948142803280874083408140))).map Grid.toRows)
private def box29512_6_gram23_run0 : Option (Grid 12) := box29512_6_gram23_run0Rows.map Grid.ofRows
private theorem box29512_6_gram23_run0_eq : (box29512_6_gram22_left.bind (run row29512Orientation.signs 32 0x8310817661a5a685a16587a46184a67264727681648142a0a740a1407140a084a283708264328791638187616351a341a0419740618581a4a18485a390838532a1327681948142803280874083408140)) = box29512_6_gram23_run0 := by decide +kernel

private def box29512_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram23_run0.bind (run row29512Orientation.signs 8 0x8310817661a5a685a16587a46184a672))).map Grid.toRows)
private def box29512_6_gram23_run32 : Option (Grid 12) := box29512_6_gram23_run32Rows.map Grid.ofRows
private theorem box29512_6_gram23_run32_eq : (box29512_6_gram23_run0.bind (run row29512Orientation.signs 8 0x8310817661a5a685a16587a46184a672)) = box29512_6_gram23_run32 := by decide +kernel

private theorem box29512_6_gram23_run : box29512_6_gram22_left.bind (run row29512Orientation.signs 40 0x8310817661a5a685a16587a46184a67264727681648142a0a740a1407140a084a283708264328791638187616351a341a0419740618581a4a18485a390838532a1327681948142803280874083408140) = box29512_6_gram23_run32 :=
  run_from_eq row29512Orientation.signs 32 8 0x8310817661a5a685a16587a46184a67264727681648142a0a740a1407140a084a283708264328791638187616351a341a0419740618581a4a18485a390838532a1327681948142803280874083408140 box29512_6_gram23_run0_eq (box29512_6_gram23_run32_eq)

def box29512_6_gram23 : Tree 12 := .close 40 0x8310817661a5a685a16587a46184a67264727681648142a0a740a1407140a084a283708264328791638187616351a341a0419740618581a4a18485a390838532a1327681948142803280874083408140
private theorem box29512_6_gram23_checked : box29512_6_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram23_run (by decide +kernel)

private def box29512_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram22_right.bind (run row29512Orientation.signs 25 0x86718741718661a5a6727681a65187406187618587a485a3a283a740a340a14061a585a4a084a04181a4a184a13283408140))).map Grid.toRows)
private def box29512_6_gram24_run0 : Option (Grid 12) := box29512_6_gram24_run0Rows.map Grid.ofRows
private theorem box29512_6_gram24_run0_eq : (box29512_6_gram22_right.bind (run row29512Orientation.signs 25 0x86718741718661a5a6727681a65187406187618587a485a3a283a740a340a14061a585a4a084a04181a4a184a13283408140)) = box29512_6_gram24_run0 := by decide +kernel

private theorem box29512_6_gram24_run : box29512_6_gram22_right.bind (run row29512Orientation.signs 25 0x86718741718661a5a6727681a65187406187618587a485a3a283a740a340a14061a585a4a084a04181a4a184a13283408140) = box29512_6_gram24_run0 :=
  box29512_6_gram24_run0_eq

def box29512_6_gram24 : Tree 12 := .close 25 0x86718741718661a5a6727681a65187406187618587a485a3a283a740a340a14061a585a4a084a04181a4a184a13283408140
private theorem box29512_6_gram24_checked : box29512_6_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram24_run (by decide +kernel)

def box29512_6_gram22 : Tree 12 := .split 8 0x52a3a2832130a2844280328083408130 4 8 (-124863385436578) box29512_6_gram23 box29512_6_gram24
private theorem box29512_6_gram22_checked : box29512_6_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram22_run box29512_6_gram22_left_eq box29512_6_gram22_right_eq box29512_6_gram23_checked box29512_6_gram24_checked

private def box29512_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram21_right.bind (run row29512Orientation.signs 6 0xa28421309084328081308320))).map Grid.toRows)
private def box29512_6_gram25_run0 : Option (Grid 12) := box29512_6_gram25_run0Rows.map Grid.ofRows
private theorem box29512_6_gram25_run0_eq : (box29512_6_gram21_right.bind (run row29512Orientation.signs 6 0xa28421309084328081308320)) = box29512_6_gram25_run0 := by decide +kernel

private theorem box29512_6_gram25_run : box29512_6_gram21_right.bind (run row29512Orientation.signs 6 0xa28421309084328081308320) = box29512_6_gram25_run0 :=
  box29512_6_gram25_run0_eq

private def box29512_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram25_run0 0 0 4 8 (-124863385436578) false).map Grid.toRows)
private def box29512_6_gram25_left : Option (Grid 12) := box29512_6_gram25_leftRows.map Grid.ofRows
private theorem box29512_6_gram25_left_eq : splitChild? row29512Orientation.signs box29512_6_gram25_run0 0 0 4 8 (-124863385436578) false = box29512_6_gram25_left := by decide +kernel

private def box29512_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram25_run0 0 0 4 8 (-124863385436578) true).map Grid.toRows)
private def box29512_6_gram25_right : Option (Grid 12) := box29512_6_gram25_rightRows.map Grid.ofRows
private theorem box29512_6_gram25_right_eq : splitChild? row29512Orientation.signs box29512_6_gram25_run0 0 0 4 8 (-124863385436578) true = box29512_6_gram25_right := by decide +kernel

private def box29512_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram25_left.bind (run row29512Orientation.signs 10 0x618561a5a18485a3a1328130632085a4a2838340))).map Grid.toRows)
private def box29512_6_gram26_run0 : Option (Grid 12) := box29512_6_gram26_run0Rows.map Grid.ofRows
private theorem box29512_6_gram26_run0_eq : (box29512_6_gram25_left.bind (run row29512Orientation.signs 10 0x618561a5a18485a3a1328130632085a4a2838340)) = box29512_6_gram26_run0 := by decide +kernel

private theorem box29512_6_gram26_run : box29512_6_gram25_left.bind (run row29512Orientation.signs 10 0x618561a5a18485a3a1328130632085a4a2838340) = box29512_6_gram26_run0 :=
  box29512_6_gram26_run0_eq

private def box29512_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram26_run0 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box29512_6_gram26_left : Option (Grid 12) := box29512_6_gram26_leftRows.map Grid.ofRows
private theorem box29512_6_gram26_left_eq : splitChild? row29512Orientation.signs box29512_6_gram26_run0 0 0 0 8 (195008115286782) false = box29512_6_gram26_left := by decide +kernel

private def box29512_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram26_run0 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box29512_6_gram26_right : Option (Grid 12) := box29512_6_gram26_rightRows.map Grid.ofRows
private theorem box29512_6_gram26_right_eq : splitChild? row29512Orientation.signs box29512_6_gram26_run0 0 0 0 8 (195008115286782) true = box29512_6_gram26_right := by decide +kernel

private def box29512_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram26_left.bind (run row29512Orientation.signs 32 0x87618721762171407186817661a5a685a165a684708286726172768164818761872121306185a184618485a321836472874264327681638153814280328083408140))).map Grid.toRows)
private def box29512_6_gram27_run0 : Option (Grid 12) := box29512_6_gram27_run0Rows.map Grid.ofRows
private theorem box29512_6_gram27_run0_eq : (box29512_6_gram26_left.bind (run row29512Orientation.signs 32 0x87618721762171407186817661a5a685a165a684708286726172768164818761872121306185a184618485a321836472874264327681638153814280328083408140)) = box29512_6_gram27_run0 := by decide +kernel

private def box29512_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram27_run0.bind (run row29512Orientation.signs 1 0x8761))).map Grid.toRows)
private def box29512_6_gram27_run32 : Option (Grid 12) := box29512_6_gram27_run32Rows.map Grid.ofRows
private theorem box29512_6_gram27_run32_eq : (box29512_6_gram27_run0.bind (run row29512Orientation.signs 1 0x8761)) = box29512_6_gram27_run32 := by decide +kernel

private theorem box29512_6_gram27_run : box29512_6_gram26_left.bind (run row29512Orientation.signs 33 0x87618721762171407186817661a5a685a165a684708286726172768164818761872121306185a184618485a321836472874264327681638153814280328083408140) = box29512_6_gram27_run32 :=
  run_from_eq row29512Orientation.signs 32 1 0x87618721762171407186817661a5a685a165a684708286726172768164818761872121306185a184618485a321836472874264327681638153814280328083408140 box29512_6_gram27_run0_eq (box29512_6_gram27_run32_eq)

def box29512_6_gram27 : Tree 12 := .close 33 0x87618721762171407186817661a5a685a165a684708286726172768164818761872121306185a184618485a321836472874264327681638153814280328083408140
private theorem box29512_6_gram27_checked : box29512_6_gram27.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram27_run (by decide +kernel)

private def box29512_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram26_right.bind (run row29512Orientation.signs 2 0x30848320))).map Grid.toRows)
private def box29512_6_gram28_run0 : Option (Grid 12) := box29512_6_gram28_run0Rows.map Grid.ofRows
private theorem box29512_6_gram28_run0_eq : (box29512_6_gram26_right.bind (run row29512Orientation.signs 2 0x30848320)) = box29512_6_gram28_run0 := by decide +kernel

private theorem box29512_6_gram28_run : box29512_6_gram26_right.bind (run row29512Orientation.signs 2 0x30848320) = box29512_6_gram28_run0 :=
  box29512_6_gram28_run0_eq

def box29512_6_gram28 : Tree 12 := .close 2 0x30848320
private theorem box29512_6_gram28_checked : box29512_6_gram28.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram28_run (by decide +kernel)

def box29512_6_gram26 : Tree 12 := .split 10 0x618561a5a18485a3a1328130632085a4a2838340 0 8 (195008115286782) box29512_6_gram27 box29512_6_gram28
private theorem box29512_6_gram26_checked : box29512_6_gram26.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram26_run box29512_6_gram26_left_eq box29512_6_gram26_right_eq box29512_6_gram27_checked box29512_6_gram28_checked

private def box29512_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram25_right.bind (run row29512Orientation.signs 7 0xa283974085a4a284948142808140))).map Grid.toRows)
private def box29512_6_gram29_run0 : Option (Grid 12) := box29512_6_gram29_run0Rows.map Grid.ofRows
private theorem box29512_6_gram29_run0_eq : (box29512_6_gram25_right.bind (run row29512Orientation.signs 7 0xa283974085a4a284948142808140)) = box29512_6_gram29_run0 := by decide +kernel

private theorem box29512_6_gram29_run : box29512_6_gram25_right.bind (run row29512Orientation.signs 7 0xa283974085a4a284948142808140) = box29512_6_gram29_run0 :=
  box29512_6_gram29_run0_eq

private def box29512_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram29_run0 0 0 0 8 (195008115286782) false).map Grid.toRows)
private def box29512_6_gram29_left : Option (Grid 12) := box29512_6_gram29_leftRows.map Grid.ofRows
private theorem box29512_6_gram29_left_eq : splitChild? row29512Orientation.signs box29512_6_gram29_run0 0 0 0 8 (195008115286782) false = box29512_6_gram29_left := by decide +kernel

private def box29512_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_6_gram29_run0 0 0 0 8 (195008115286782) true).map Grid.toRows)
private def box29512_6_gram29_right : Option (Grid 12) := box29512_6_gram29_rightRows.map Grid.ofRows
private theorem box29512_6_gram29_right_eq : splitChild? row29512Orientation.signs box29512_6_gram29_run0 0 0 0 8 (195008115286782) true = box29512_6_gram29_right := by decide +kernel

private def box29512_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram29_left.bind (run row29512Orientation.signs 32 0x706460437082768164816381867187618741718661a5a165a68461846084768164816451a685618585a3647276815481a34187406320a18485a38742a132428083408140))).map Grid.toRows)
private def box29512_6_gram30_run0 : Option (Grid 12) := box29512_6_gram30_run0Rows.map Grid.ofRows
private theorem box29512_6_gram30_run0_eq : (box29512_6_gram29_left.bind (run row29512Orientation.signs 32 0x706460437082768164816381867187618741718661a5a165a68461846084768164816451a685618585a3647276815481a34187406320a18485a38742a132428083408140)) = box29512_6_gram30_run0 := by decide +kernel

private def box29512_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram30_run0.bind (run row29512Orientation.signs 2 0x70646043))).map Grid.toRows)
private def box29512_6_gram30_run32 : Option (Grid 12) := box29512_6_gram30_run32Rows.map Grid.ofRows
private theorem box29512_6_gram30_run32_eq : (box29512_6_gram30_run0.bind (run row29512Orientation.signs 2 0x70646043)) = box29512_6_gram30_run32 := by decide +kernel

private theorem box29512_6_gram30_run : box29512_6_gram29_left.bind (run row29512Orientation.signs 34 0x706460437082768164816381867187618741718661a5a165a68461846084768164816451a685618585a3647276815481a34187406320a18485a38742a132428083408140) = box29512_6_gram30_run32 :=
  run_from_eq row29512Orientation.signs 32 2 0x706460437082768164816381867187618741718661a5a165a68461846084768164816451a685618585a3647276815481a34187406320a18485a38742a132428083408140 box29512_6_gram30_run0_eq (box29512_6_gram30_run32_eq)

def box29512_6_gram30 : Tree 12 := .close 34 0x706460437082768164816381867187618741718661a5a165a68461846084768164816451a685618585a3647276815481a34187406320a18485a38742a132428083408140
private theorem box29512_6_gram30_checked : box29512_6_gram30.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box29512_6_gram30_run (by decide +kernel)

private def box29512_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram29_right.bind (run row29512Orientation.signs 32 0x62717621213032107186217661a5a165a684867261727681648187217140648761a57082a6728672617276818721a1407140a784a0847082a0418721a7402130a6856185a184a08485a3a28321836472a1328791768132808740834081408320))).map Grid.toRows)
private def box29512_6_gram31_run0 : Option (Grid 12) := box29512_6_gram31_run0Rows.map Grid.ofRows
private theorem box29512_6_gram31_run0_eq : (box29512_6_gram29_right.bind (run row29512Orientation.signs 32 0x62717621213032107186217661a5a165a684867261727681648187217140648761a57082a6728672617276818721a1407140a784a0847082a0418721a7402130a6856185a184a08485a3a28321836472a1328791768132808740834081408320)) = box29512_6_gram31_run0 := by decide +kernel

private def box29512_6_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_6_gram31_run0.bind (run row29512Orientation.signs 16 0x62717621213032107186217661a5a165a6848672617276816481872171406487))).map Grid.toRows)
private def box29512_6_gram31_run32 : Option (Grid 12) := box29512_6_gram31_run32Rows.map Grid.ofRows
private theorem box29512_6_gram31_run32_eq : (box29512_6_gram31_run0.bind (run row29512Orientation.signs 16 0x62717621213032107186217661a5a165a6848672617276816481872171406487)) = box29512_6_gram31_run32 := by decide +kernel

private theorem box29512_6_gram31_run : box29512_6_gram29_right.bind (run row29512Orientation.signs 48 0x62717621213032107186217661a5a165a684867261727681648187217140648761a57082a6728672617276818721a1407140a784a0847082a0418721a7402130a6856185a184a08485a3a28321836472a1328791768132808740834081408320) = box29512_6_gram31_run32 :=
  run_from_eq row29512Orientation.signs 32 16 0x62717621213032107186217661a5a165a684867261727681648187217140648761a57082a6728672617276818721a1407140a784a0847082a0418721a7402130a6856185a184a08485a3a28321836472a1328791768132808740834081408320 box29512_6_gram31_run0_eq (box29512_6_gram31_run32_eq)

def box29512_6_gram31 : Tree 12 := .close 48 0x62717621213032107186217661a5a165a684867261727681648187217140648761a57082a6728672617276818721a1407140a784a0847082a0418721a7402130a6856185a184a08485a3a28321836472a1328791768132808740834081408320
private theorem box29512_6_gram31_checked : box29512_6_gram31.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box29512_6_gram31_run (by decide +kernel)

def box29512_6_gram29 : Tree 12 := .split 7 0xa283974085a4a284948142808140 0 8 (195008115286782) box29512_6_gram30 box29512_6_gram31
private theorem box29512_6_gram29_checked : box29512_6_gram29.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram29_run box29512_6_gram29_left_eq box29512_6_gram29_right_eq box29512_6_gram30_checked box29512_6_gram31_checked

def box29512_6_gram25 : Tree 12 := .split 6 0xa28421309084328081308320 4 8 (-124863385436578) box29512_6_gram26 box29512_6_gram29
private theorem box29512_6_gram25_checked : box29512_6_gram25.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram25_run box29512_6_gram25_left_eq box29512_6_gram25_right_eq box29512_6_gram26_checked box29512_6_gram29_checked

def box29512_6_gram21 : Tree 12 := .split 1 0x8374 0 8 (183642296086521) box29512_6_gram22 box29512_6_gram25
private theorem box29512_6_gram21_checked : box29512_6_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram21_run box29512_6_gram21_left_eq box29512_6_gram21_right_eq box29512_6_gram22_checked box29512_6_gram25_checked

def box29512_6_gram15 : Tree 12 := .split 1 0x8320 4 8 (-136507749586644) box29512_6_gram16 box29512_6_gram21
private theorem box29512_6_gram15_checked : box29512_6_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram15_run box29512_6_gram15_left_eq box29512_6_gram15_right_eq box29512_6_gram16_checked box29512_6_gram21_checked

def box29512_6_gram7 : Tree 12 := .split 0 0x0 0 8 (160910657686000) box29512_6_gram8 box29512_6_gram15
private theorem box29512_6_gram7_checked : box29512_6_gram7.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram7_run box29512_6_gram7_left_eq box29512_6_gram7_right_eq box29512_6_gram8_checked box29512_6_gram15_checked

def box29512_6_gram5 : Tree 12 := .split 0 0x0 4 8 (-159796477886777) box29512_6_gram6 box29512_6_gram7
private theorem box29512_6_gram5_checked : box29512_6_gram5.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box29512_6_gram5_run box29512_6_gram5_left_eq box29512_6_gram5_right_eq box29512_6_gram6_checked box29512_6_gram7_checked

def box29512_6_gram1 : Tree 12 := .split 0 0x0 0 8 (115447380884958) box29512_6_gram2 box29512_6_gram5
theorem box29512_6_gram1_checked : box29512_6_gram1.checkToFrom row29512Orientation.signs (fun _ => false) box29512_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29512_6_gram1_run box29512_6_gram1_left_eq box29512_6_gram1_right_eq box29512_6_gram2_checked box29512_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
