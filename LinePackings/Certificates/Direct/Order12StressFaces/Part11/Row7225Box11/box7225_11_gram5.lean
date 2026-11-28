module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

/-! # Gram checks for row 7225 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box7225_11_gram5_run : box7225_11_gram4_left.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram4_left :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram4_left

private def box7225_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram4_left 0 0 3 5 (-71177256309251) false).map Grid.toRows)
private def box7225_11_gram5_left : Option (Grid 12) := box7225_11_gram5_leftRows.map Grid.ofRows
private theorem box7225_11_gram5_left_eq : splitChild? row7225Orientation.signs box7225_11_gram4_left 0 0 3 5 (-71177256309251) false = box7225_11_gram5_left := by decide +kernel

private def box7225_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram4_left 0 0 3 5 (-71177256309251) true).map Grid.toRows)
private def box7225_11_gram5_right : Option (Grid 12) := box7225_11_gram5_rightRows.map Grid.ofRows
private theorem box7225_11_gram5_right_eq : splitChild? row7225Orientation.signs box7225_11_gram4_left 0 0 3 5 (-71177256309251) true = box7225_11_gram5_right := by decide +kernel

private def box7225_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163))).map Grid.toRows)
private def box7225_11_gram6_run0 : Option (Grid 12) := box7225_11_gram6_run0Rows.map Grid.ofRows
private theorem box7225_11_gram6_run0_eq : (box7225_11_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163)) = box7225_11_gram6_run0 := by decide +kernel

private theorem box7225_11_gram6_run : box7225_11_gram5_left.bind (run row7225Orientation.signs 5 0x50866521758351835163) = box7225_11_gram6_run0 :=
  box7225_11_gram6_run0_eq

private def box7225_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram6_run0 0 0 3 10 (-67838761100689) false).map Grid.toRows)
private def box7225_11_gram6_left : Option (Grid 12) := box7225_11_gram6_leftRows.map Grid.ofRows
private theorem box7225_11_gram6_left_eq : splitChild? row7225Orientation.signs box7225_11_gram6_run0 0 0 3 10 (-67838761100689) false = box7225_11_gram6_left := by decide +kernel

private def box7225_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram6_run0 0 0 3 10 (-67838761100689) true).map Grid.toRows)
private def box7225_11_gram6_right : Option (Grid 12) := box7225_11_gram6_rightRows.map Grid.ofRows
private theorem box7225_11_gram6_right_eq : splitChild? row7225Orientation.signs box7225_11_gram6_run0 0 0 3 10 (-67838761100689) true = box7225_11_gram6_right := by decide +kernel

private def box7225_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873))).map Grid.toRows)
private def box7225_11_gram7_run0 : Option (Grid 12) := box7225_11_gram7_run0Rows.map Grid.ofRows
private theorem box7225_11_gram7_run0_eq : (box7225_11_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873)) = box7225_11_gram7_run0 := by decide +kernel

private theorem box7225_11_gram7_run : box7225_11_gram6_left.bind (run row7225Orientation.signs 6 0x875353a787a5a38575a3a873) = box7225_11_gram7_run0 :=
  box7225_11_gram7_run0_eq

def box7225_11_gram7 : Tree 12 := .close 6 0x875353a787a5a38575a3a873
private theorem box7225_11_gram7_checked : box7225_11_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram7_run (by decide +kernel)

private theorem box7225_11_gram8_run : box7225_11_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram6_right

private def box7225_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram6_right 0 0 0 5 (65827962082100) false).map Grid.toRows)
private def box7225_11_gram8_left : Option (Grid 12) := box7225_11_gram8_leftRows.map Grid.ofRows
private theorem box7225_11_gram8_left_eq : splitChild? row7225Orientation.signs box7225_11_gram6_right 0 0 0 5 (65827962082100) false = box7225_11_gram8_left := by decide +kernel

private def box7225_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram6_right 0 0 0 5 (65827962082100) true).map Grid.toRows)
private def box7225_11_gram8_right : Option (Grid 12) := box7225_11_gram8_rightRows.map Grid.ofRows
private theorem box7225_11_gram8_right_eq : splitChild? row7225Orientation.signs box7225_11_gram6_right 0 0 0 5 (65827962082100) true = box7225_11_gram8_right := by decide +kernel

private def box7225_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310))).map Grid.toRows)
private def box7225_11_gram9_run0 : Option (Grid 12) := box7225_11_gram9_run0Rows.map Grid.ofRows
private theorem box7225_11_gram9_run0_eq : (box7225_11_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310)) = box7225_11_gram9_run0 := by decide +kernel

private theorem box7225_11_gram9_run : box7225_11_gram8_left.bind (run row7225Orientation.signs 3 0x715051305310) = box7225_11_gram9_run0 :=
  box7225_11_gram9_run0_eq

def box7225_11_gram9 : Tree 12 := .close 3 0x715051305310
private theorem box7225_11_gram9_checked : box7225_11_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram9_run (by decide +kernel)

private theorem box7225_11_gram10_run : box7225_11_gram8_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram8_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram8_right

private def box7225_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram8_right 0 0 3 5 (-94017899261327) false).map Grid.toRows)
private def box7225_11_gram10_left : Option (Grid 12) := box7225_11_gram10_leftRows.map Grid.ofRows
private theorem box7225_11_gram10_left_eq : splitChild? row7225Orientation.signs box7225_11_gram8_right 0 0 3 5 (-94017899261327) false = box7225_11_gram10_left := by decide +kernel

private def box7225_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram8_right 0 0 3 5 (-94017899261327) true).map Grid.toRows)
private def box7225_11_gram10_right : Option (Grid 12) := box7225_11_gram10_rightRows.map Grid.ofRows
private theorem box7225_11_gram10_right_eq : splitChild? row7225Orientation.signs box7225_11_gram8_right 0 0 3 5 (-94017899261327) true = box7225_11_gram10_right := by decide +kernel

private def box7225_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram10_left.bind (run row7225Orientation.signs 32 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b0658065a1546183608381636431658086504310803160314031431081536153b0624051a6316531b8a7b5a7b187b5867583a183518386735163a8538753a6536153))).map Grid.toRows)
private def box7225_11_gram11_run0 : Option (Grid 12) := box7225_11_gram11_run0Rows.map Grid.ofRows
private theorem box7225_11_gram11_run0_eq : (box7225_11_gram10_left.bind (run row7225Orientation.signs 32 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b0658065a1546183608381636431658086504310803160314031431081536153b0624051a6316531b8a7b5a7b187b5867583a183518386735163a8538753a6536153)) = box7225_11_gram11_run0 := by decide +kernel

private def box7225_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram11_run0.bind (run row7225Orientation.signs 32 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b065))).map Grid.toRows)
private def box7225_11_gram11_run32 : Option (Grid 12) := box7225_11_gram11_run32Rows.map Grid.ofRows
private theorem box7225_11_gram11_run32_eq : (box7225_11_gram11_run0.bind (run row7225Orientation.signs 32 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b065)) = box7225_11_gram11_run32 := by decide +kernel

private def box7225_11_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram11_run32.bind (run row7225Orientation.signs 8 0xa05454a34351a051405154b654a6b586))).map Grid.toRows)
private def box7225_11_gram11_run64 : Option (Grid 12) := box7225_11_gram11_run64Rows.map Grid.ofRows
private theorem box7225_11_gram11_run64_eq : (box7225_11_gram11_run32.bind (run row7225Orientation.signs 8 0xa05454a34351a051405154b654a6b586)) = box7225_11_gram11_run64 := by decide +kernel

private theorem box7225_11_gram11_run : box7225_11_gram10_left.bind (run row7225Orientation.signs 72 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b0658065a1546183608381636431658086504310803160314031431081536153b0624051a6316531b8a7b5a7b187b5867583a183518386735163a8538753a6536153) = box7225_11_gram11_run64 :=
  run_from_eq row7225Orientation.signs 32 40 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b0658065a1546183608381636431658086504310803160314031431081536153b0624051a6316531b8a7b5a7b187b5867583a183518386735163a8538753a6536153 box7225_11_gram11_run0_eq (run_from_eq row7225Orientation.signs 32 8 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b065 box7225_11_gram11_run32_eq (box7225_11_gram11_run64_eq))

def box7225_11_gram11 : Tree 12 := .close 72 0xa05454a34351a051405154b654a6b58653865186a086508664b5a0856085a865b4658065a15454a3a6536453615354a164814381b57184316580b8708650813053865186b08650868465b165a165b0658065a1546183608381636431658086504310803160314031431081536153b0624051a6316531b8a7b5a7b187b5867583a183518386735163a8538753a6536153
private theorem box7225_11_gram11_checked : box7225_11_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram11_run (by decide +kernel)

private def box7225_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram10_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_11_gram12_run0 : Option (Grid 12) := box7225_11_gram12_run0Rows.map Grid.ofRows
private theorem box7225_11_gram12_run0_eq : (box7225_11_gram10_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_11_gram12_run0 := by decide +kernel

private theorem box7225_11_gram12_run : box7225_11_gram10_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_11_gram12_run0 :=
  box7225_11_gram12_run0_eq

private def box7225_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram12_run0 0 0 3 10 (-46667365752894) false).map Grid.toRows)
private def box7225_11_gram12_left : Option (Grid 12) := box7225_11_gram12_leftRows.map Grid.ofRows
private theorem box7225_11_gram12_left_eq : splitChild? row7225Orientation.signs box7225_11_gram12_run0 0 0 3 10 (-46667365752894) false = box7225_11_gram12_left := by decide +kernel

private def box7225_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram12_run0 0 0 3 10 (-46667365752894) true).map Grid.toRows)
private def box7225_11_gram12_right : Option (Grid 12) := box7225_11_gram12_rightRows.map Grid.ofRows
private theorem box7225_11_gram12_right_eq : splitChild? row7225Orientation.signs box7225_11_gram12_run0 0 0 3 10 (-46667365752894) true = box7225_11_gram12_right := by decide +kernel

private def box7225_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853))).map Grid.toRows)
private def box7225_11_gram13_run0 : Option (Grid 12) := box7225_11_gram13_run0Rows.map Grid.ofRows
private theorem box7225_11_gram13_run0_eq : (box7225_11_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853)) = box7225_11_gram13_run0 := by decide +kernel

private theorem box7225_11_gram13_run : box7225_11_gram12_left.bind (run row7225Orientation.signs 5 0x8750751087a375a3a853) = box7225_11_gram13_run0 :=
  box7225_11_gram13_run0_eq

def box7225_11_gram13 : Tree 12 := .close 5 0x8750751087a375a3a853
private theorem box7225_11_gram13_checked : box7225_11_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram13_run (by decide +kernel)

private theorem box7225_11_gram14_run : box7225_11_gram12_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram12_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram12_right

private def box7225_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram12_right 0 0 0 5 (83839304701726) false).map Grid.toRows)
private def box7225_11_gram14_left : Option (Grid 12) := box7225_11_gram14_leftRows.map Grid.ofRows
private theorem box7225_11_gram14_left_eq : splitChild? row7225Orientation.signs box7225_11_gram12_right 0 0 0 5 (83839304701726) false = box7225_11_gram14_left := by decide +kernel

private def box7225_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram12_right 0 0 0 5 (83839304701726) true).map Grid.toRows)
private def box7225_11_gram14_right : Option (Grid 12) := box7225_11_gram14_rightRows.map Grid.ofRows
private theorem box7225_11_gram14_right_eq : splitChild? row7225Orientation.signs box7225_11_gram12_right 0 0 0 5 (83839304701726) true = box7225_11_gram14_right := by decide +kernel

private def box7225_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram14_left.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_11_gram15_run0 : Option (Grid 12) := box7225_11_gram15_run0Rows.map Grid.ofRows
private theorem box7225_11_gram15_run0_eq : (box7225_11_gram14_left.bind (run row7225Orientation.signs 1 0x5130)) = box7225_11_gram15_run0 := by decide +kernel

private theorem box7225_11_gram15_run : box7225_11_gram14_left.bind (run row7225Orientation.signs 1 0x5130) = box7225_11_gram15_run0 :=
  box7225_11_gram15_run0_eq

def box7225_11_gram15 : Tree 12 := .close 1 0x5130
private theorem box7225_11_gram15_checked : box7225_11_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram15_run (by decide +kernel)

private def box7225_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram14_right.bind (run row7225Orientation.signs 11 0x86506053658060858065865360515031652121505130))).map Grid.toRows)
private def box7225_11_gram16_run0 : Option (Grid 12) := box7225_11_gram16_run0Rows.map Grid.ofRows
private theorem box7225_11_gram16_run0_eq : (box7225_11_gram14_right.bind (run row7225Orientation.signs 11 0x86506053658060858065865360515031652121505130)) = box7225_11_gram16_run0 := by decide +kernel

private theorem box7225_11_gram16_run : box7225_11_gram14_right.bind (run row7225Orientation.signs 11 0x86506053658060858065865360515031652121505130) = box7225_11_gram16_run0 :=
  box7225_11_gram16_run0_eq

def box7225_11_gram16 : Tree 12 := .close 11 0x86506053658060858065865360515031652121505130
private theorem box7225_11_gram16_checked : box7225_11_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram16_run (by decide +kernel)

def box7225_11_gram14 : Tree 12 := .split 0 0x0 0 5 (83839304701726) box7225_11_gram15 box7225_11_gram16
private theorem box7225_11_gram14_checked : box7225_11_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram14_run box7225_11_gram14_left_eq box7225_11_gram14_right_eq box7225_11_gram15_checked box7225_11_gram16_checked

def box7225_11_gram12 : Tree 12 := .split 1 0x5183 3 10 (-46667365752894) box7225_11_gram13 box7225_11_gram14
private theorem box7225_11_gram12_checked : box7225_11_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram12_run box7225_11_gram12_left_eq box7225_11_gram12_right_eq box7225_11_gram13_checked box7225_11_gram14_checked

def box7225_11_gram10 : Tree 12 := .split 0 0x0 3 5 (-94017899261327) box7225_11_gram11 box7225_11_gram12
private theorem box7225_11_gram10_checked : box7225_11_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram10_run box7225_11_gram10_left_eq box7225_11_gram10_right_eq box7225_11_gram11_checked box7225_11_gram12_checked

def box7225_11_gram8 : Tree 12 := .split 0 0x0 0 5 (65827962082100) box7225_11_gram9 box7225_11_gram10
private theorem box7225_11_gram8_checked : box7225_11_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram8_run box7225_11_gram8_left_eq box7225_11_gram8_right_eq box7225_11_gram9_checked box7225_11_gram10_checked

def box7225_11_gram6 : Tree 12 := .split 5 0x50866521758351835163 3 10 (-67838761100689) box7225_11_gram7 box7225_11_gram8
private theorem box7225_11_gram6_checked : box7225_11_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram6_run box7225_11_gram6_left_eq box7225_11_gram6_right_eq box7225_11_gram7_checked box7225_11_gram8_checked

private def box7225_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram5_right.bind (run row7225Orientation.signs 1 0x5183))).map Grid.toRows)
private def box7225_11_gram17_run0 : Option (Grid 12) := box7225_11_gram17_run0Rows.map Grid.ofRows
private theorem box7225_11_gram17_run0_eq : (box7225_11_gram5_right.bind (run row7225Orientation.signs 1 0x5183)) = box7225_11_gram17_run0 := by decide +kernel

private theorem box7225_11_gram17_run : box7225_11_gram5_right.bind (run row7225Orientation.signs 1 0x5183) = box7225_11_gram17_run0 :=
  box7225_11_gram17_run0_eq

private def box7225_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram17_run0 0 0 3 10 (-67838761100689) false).map Grid.toRows)
private def box7225_11_gram17_left : Option (Grid 12) := box7225_11_gram17_leftRows.map Grid.ofRows
private theorem box7225_11_gram17_left_eq : splitChild? row7225Orientation.signs box7225_11_gram17_run0 0 0 3 10 (-67838761100689) false = box7225_11_gram17_left := by decide +kernel

private def box7225_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram17_run0 0 0 3 10 (-67838761100689) true).map Grid.toRows)
private def box7225_11_gram17_right : Option (Grid 12) := box7225_11_gram17_rightRows.map Grid.ofRows
private theorem box7225_11_gram17_right_eq : splitChild? row7225Orientation.signs box7225_11_gram17_run0 0 0 3 10 (-67838761100689) true = box7225_11_gram17_right := by decide +kernel

private def box7225_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram17_left.bind (run row7225Orientation.signs 29 0x70857583875353414321758043705170745087304210706360824031213043a582a532a554a1a261a1534251a6315170a28575a351a3a873a673))).map Grid.toRows)
private def box7225_11_gram18_run0 : Option (Grid 12) := box7225_11_gram18_run0Rows.map Grid.ofRows
private theorem box7225_11_gram18_run0_eq : (box7225_11_gram17_left.bind (run row7225Orientation.signs 29 0x70857583875353414321758043705170745087304210706360824031213043a582a532a554a1a261a1534251a6315170a28575a351a3a873a673)) = box7225_11_gram18_run0 := by decide +kernel

private theorem box7225_11_gram18_run : box7225_11_gram17_left.bind (run row7225Orientation.signs 29 0x70857583875353414321758043705170745087304210706360824031213043a582a532a554a1a261a1534251a6315170a28575a351a3a873a673) = box7225_11_gram18_run0 :=
  box7225_11_gram18_run0_eq

def box7225_11_gram18 : Tree 12 := .close 29 0x70857583875353414321758043705170745087304210706360824031213043a582a532a554a1a261a1534251a6315170a28575a351a3a873a673
private theorem box7225_11_gram18_checked : box7225_11_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram18_run (by decide +kernel)

private theorem box7225_11_gram19_run : box7225_11_gram17_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram17_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram17_right

private def box7225_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram17_right 0 0 0 5 (63673308863225) false).map Grid.toRows)
private def box7225_11_gram19_left : Option (Grid 12) := box7225_11_gram19_leftRows.map Grid.ofRows
private theorem box7225_11_gram19_left_eq : splitChild? row7225Orientation.signs box7225_11_gram17_right 0 0 0 5 (63673308863225) false = box7225_11_gram19_left := by decide +kernel

private def box7225_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram17_right 0 0 0 5 (63673308863225) true).map Grid.toRows)
private def box7225_11_gram19_right : Option (Grid 12) := box7225_11_gram19_rightRows.map Grid.ofRows
private theorem box7225_11_gram19_right_eq : splitChild? row7225Orientation.signs box7225_11_gram17_right 0 0 0 5 (63673308863225) true = box7225_11_gram19_right := by decide +kernel

private def box7225_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120))).map Grid.toRows)
private def box7225_11_gram20_run0 : Option (Grid 12) := box7225_11_gram20_run0Rows.map Grid.ofRows
private theorem box7225_11_gram20_run0_eq : (box7225_11_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120)) = box7225_11_gram20_run0 := by decide +kernel

private theorem box7225_11_gram20_run : box7225_11_gram19_left.bind (run row7225Orientation.signs 5 0x708575a1753151305120) = box7225_11_gram20_run0 :=
  box7225_11_gram20_run0_eq

def box7225_11_gram20 : Tree 12 := .close 5 0x708575a1753151305120
private theorem box7225_11_gram20_checked : box7225_11_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram20_run (by decide +kernel)

private theorem box7225_11_gram21_run : box7225_11_gram19_right.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram19_right :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram19_right

private def box7225_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram19_right 0 0 3 5 (-48336613357175) false).map Grid.toRows)
private def box7225_11_gram21_left : Option (Grid 12) := box7225_11_gram21_leftRows.map Grid.ofRows
private theorem box7225_11_gram21_left_eq : splitChild? row7225Orientation.signs box7225_11_gram19_right 0 0 3 5 (-48336613357175) false = box7225_11_gram21_left := by decide +kernel

private def box7225_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram19_right 0 0 3 5 (-48336613357175) true).map Grid.toRows)
private def box7225_11_gram21_right : Option (Grid 12) := box7225_11_gram21_rightRows.map Grid.ofRows
private theorem box7225_11_gram21_right_eq : splitChild? row7225Orientation.signs box7225_11_gram19_right 0 0 3 5 (-48336613357175) true = box7225_11_gram21_right := by decide +kernel

private def box7225_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163))).map Grid.toRows)
private def box7225_11_gram22_run0 : Option (Grid 12) := box7225_11_gram22_run0Rows.map Grid.ofRows
private theorem box7225_11_gram22_run0_eq : (box7225_11_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163)) = box7225_11_gram22_run0 := by decide +kernel

private theorem box7225_11_gram22_run : box7225_11_gram21_left.bind (run row7225Orientation.signs 4 0x3150513051835163) = box7225_11_gram22_run0 :=
  box7225_11_gram22_run0_eq

def box7225_11_gram22 : Tree 12 := .close 4 0x3150513051835163
private theorem box7225_11_gram22_checked : box7225_11_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram22_run (by decide +kernel)

private def box7225_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram21_right.bind (run row7225Orientation.signs 4 0x5341431040515130))).map Grid.toRows)
private def box7225_11_gram23_run0 : Option (Grid 12) := box7225_11_gram23_run0Rows.map Grid.ofRows
private theorem box7225_11_gram23_run0_eq : (box7225_11_gram21_right.bind (run row7225Orientation.signs 4 0x5341431040515130)) = box7225_11_gram23_run0 := by decide +kernel

private theorem box7225_11_gram23_run : box7225_11_gram21_right.bind (run row7225Orientation.signs 4 0x5341431040515130) = box7225_11_gram23_run0 :=
  box7225_11_gram23_run0_eq

def box7225_11_gram23 : Tree 12 := .close 4 0x5341431040515130
private theorem box7225_11_gram23_checked : box7225_11_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram23_run (by decide +kernel)

def box7225_11_gram21 : Tree 12 := .split 0 0x0 3 5 (-48336613357175) box7225_11_gram22 box7225_11_gram23
private theorem box7225_11_gram21_checked : box7225_11_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram21_run box7225_11_gram21_left_eq box7225_11_gram21_right_eq box7225_11_gram22_checked box7225_11_gram23_checked

def box7225_11_gram19 : Tree 12 := .split 0 0x0 0 5 (63673308863225) box7225_11_gram20 box7225_11_gram21
private theorem box7225_11_gram19_checked : box7225_11_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram19_run box7225_11_gram19_left_eq box7225_11_gram19_right_eq box7225_11_gram20_checked box7225_11_gram21_checked

def box7225_11_gram17 : Tree 12 := .split 1 0x5183 3 10 (-67838761100689) box7225_11_gram18 box7225_11_gram19
private theorem box7225_11_gram17_checked : box7225_11_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram17_run box7225_11_gram17_left_eq box7225_11_gram17_right_eq box7225_11_gram18_checked box7225_11_gram19_checked

def box7225_11_gram5 : Tree 12 := .split 0 0x0 3 5 (-71177256309251) box7225_11_gram6 box7225_11_gram17
theorem box7225_11_gram5_checked : box7225_11_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram4_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram5_run box7225_11_gram5_left_eq box7225_11_gram5_right_eq box7225_11_gram6_checked box7225_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
