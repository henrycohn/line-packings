module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram924_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_27_gram925_run0 : Option (Grid 12) := box12112_27_gram925_run0Rows.map Grid.ofRows
private theorem box12112_27_gram925_run0_eq : (box12112_27_gram924_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_27_gram925_run0 := by decide +kernel

private theorem box12112_27_gram925_run : box12112_27_gram924_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_27_gram925_run0 :=
  box12112_27_gram925_run0_eq

private def box12112_27_gram925_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram925_run0 0 0 3 6 (44084476504053) false).map Grid.toRows)
private def box12112_27_gram925_left : Option (Grid 12) := box12112_27_gram925_leftRows.map Grid.ofRows
private theorem box12112_27_gram925_left_eq : splitChild? row12112Orientation.signs box12112_27_gram925_run0 0 0 3 6 (44084476504053) false = box12112_27_gram925_left := by decide +kernel

private def box12112_27_gram925_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram925_run0 0 0 3 6 (44084476504053) true).map Grid.toRows)
private def box12112_27_gram925_right : Option (Grid 12) := box12112_27_gram925_rightRows.map Grid.ofRows
private theorem box12112_27_gram925_right_eq : splitChild? row12112Orientation.signs box12112_27_gram925_run0 0 0 3 6 (44084476504053) true = box12112_27_gram925_right := by decide +kernel

private def box12112_27_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram925_left.bind (run row12112Orientation.signs 4 0x5162865265326132))).map Grid.toRows)
private def box12112_27_gram926_run0 : Option (Grid 12) := box12112_27_gram926_run0Rows.map Grid.ofRows
private theorem box12112_27_gram926_run0_eq : (box12112_27_gram925_left.bind (run row12112Orientation.signs 4 0x5162865265326132)) = box12112_27_gram926_run0 := by decide +kernel

private theorem box12112_27_gram926_run : box12112_27_gram925_left.bind (run row12112Orientation.signs 4 0x5162865265326132) = box12112_27_gram926_run0 :=
  box12112_27_gram926_run0_eq

private def box12112_27_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram926_run0 0 0 2 8 (-96003797649718) false).map Grid.toRows)
private def box12112_27_gram926_left : Option (Grid 12) := box12112_27_gram926_leftRows.map Grid.ofRows
private theorem box12112_27_gram926_left_eq : splitChild? row12112Orientation.signs box12112_27_gram926_run0 0 0 2 8 (-96003797649718) false = box12112_27_gram926_left := by decide +kernel

private def box12112_27_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram926_run0 0 0 2 8 (-96003797649718) true).map Grid.toRows)
private def box12112_27_gram926_right : Option (Grid 12) := box12112_27_gram926_rightRows.map Grid.ofRows
private theorem box12112_27_gram926_right_eq : splitChild? row12112Orientation.signs box12112_27_gram926_run0 0 0 2 8 (-96003797649718) true = box12112_27_gram926_right := by decide +kernel

private def box12112_27_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram926_left.bind (run row12112Orientation.signs 32 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532813261322130b3873286b873b263b8328632b387b873b863b263b3727283b173b2637263538632865186b376768381638632))).map Grid.toRows)
private def box12112_27_gram927_run0 : Option (Grid 12) := box12112_27_gram927_run0Rows.map Grid.ofRows
private theorem box12112_27_gram927_run0_eq : (box12112_27_gram926_left.bind (run row12112Orientation.signs 32 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532813261322130b3873286b873b263b8328632b387b873b863b263b3727283b173b2637263538632865186b376768381638632)) = box12112_27_gram927_run0 := by decide +kernel

private def box12112_27_gram927_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram927_run0.bind (run row12112Orientation.signs 32 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563))).map Grid.toRows)
private def box12112_27_gram927_run32 : Option (Grid 12) := box12112_27_gram927_run32Rows.map Grid.ofRows
private theorem box12112_27_gram927_run32_eq : (box12112_27_gram927_run0.bind (run row12112Orientation.signs 32 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563)) = box12112_27_gram927_run32 := by decide +kernel

private def box12112_27_gram927_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram927_run32.bind (run row12112Orientation.signs 26 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8))).map Grid.toRows)
private def box12112_27_gram927_run64 : Option (Grid 12) := box12112_27_gram927_run64Rows.map Grid.ofRows
private theorem box12112_27_gram927_run64_eq : (box12112_27_gram927_run32.bind (run row12112Orientation.signs 26 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8)) = box12112_27_gram927_run64 := by decide +kernel

private theorem box12112_27_gram927_run : box12112_27_gram926_left.bind (run row12112Orientation.signs 90 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532813261322130b3873286b873b263b8328632b387b873b863b263b3727283b173b2637263538632865186b376768381638632) = box12112_27_gram927_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532813261322130b3873286b873b263b8328632b387b873b863b263b3727283b173b2637263538632865186b376768381638632 box12112_27_gram927_run0_eq (run_from_eq row12112Orientation.signs 32 26 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563 box12112_27_gram927_run32_eq (box12112_27_gram927_run64_eq))

def box12112_27_gram927 : Tree 12 := .close 90 0xb43242b143514251325154ba51bab387a186a8b542a5b1a4b873b563b263b432b1324310a6b8a2b8b387a18642a5b8734031a6b8a2b8b387a8b5b873b26343b2b8324251b38742a5b873b263b8325132a2b8b387549695865386a8b5b873b563b263b832a6326532a2b8b3875386a8b5b873b563b263b832b387b873b263b8326532813261322130b3873286b873b263b8328632b387b873b863b263b3727283b173b2637263538632865186b376768381638632
private theorem box12112_27_gram927_checked : box12112_27_gram927.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram926_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram927_run (by decide +kernel)

private def box12112_27_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram926_right.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_27_gram928_run0 : Option (Grid 12) := box12112_27_gram928_run0Rows.map Grid.ofRows
private theorem box12112_27_gram928_run0_eq : (box12112_27_gram926_right.bind (run row12112Orientation.signs 1 0x8632)) = box12112_27_gram928_run0 := by decide +kernel

private theorem box12112_27_gram928_run : box12112_27_gram926_right.bind (run row12112Orientation.signs 1 0x8632) = box12112_27_gram928_run0 :=
  box12112_27_gram928_run0_eq

def box12112_27_gram928 : Tree 12 := .close 1 0x8632
private theorem box12112_27_gram928_checked : box12112_27_gram928.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram926_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram928_run (by decide +kernel)

def box12112_27_gram926 : Tree 12 := .split 4 0x5162865265326132 2 8 (-96003797649718) box12112_27_gram927 box12112_27_gram928
private theorem box12112_27_gram926_checked : box12112_27_gram926.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram925_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram926_run box12112_27_gram926_left_eq box12112_27_gram926_right_eq box12112_27_gram927_checked box12112_27_gram928_checked

private def box12112_27_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram925_right.bind (run row12112Orientation.signs 29 0x6194918381639362863261322130649893869286328684656382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532))).map Grid.toRows)
private def box12112_27_gram929_run0 : Option (Grid 12) := box12112_27_gram929_run0Rows.map Grid.ofRows
private theorem box12112_27_gram929_run0_eq : (box12112_27_gram925_right.bind (run row12112Orientation.signs 29 0x6194918381639362863261322130649893869286328684656382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532)) = box12112_27_gram929_run0 := by decide +kernel

private theorem box12112_27_gram929_run : box12112_27_gram925_right.bind (run row12112Orientation.signs 29 0x6194918381639362863261322130649893869286328684656382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532) = box12112_27_gram929_run0 :=
  box12112_27_gram929_run0_eq

def box12112_27_gram929 : Tree 12 := .close 29 0x6194918381639362863261322130649893869286328684656382863286b382b3b863b832b263b372b263b37272837285756372637683b2636532
private theorem box12112_27_gram929_checked : box12112_27_gram929.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram925_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram929_run (by decide +kernel)

def box12112_27_gram925 : Tree 12 := .split 1 0x2130 3 6 (44084476504053) box12112_27_gram926 box12112_27_gram929
theorem box12112_27_gram925_checked : box12112_27_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram924_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram925_run box12112_27_gram925_left_eq box12112_27_gram925_right_eq box12112_27_gram926_checked box12112_27_gram929_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
