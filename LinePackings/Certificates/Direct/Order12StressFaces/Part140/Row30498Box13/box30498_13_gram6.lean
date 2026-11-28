module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30498Box13.Bounds

/-! # Gram checks for row 30498 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30498_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072))).map Grid.toRows)
private def box30498_13_gram6_run0 : Option (Grid 12) := box30498_13_gram6_run0Rows.map Grid.ofRows
private theorem box30498_13_gram6_run0_eq : (box30498_13_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072)) = box30498_13_gram6_run0 := by decide +kernel

private theorem box30498_13_gram6_run : box30498_13_gram5_left.bind (run row30498Orientation.signs 5 0x65a076a250a2a082a072) = box30498_13_gram6_run0 :=
  box30498_13_gram6_run0_eq

private def box30498_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram6_run0 0 0 5 10 (45020725261169) false).map Grid.toRows)
private def box30498_13_gram6_left : Option (Grid 12) := box30498_13_gram6_leftRows.map Grid.ofRows
private theorem box30498_13_gram6_left_eq : splitChild? row30498Orientation.signs box30498_13_gram6_run0 0 0 5 10 (45020725261169) false = box30498_13_gram6_left := by decide +kernel

private def box30498_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram6_run0 0 0 5 10 (45020725261169) true).map Grid.toRows)
private def box30498_13_gram6_right : Option (Grid 12) := box30498_13_gram6_rightRows.map Grid.ofRows
private theorem box30498_13_gram6_right_eq : splitChild? row30498Orientation.signs box30498_13_gram6_run0 0 0 5 10 (45020725261169) true = box30498_13_gram6_right := by decide +kernel

private def box30498_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram6_left.bind (run row30498Orientation.signs 25 0x957474a5547174a5547132a774a5a382547132a074a5a382547132a0712070a2a382b76275626152215050a8b7a5b2a565a2))).map Grid.toRows)
private def box30498_13_gram7_run0 : Option (Grid 12) := box30498_13_gram7_run0Rows.map Grid.ofRows
private theorem box30498_13_gram7_run0_eq : (box30498_13_gram6_left.bind (run row30498Orientation.signs 25 0x957474a5547174a5547132a774a5a382547132a074a5a382547132a0712070a2a382b76275626152215050a8b7a5b2a565a2)) = box30498_13_gram7_run0 := by decide +kernel

private theorem box30498_13_gram7_run : box30498_13_gram6_left.bind (run row30498Orientation.signs 25 0x957474a5547174a5547132a774a5a382547132a074a5a382547132a0712070a2a382b76275626152215050a8b7a5b2a565a2) = box30498_13_gram7_run0 :=
  box30498_13_gram7_run0_eq

private def box30498_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram7_run0 0 0 2 10 (-104269197212973) false).map Grid.toRows)
private def box30498_13_gram7_left : Option (Grid 12) := box30498_13_gram7_leftRows.map Grid.ofRows
private theorem box30498_13_gram7_left_eq : splitChild? row30498Orientation.signs box30498_13_gram7_run0 0 0 2 10 (-104269197212973) false = box30498_13_gram7_left := by decide +kernel

private def box30498_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram7_run0 0 0 2 10 (-104269197212973) true).map Grid.toRows)
private def box30498_13_gram7_right : Option (Grid 12) := box30498_13_gram7_rightRows.map Grid.ofRows
private theorem box30498_13_gram7_right_eq : splitChild? row30498Orientation.signs box30498_13_gram7_run0 0 0 2 10 (-104269197212973) true = box30498_13_gram7_right := by decide +kernel

private def box30498_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram7_left.bind (run row30498Orientation.signs 12 0xa78587a3a382756232a0a32032a776a265a2a382a07232a0))).map Grid.toRows)
private def box30498_13_gram8_run0 : Option (Grid 12) := box30498_13_gram8_run0Rows.map Grid.ofRows
private theorem box30498_13_gram8_run0_eq : (box30498_13_gram7_left.bind (run row30498Orientation.signs 12 0xa78587a3a382756232a0a32032a776a265a2a382a07232a0)) = box30498_13_gram8_run0 := by decide +kernel

private theorem box30498_13_gram8_run : box30498_13_gram7_left.bind (run row30498Orientation.signs 12 0xa78587a3a382756232a0a32032a776a265a2a382a07232a0) = box30498_13_gram8_run0 :=
  box30498_13_gram8_run0_eq

def box30498_13_gram8 : Tree 12 := .close 12 0xa78587a3a382756232a0a32032a776a265a2a382a07232a0
private theorem box30498_13_gram8_checked : box30498_13_gram8.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram8_run (by decide +kernel)

private def box30498_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram7_right.bind (run row30498Orientation.signs 32 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a031609630712095b763a774a5b475b1759075b76570a2a3826382a08260826072756261525471b76182a032a02150a320712050a895b7b175b76576a265a280a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram9_run0 : Option (Grid 12) := box30498_13_gram9_run0Rows.map Grid.ofRows
private theorem box30498_13_gram9_run0_eq : (box30498_13_gram7_right.bind (run row30498Orientation.signs 32 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a031609630712095b763a774a5b475b1759075b76570a2a3826382a08260826072756261525471b76182a032a02150a320712050a895b7b175b76576a265a280a270a250a2a072)) = box30498_13_gram9_run0 := by decide +kernel

private def box30498_13_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram9_run0.bind (run row30498Orientation.signs 28 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a0316096307120))).map Grid.toRows)
private def box30498_13_gram9_run32 : Option (Grid 12) := box30498_13_gram9_run32Rows.map Grid.ofRows
private theorem box30498_13_gram9_run32_eq : (box30498_13_gram9_run0.bind (run row30498Orientation.signs 28 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a0316096307120)) = box30498_13_gram9_run32 := by decide +kernel

private theorem box30498_13_gram9_run : box30498_13_gram7_right.bind (run row30498Orientation.signs 60 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a031609630712095b763a774a5b475b1759075b76570a2a3826382a08260826072756261525471b76182a032a02150a320712050a895b7b175b76576a265a280a270a250a2a072) = box30498_13_gram9_run32 :=
  run_from_eq row30498Orientation.signs 32 28 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a031609630712095b763a774a5b475b1759075b76570a2a3826382a08260826072756261525471b76182a032a02150a320712050a895b7b175b76576a265a280a270a250a2a072 box30498_13_gram9_run0_eq (box30498_13_gram9_run32_eq)

def box30498_13_gram9 : Tree 12 := .close 60 0xb7547562b791547165b971b995b754b791b7b49797b596b574a571a5a185b175b79495749174816363825471b76186a032a031609630712095b763a774a5b475b1759075b76570a2a3826382a08260826072756261525471b76182a032a02150a320712050a895b7b175b76576a265a280a270a250a2a072
private theorem box30498_13_gram9_checked : box30498_13_gram9.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram9_run (by decide +kernel)

def box30498_13_gram7 : Tree 12 := .split 25 0x957474a5547174a5547132a774a5a382547132a074a5a382547132a0712070a2a382b76275626152215050a8b7a5b2a565a2 2 10 (-104269197212973) box30498_13_gram8 box30498_13_gram9
private theorem box30498_13_gram7_checked : box30498_13_gram7.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram7_run box30498_13_gram7_left_eq box30498_13_gram7_right_eq box30498_13_gram8_checked box30498_13_gram9_checked

private def box30498_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram6_right.bind (run row30498Orientation.signs 12 0xa382a082547182a0712070a29574b052215050a8b7a5b2a5))).map Grid.toRows)
private def box30498_13_gram10_run0 : Option (Grid 12) := box30498_13_gram10_run0Rows.map Grid.ofRows
private theorem box30498_13_gram10_run0_eq : (box30498_13_gram6_right.bind (run row30498Orientation.signs 12 0xa382a082547182a0712070a29574b052215050a8b7a5b2a5)) = box30498_13_gram10_run0 := by decide +kernel

private theorem box30498_13_gram10_run : box30498_13_gram6_right.bind (run row30498Orientation.signs 12 0xa382a082547182a0712070a29574b052215050a8b7a5b2a5) = box30498_13_gram10_run0 :=
  box30498_13_gram10_run0_eq

private def box30498_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram10_run0 0 0 2 10 (-104269197212973) false).map Grid.toRows)
private def box30498_13_gram10_left : Option (Grid 12) := box30498_13_gram10_leftRows.map Grid.ofRows
private theorem box30498_13_gram10_left_eq : splitChild? row30498Orientation.signs box30498_13_gram10_run0 0 0 2 10 (-104269197212973) false = box30498_13_gram10_left := by decide +kernel

private def box30498_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30498Orientation.signs box30498_13_gram10_run0 0 0 2 10 (-104269197212973) true).map Grid.toRows)
private def box30498_13_gram10_right : Option (Grid 12) := box30498_13_gram10_rightRows.map Grid.ofRows
private theorem box30498_13_gram10_right_eq : splitChild? row30498Orientation.signs box30498_13_gram10_run0 0 0 2 10 (-104269197212973) true = box30498_13_gram10_right := by decide +kernel

private def box30498_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram10_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0))).map Grid.toRows)
private def box30498_13_gram11_run0 : Option (Grid 12) := box30498_13_gram11_run0Rows.map Grid.ofRows
private theorem box30498_13_gram11_run0_eq : (box30498_13_gram10_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0)) = box30498_13_gram11_run0 := by decide +kernel

private theorem box30498_13_gram11_run : box30498_13_gram10_left.bind (run row30498Orientation.signs 9 0x732032a7a382703232a032a7a382a07232a0) = box30498_13_gram11_run0 :=
  box30498_13_gram11_run0_eq

def box30498_13_gram11 : Tree 12 := .close 9 0x732032a7a382703232a032a7a382a07232a0
private theorem box30498_13_gram11_checked : box30498_13_gram11.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box30498_13_gram11_run (by decide +kernel)

private def box30498_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram10_right.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a19460825471549774a5a975b47591755471712095b774a5b765b06570a2a0826072ba62b76275626152547182a02150712050a874a576a275a265a270a250a2a072))).map Grid.toRows)
private def box30498_13_gram12_run0 : Option (Grid 12) := box30498_13_gram12_run0Rows.map Grid.ofRows
private theorem box30498_13_gram12_run0_eq : (box30498_13_gram10_right.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a19460825471549774a5a975b47591755471712095b774a5b765b06570a2a0826072ba62b76275626152547182a02150712050a874a576a275a265a270a250a2a072)) = box30498_13_gram12_run0 := by decide +kernel

private def box30498_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram12_run0.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a194))).map Grid.toRows)
private def box30498_13_gram12_run32 : Option (Grid 12) := box30498_13_gram12_run32Rows.map Grid.ofRows
private theorem box30498_13_gram12_run32_eq : (box30498_13_gram12_run0.bind (run row30498Orientation.signs 32 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a194)) = box30498_13_gram12_run32 := by decide +kernel

private def box30498_13_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30498_13_gram12_run32.bind (run row30498Orientation.signs 24 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a9))).map Grid.toRows)
private def box30498_13_gram12_run64 : Option (Grid 12) := box30498_13_gram12_run64Rows.map Grid.ofRows
private theorem box30498_13_gram12_run64_eq : (box30498_13_gram12_run32.bind (run row30498Orientation.signs 24 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a9)) = box30498_13_gram12_run64 := by decide +kernel

private theorem box30498_13_gram12_run : box30498_13_gram10_right.bind (run row30498Orientation.signs 88 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a19460825471549774a5a975b47591755471712095b774a5b765b06570a2a0826072ba62b76275626152547182a02150712050a874a576a275a265a270a250a2a072) = box30498_13_gram12_run64 :=
  run_from_eq row30498Orientation.signs 32 56 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a19460825471549774a5a975b47591755471712095b774a5b765b06570a2a0826072ba62b76275626152547182a02150712050a874a576a275a265a270a250a2a072 box30498_13_gram12_run0_eq (run_from_eq row30498Orientation.signs 32 24 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a194 box30498_13_gram12_run32_eq (box30498_13_gram12_run64_eq))

def box30498_13_gram12 : Tree 12 := .close 88 0xb2a6b27676b5b795ba75b7949574b762547195b7b7a6b2a697a574a5b2a5ba75b47571b4b794a954b7625471ba60b0a995b754b7b497b2a674a5b2a5ba75a975b47571b4b794a9545471ba6095b7b497549774a5b475b175b7945471b061712095b7549774a521a5b4759075b794a19460825471549774a5a975b47591755471712095b774a5b765b06570a2a0826072ba62b76275626152547182a02150712050a874a576a275a265a270a250a2a072
private theorem box30498_13_gram12_checked : box30498_13_gram12.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box30498_13_gram12_run (by decide +kernel)

def box30498_13_gram10 : Tree 12 := .split 12 0xa382a082547182a0712070a29574b052215050a8b7a5b2a5 2 10 (-104269197212973) box30498_13_gram11 box30498_13_gram12
private theorem box30498_13_gram10_checked : box30498_13_gram10.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30498_13_gram10_run box30498_13_gram10_left_eq box30498_13_gram10_right_eq box30498_13_gram11_checked box30498_13_gram12_checked

def box30498_13_gram6 : Tree 12 := .split 5 0x65a076a250a2a082a072 5 10 (45020725261169) box30498_13_gram7 box30498_13_gram10
theorem box30498_13_gram6_checked : box30498_13_gram6.checkToFrom row30498Orientation.signs (fun _ => false) box30498_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box30498_13_gram6_run box30498_13_gram6_left_eq box30498_13_gram6_right_eq box30498_13_gram7_checked box30498_13_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
