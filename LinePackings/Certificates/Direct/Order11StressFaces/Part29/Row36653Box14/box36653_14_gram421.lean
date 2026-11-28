module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box14.Bounds

/-! # Gram checks for row 36653 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_14_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram420_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_14_gram421_run0 : Option (Grid 11) := box36653_14_gram421_run0Rows.map Grid.ofRows
private theorem box36653_14_gram421_run0_eq : (box36653_14_gram420_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_14_gram421_run0 := by decide +kernel

private theorem box36653_14_gram421_run : box36653_14_gram420_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_14_gram421_run0 :=
  box36653_14_gram421_run0_eq

private def box36653_14_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram421_run0 0 0 0 8 (77382656350752) false).map Grid.toRows)
private def box36653_14_gram421_left : Option (Grid 11) := box36653_14_gram421_leftRows.map Grid.ofRows
private theorem box36653_14_gram421_left_eq : splitChild? row36653Orientation.signs box36653_14_gram421_run0 0 0 0 8 (77382656350752) false = box36653_14_gram421_left := by decide +kernel

private def box36653_14_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram421_run0 0 0 0 8 (77382656350752) true).map Grid.toRows)
private def box36653_14_gram421_right : Option (Grid 11) := box36653_14_gram421_rightRows.map Grid.ofRows
private theorem box36653_14_gram421_right_eq : splitChild? row36653Orientation.signs box36653_14_gram421_run0 0 0 0 8 (77382656350752) true = box36653_14_gram421_right := by decide +kernel

private def box36653_14_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram421_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_14_gram422_run0 : Option (Grid 11) := box36653_14_gram422_run0Rows.map Grid.ofRows
private theorem box36653_14_gram422_run0_eq : (box36653_14_gram421_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_14_gram422_run0 := by decide +kernel

private theorem box36653_14_gram422_run : box36653_14_gram421_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_14_gram422_run0 :=
  box36653_14_gram422_run0_eq

private def box36653_14_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram422_run0 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram422_left : Option (Grid 11) := box36653_14_gram422_leftRows.map Grid.ofRows
private theorem box36653_14_gram422_left_eq : splitChild? row36653Orientation.signs box36653_14_gram422_run0 0 0 5 8 (-77382656350752) false = box36653_14_gram422_left := by decide +kernel

private def box36653_14_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram422_run0 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram422_right : Option (Grid 11) := box36653_14_gram422_rightRows.map Grid.ofRows
private theorem box36653_14_gram422_right_eq : splitChild? row36653Orientation.signs box36653_14_gram422_run0 0 0 5 8 (-77382656350752) true = box36653_14_gram422_right := by decide +kernel

private def box36653_14_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram422_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_14_gram423_run0 : Option (Grid 11) := box36653_14_gram423_run0Rows.map Grid.ofRows
private theorem box36653_14_gram423_run0_eq : (box36653_14_gram422_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_14_gram423_run0 := by decide +kernel

private theorem box36653_14_gram423_run : box36653_14_gram422_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_14_gram423_run0 :=
  box36653_14_gram423_run0_eq

private def box36653_14_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram423_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram423_left : Option (Grid 11) := box36653_14_gram423_leftRows.map Grid.ofRows
private theorem box36653_14_gram423_left_eq : splitChild? row36653Orientation.signs box36653_14_gram423_run0 0 0 0 5 (163680793849423) false = box36653_14_gram423_left := by decide +kernel

private def box36653_14_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram423_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram423_right : Option (Grid 11) := box36653_14_gram423_rightRows.map Grid.ofRows
private theorem box36653_14_gram423_right_eq : splitChild? row36653Orientation.signs box36653_14_gram423_run0 0 0 0 5 (163680793849423) true = box36653_14_gram423_right := by decide +kernel

private def box36653_14_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram423_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a0834380a350a085408153808150))).map Grid.toRows)
private def box36653_14_gram424_run0 : Option (Grid 11) := box36653_14_gram424_run0Rows.map Grid.ofRows
private theorem box36653_14_gram424_run0_eq : (box36653_14_gram423_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a0834380a350a085408153808150)) = box36653_14_gram424_run0 := by decide +kernel

private def box36653_14_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram424_run0.bind (run row36653Orientation.signs 2 0x80a5a083))).map Grid.toRows)
private def box36653_14_gram424_run8 : Option (Grid 11) := box36653_14_gram424_run8Rows.map Grid.ofRows
private theorem box36653_14_gram424_run8_eq : (box36653_14_gram424_run0.bind (run row36653Orientation.signs 2 0x80a5a083)) = box36653_14_gram424_run8 := by decide +kernel

private theorem box36653_14_gram424_run : box36653_14_gram423_left.bind (run row36653Orientation.signs 10 0x80a5a083a340a0834380a350a085408153808150) = box36653_14_gram424_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x80a5a083a340a0834380a350a085408153808150 box36653_14_gram424_run0_eq (box36653_14_gram424_run8_eq)

def box36653_14_gram424 : Tree 11 := .close 10 0x80a5a083a340a0834380a350a085408153808150
private theorem box36653_14_gram424_checked : box36653_14_gram424.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram423_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram424_run (by decide +kernel)

private def box36653_14_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram423_right.bind (run row36653Orientation.signs 3 0x408181502150))).map Grid.toRows)
private def box36653_14_gram425_run0 : Option (Grid 11) := box36653_14_gram425_run0Rows.map Grid.ofRows
private theorem box36653_14_gram425_run0_eq : (box36653_14_gram423_right.bind (run row36653Orientation.signs 3 0x408181502150)) = box36653_14_gram425_run0 := by decide +kernel

private theorem box36653_14_gram425_run : box36653_14_gram423_right.bind (run row36653Orientation.signs 3 0x408181502150) = box36653_14_gram425_run0 :=
  box36653_14_gram425_run0_eq

private def box36653_14_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram425_run0 0 0 0 8 (65054350993799) false).map Grid.toRows)
private def box36653_14_gram425_left : Option (Grid 11) := box36653_14_gram425_leftRows.map Grid.ofRows
private theorem box36653_14_gram425_left_eq : splitChild? row36653Orientation.signs box36653_14_gram425_run0 0 0 0 8 (65054350993799) false = box36653_14_gram425_left := by decide +kernel

private def box36653_14_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram425_run0 0 0 0 8 (65054350993799) true).map Grid.toRows)
private def box36653_14_gram425_right : Option (Grid 11) := box36653_14_gram425_rightRows.map Grid.ofRows
private theorem box36653_14_gram425_right_eq : splitChild? row36653Orientation.signs box36653_14_gram425_run0 0 0 0 8 (65054350993799) true = box36653_14_gram425_right := by decide +kernel

private def box36653_14_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram425_left.bind (run row36653Orientation.signs 8 0x31626132326161203210608561846453658253804380318082508150))).map Grid.toRows)
private def box36653_14_gram426_run0 : Option (Grid 11) := box36653_14_gram426_run0Rows.map Grid.ofRows
private theorem box36653_14_gram426_run0_eq : (box36653_14_gram425_left.bind (run row36653Orientation.signs 8 0x31626132326161203210608561846453658253804380318082508150)) = box36653_14_gram426_run0 := by decide +kernel

private def box36653_14_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram426_run0.bind (run row36653Orientation.signs 6 0x316261323261612032106085))).map Grid.toRows)
private def box36653_14_gram426_run8 : Option (Grid 11) := box36653_14_gram426_run8Rows.map Grid.ofRows
private theorem box36653_14_gram426_run8_eq : (box36653_14_gram426_run0.bind (run row36653Orientation.signs 6 0x316261323261612032106085)) = box36653_14_gram426_run8 := by decide +kernel

private theorem box36653_14_gram426_run : box36653_14_gram425_left.bind (run row36653Orientation.signs 14 0x31626132326161203210608561846453658253804380318082508150) = box36653_14_gram426_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x31626132326161203210608561846453658253804380318082508150 box36653_14_gram426_run0_eq (box36653_14_gram426_run8_eq)

def box36653_14_gram426 : Tree 11 := .close 14 0x31626132326161203210608561846453658253804380318082508150
private theorem box36653_14_gram426_checked : box36653_14_gram426.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram425_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram426_run (by decide +kernel)

private def box36653_14_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram425_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150))).map Grid.toRows)
private def box36653_14_gram427_run0 : Option (Grid 11) := box36653_14_gram427_run0Rows.map Grid.ofRows
private theorem box36653_14_gram427_run0_eq : (box36653_14_gram425_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150)) = box36653_14_gram427_run0 := by decide +kernel

private theorem box36653_14_gram427_run : box36653_14_gram425_right.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150) = box36653_14_gram427_run0 :=
  box36653_14_gram427_run0_eq

def box36653_14_gram427 : Tree 11 := .close 7 0x80a5a083a340a085408143808150
private theorem box36653_14_gram427_checked : box36653_14_gram427.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram425_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram427_run (by decide +kernel)

def box36653_14_gram425 : Tree 11 := .split 3 0x408181502150 0 8 (65054350993799) box36653_14_gram426 box36653_14_gram427
private theorem box36653_14_gram425_checked : box36653_14_gram425.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram423_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram425_run box36653_14_gram425_left_eq box36653_14_gram425_right_eq box36653_14_gram426_checked box36653_14_gram427_checked

def box36653_14_gram423 : Tree 11 := .split 3 0xa052a2858250 0 5 (163680793849423) box36653_14_gram424 box36653_14_gram425
private theorem box36653_14_gram423_checked : box36653_14_gram423.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram422_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram423_run box36653_14_gram423_left_eq box36653_14_gram423_right_eq box36653_14_gram424_checked box36653_14_gram425_checked

private def box36653_14_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram422_right.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380a685a285658240515480538082508150))).map Grid.toRows)
private def box36653_14_gram428_run0 : Option (Grid 11) := box36653_14_gram428_run0Rows.map Grid.ofRows
private theorem box36653_14_gram428_run0_eq : (box36653_14_gram422_right.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380a685a285658240515480538082508150)) = box36653_14_gram428_run0 := by decide +kernel

private def box36653_14_gram428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram428_run0.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380))).map Grid.toRows)
private def box36653_14_gram428_run8 : Option (Grid 11) := box36653_14_gram428_run8Rows.map Grid.ofRows
private theorem box36653_14_gram428_run8_eq : (box36653_14_gram428_run0.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380)) = box36653_14_gram428_run8 := by decide +kernel

private def box36653_14_gram428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram428_run8.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a083))).map Grid.toRows)
private def box36653_14_gram428_run16 : Option (Grid 11) := box36653_14_gram428_run16Rows.map Grid.ofRows
private theorem box36653_14_gram428_run16_eq : (box36653_14_gram428_run8.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a083)) = box36653_14_gram428_run16 := by decide +kernel

private def box36653_14_gram428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram428_run16.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543))).map Grid.toRows)
private def box36653_14_gram428_run24 : Option (Grid 11) := box36653_14_gram428_run24Rows.map Grid.ofRows
private theorem box36653_14_gram428_run24_eq : (box36653_14_gram428_run16.bind (run row36653Orientation.signs 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543)) = box36653_14_gram428_run24 := by decide +kernel

private def box36653_14_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram428_run24.bind (run row36653Orientation.signs 8 0xa0646052405164a0a680651061846084))).map Grid.toRows)
private def box36653_14_gram428_run32 : Option (Grid 11) := box36653_14_gram428_run32Rows.map Grid.ofRows
private theorem box36653_14_gram428_run32_eq : (box36653_14_gram428_run24.bind (run row36653Orientation.signs 8 0xa0646052405164a0a680651061846084)) = box36653_14_gram428_run32 := by decide +kernel

private theorem box36653_14_gram428_run : box36653_14_gram422_right.bind (run row36653Orientation.signs 40 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380a685a285658240515480538082508150) = box36653_14_gram428_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380a685a285658240515480538082508150 box36653_14_gram428_run0_eq (run_from_eq row36653Orientation.signs 8 24 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380 box36653_14_gram428_run8_eq (run_from_eq row36653Orientation.signs 8 16 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a083 box36653_14_gram428_run16_eq (run_from_eq row36653Orientation.signs 8 8 0xa0646052405164a0a68065106184608454636453605265323240612042866543 box36653_14_gram428_run24_eq (box36653_14_gram428_run32_eq))))

def box36653_14_gram428 : Tree 11 := .close 40 0xa0646052405164a0a68065106184608454636453605265323240612042866543604354a164a04380a180421053a8a08340515480a340a085a052405154804380a685a285658240515480538082508150
private theorem box36653_14_gram428_checked : box36653_14_gram428.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram422_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram428_run (by decide +kernel)

def box36653_14_gram422 : Tree 11 := .split 3 0x531031808150 5 8 (-77382656350752) box36653_14_gram423 box36653_14_gram428
private theorem box36653_14_gram422_checked : box36653_14_gram422.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram421_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram422_run box36653_14_gram422_left_eq box36653_14_gram422_right_eq box36653_14_gram423_checked box36653_14_gram428_checked

private theorem box36653_14_gram429_run : box36653_14_gram421_right.bind (run row36653Orientation.signs 0 0x0) = box36653_14_gram421_right :=
  run_from_zero row36653Orientation.signs 0 box36653_14_gram421_right

private def box36653_14_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram421_right 0 0 5 8 (-77382656350752) false).map Grid.toRows)
private def box36653_14_gram429_left : Option (Grid 11) := box36653_14_gram429_leftRows.map Grid.ofRows
private theorem box36653_14_gram429_left_eq : splitChild? row36653Orientation.signs box36653_14_gram421_right 0 0 5 8 (-77382656350752) false = box36653_14_gram429_left := by decide +kernel

private def box36653_14_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram421_right 0 0 5 8 (-77382656350752) true).map Grid.toRows)
private def box36653_14_gram429_right : Option (Grid 11) := box36653_14_gram429_rightRows.map Grid.ofRows
private theorem box36653_14_gram429_right_eq : splitChild? row36653Orientation.signs box36653_14_gram421_right 0 0 5 8 (-77382656350752) true = box36653_14_gram429_right := by decide +kernel

private def box36653_14_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram429_left.bind (run row36653Orientation.signs 3 0x438031808150))).map Grid.toRows)
private def box36653_14_gram430_run0 : Option (Grid 11) := box36653_14_gram430_run0Rows.map Grid.ofRows
private theorem box36653_14_gram430_run0_eq : (box36653_14_gram429_left.bind (run row36653Orientation.signs 3 0x438031808150)) = box36653_14_gram430_run0 := by decide +kernel

private theorem box36653_14_gram430_run : box36653_14_gram429_left.bind (run row36653Orientation.signs 3 0x438031808150) = box36653_14_gram430_run0 :=
  box36653_14_gram430_run0_eq

private def box36653_14_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram430_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram430_left : Option (Grid 11) := box36653_14_gram430_leftRows.map Grid.ofRows
private theorem box36653_14_gram430_left_eq : splitChild? row36653Orientation.signs box36653_14_gram430_run0 0 0 0 5 (163680793849423) false = box36653_14_gram430_left := by decide +kernel

private def box36653_14_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram430_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram430_right : Option (Grid 11) := box36653_14_gram430_rightRows.map Grid.ofRows
private theorem box36653_14_gram430_right_eq : splitChild? row36653Orientation.signs box36653_14_gram430_run0 0 0 0 5 (163680793849423) true = box36653_14_gram430_right := by decide +kernel

private def box36653_14_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram430_left.bind (run row36653Orientation.signs 8 0x85a0a083a340a083a350a085a052a285538082505310))).map Grid.toRows)
private def box36653_14_gram431_run0 : Option (Grid 11) := box36653_14_gram431_run0Rows.map Grid.ofRows
private theorem box36653_14_gram431_run0_eq : (box36653_14_gram430_left.bind (run row36653Orientation.signs 8 0x85a0a083a340a083a350a085a052a285538082505310)) = box36653_14_gram431_run0 := by decide +kernel

private def box36653_14_gram431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram431_run0.bind (run row36653Orientation.signs 3 0x85a0a083a340))).map Grid.toRows)
private def box36653_14_gram431_run8 : Option (Grid 11) := box36653_14_gram431_run8Rows.map Grid.ofRows
private theorem box36653_14_gram431_run8_eq : (box36653_14_gram431_run0.bind (run row36653Orientation.signs 3 0x85a0a083a340)) = box36653_14_gram431_run8 := by decide +kernel

private theorem box36653_14_gram431_run : box36653_14_gram430_left.bind (run row36653Orientation.signs 11 0x85a0a083a340a083a350a085a052a285538082505310) = box36653_14_gram431_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x85a0a083a340a083a350a085a052a285538082505310 box36653_14_gram431_run0_eq (box36653_14_gram431_run8_eq)

def box36653_14_gram431 : Tree 11 := .close 11 0x85a0a083a340a083a350a085a052a285538082505310
private theorem box36653_14_gram431_checked : box36653_14_gram431.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram430_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram431_run (by decide +kernel)

private def box36653_14_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram430_right.bind (run row36653Orientation.signs 7 0x6120a052a2854251825021505310))).map Grid.toRows)
private def box36653_14_gram432_run0 : Option (Grid 11) := box36653_14_gram432_run0Rows.map Grid.ofRows
private theorem box36653_14_gram432_run0_eq : (box36653_14_gram430_right.bind (run row36653Orientation.signs 7 0x6120a052a2854251825021505310)) = box36653_14_gram432_run0 := by decide +kernel

private theorem box36653_14_gram432_run : box36653_14_gram430_right.bind (run row36653Orientation.signs 7 0x6120a052a2854251825021505310) = box36653_14_gram432_run0 :=
  box36653_14_gram432_run0_eq

private def box36653_14_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram432_run0 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram432_left : Option (Grid 11) := box36653_14_gram432_leftRows.map Grid.ofRows
private theorem box36653_14_gram432_left_eq : splitChild? row36653Orientation.signs box36653_14_gram432_run0 0 0 0 8 (89710961707705) false = box36653_14_gram432_left := by decide +kernel

private def box36653_14_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram432_run0 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram432_right : Option (Grid 11) := box36653_14_gram432_rightRows.map Grid.ofRows
private theorem box36653_14_gram432_right_eq : splitChild? row36653Orientation.signs box36653_14_gram432_run0 0 0 0 8 (89710961707705) true = box36653_14_gram432_right := by decide +kernel

private def box36653_14_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram432_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150))).map Grid.toRows)
private def box36653_14_gram433_run0 : Option (Grid 11) := box36653_14_gram433_run0Rows.map Grid.ofRows
private theorem box36653_14_gram433_run0_eq : (box36653_14_gram432_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150)) = box36653_14_gram433_run0 := by decide +kernel

private theorem box36653_14_gram433_run : box36653_14_gram432_left.bind (run row36653Orientation.signs 7 0x80a5a083a340a085408143808150) = box36653_14_gram433_run0 :=
  box36653_14_gram433_run0_eq

def box36653_14_gram433 : Tree 11 := .close 7 0x80a5a083a340a085408143808150
private theorem box36653_14_gram433_checked : box36653_14_gram433.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram432_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram433_run (by decide +kernel)

private def box36653_14_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram432_right.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a384618464536582408153804380318082508150))).map Grid.toRows)
private def box36653_14_gram434_run0 : Option (Grid 11) := box36653_14_gram434_run0Rows.map Grid.ofRows
private theorem box36653_14_gram434_run0_eq : (box36653_14_gram432_right.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a384618464536582408153804380318082508150)) = box36653_14_gram434_run0 := by decide +kernel

private def box36653_14_gram434_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram434_run0.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a3846184))).map Grid.toRows)
private def box36653_14_gram434_run8 : Option (Grid 11) := box36653_14_gram434_run8Rows.map Grid.ofRows
private theorem box36653_14_gram434_run8_eq : (box36653_14_gram434_run0.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a3846184)) = box36653_14_gram434_run8 := by decide +kernel

private def box36653_14_gram434_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram434_run8.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085))).map Grid.toRows)
private def box36653_14_gram434_run16 : Option (Grid 11) := box36653_14_gram434_run16Rows.map Grid.ofRows
private theorem box36653_14_gram434_run16_eq : (box36653_14_gram434_run8.bind (run row36653Orientation.signs 8 0x51a0a180a150815080a5a083a142a380a3404286a085)) = box36653_14_gram434_run16 := by decide +kernel

private def box36653_14_gram434_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram434_run16.bind (run row36653Orientation.signs 3 0x51a0a180a150))).map Grid.toRows)
private def box36653_14_gram434_run24 : Option (Grid 11) := box36653_14_gram434_run24Rows.map Grid.ofRows
private theorem box36653_14_gram434_run24_eq : (box36653_14_gram434_run16.bind (run row36653Orientation.signs 3 0x51a0a180a150)) = box36653_14_gram434_run24 := by decide +kernel

private theorem box36653_14_gram434_run : box36653_14_gram432_right.bind (run row36653Orientation.signs 27 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a384618464536582408153804380318082508150) = box36653_14_gram434_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a384618464536582408153804380318082508150 box36653_14_gram434_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a3846184 box36653_14_gram434_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x51a0a180a150815080a5a083a142a380a3404286a085 box36653_14_gram434_run16_eq (box36653_14_gram434_run24_eq)))

def box36653_14_gram434 : Tree 11 := .close 27 0x51a0a180a150815080a5a083a142a380a3404286a085a083a052643142314380a285a384618464536582408153804380318082508150
private theorem box36653_14_gram434_checked : box36653_14_gram434.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram432_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram434_run (by decide +kernel)

def box36653_14_gram432 : Tree 11 := .split 7 0x6120a052a2854251825021505310 0 8 (89710961707705) box36653_14_gram433 box36653_14_gram434
private theorem box36653_14_gram432_checked : box36653_14_gram432.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram430_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram432_run box36653_14_gram432_left_eq box36653_14_gram432_right_eq box36653_14_gram433_checked box36653_14_gram434_checked

def box36653_14_gram430 : Tree 11 := .split 3 0x438031808150 0 5 (163680793849423) box36653_14_gram431 box36653_14_gram432
private theorem box36653_14_gram430_checked : box36653_14_gram430.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram429_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram430_run box36653_14_gram430_left_eq box36653_14_gram430_right_eq box36653_14_gram431_checked box36653_14_gram432_checked

private def box36653_14_gram435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram429_right.bind (run row36653Orientation.signs 5 0x4380a285318082508150))).map Grid.toRows)
private def box36653_14_gram435_run0 : Option (Grid 11) := box36653_14_gram435_run0Rows.map Grid.ofRows
private theorem box36653_14_gram435_run0_eq : (box36653_14_gram429_right.bind (run row36653Orientation.signs 5 0x4380a285318082508150)) = box36653_14_gram435_run0 := by decide +kernel

private theorem box36653_14_gram435_run : box36653_14_gram429_right.bind (run row36653Orientation.signs 5 0x4380a285318082508150) = box36653_14_gram435_run0 :=
  box36653_14_gram435_run0_eq

private def box36653_14_gram435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram435_run0 0 0 0 5 (163680793849423) false).map Grid.toRows)
private def box36653_14_gram435_left : Option (Grid 11) := box36653_14_gram435_leftRows.map Grid.ofRows
private theorem box36653_14_gram435_left_eq : splitChild? row36653Orientation.signs box36653_14_gram435_run0 0 0 0 5 (163680793849423) false = box36653_14_gram435_left := by decide +kernel

private def box36653_14_gram435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram435_run0 0 0 0 5 (163680793849423) true).map Grid.toRows)
private def box36653_14_gram435_right : Option (Grid 11) := box36653_14_gram435_rightRows.map Grid.ofRows
private theorem box36653_14_gram435_right_eq : splitChild? row36653Orientation.signs box36653_14_gram435_run0 0 0 0 5 (163680793849423) true = box36653_14_gram435_right := by decide +kernel

private def box36653_14_gram436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram435_left.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a083a340a085a05240818150))).map Grid.toRows)
private def box36653_14_gram436_run0 : Option (Grid 11) := box36653_14_gram436_run0Rows.map Grid.ofRows
private theorem box36653_14_gram436_run0_eq : (box36653_14_gram435_left.bind (run row36653Orientation.signs 8 0xa085a08385a0a38080a5a083a340a085a05240818150)) = box36653_14_gram436_run0 := by decide +kernel

private def box36653_14_gram436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram436_run0.bind (run row36653Orientation.signs 3 0xa085a08385a0))).map Grid.toRows)
private def box36653_14_gram436_run8 : Option (Grid 11) := box36653_14_gram436_run8Rows.map Grid.ofRows
private theorem box36653_14_gram436_run8_eq : (box36653_14_gram436_run0.bind (run row36653Orientation.signs 3 0xa085a08385a0)) = box36653_14_gram436_run8 := by decide +kernel

private theorem box36653_14_gram436_run : box36653_14_gram435_left.bind (run row36653Orientation.signs 11 0xa085a08385a0a38080a5a083a340a085a05240818150) = box36653_14_gram436_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa085a08385a0a38080a5a083a340a085a05240818150 box36653_14_gram436_run0_eq (box36653_14_gram436_run8_eq)

def box36653_14_gram436 : Tree 11 := .close 11 0xa085a08385a0a38080a5a083a340a085a05240818150
private theorem box36653_14_gram436_checked : box36653_14_gram436.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram435_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram436_run (by decide +kernel)

private def box36653_14_gram437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram435_right.bind (run row36653Orientation.signs 8 0xa34053a8a083a340a085a05243804210a28540818250815021505310))).map Grid.toRows)
private def box36653_14_gram437_run0 : Option (Grid 11) := box36653_14_gram437_run0Rows.map Grid.ofRows
private theorem box36653_14_gram437_run0_eq : (box36653_14_gram435_right.bind (run row36653Orientation.signs 8 0xa34053a8a083a340a085a05243804210a28540818250815021505310)) = box36653_14_gram437_run0 := by decide +kernel

private def box36653_14_gram437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram437_run0.bind (run row36653Orientation.signs 6 0xa34053a8a083a340a085a052))).map Grid.toRows)
private def box36653_14_gram437_run8 : Option (Grid 11) := box36653_14_gram437_run8Rows.map Grid.ofRows
private theorem box36653_14_gram437_run8_eq : (box36653_14_gram437_run0.bind (run row36653Orientation.signs 6 0xa34053a8a083a340a085a052)) = box36653_14_gram437_run8 := by decide +kernel

private theorem box36653_14_gram437_run : box36653_14_gram435_right.bind (run row36653Orientation.signs 14 0xa34053a8a083a340a085a05243804210a28540818250815021505310) = box36653_14_gram437_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0xa34053a8a083a340a085a05243804210a28540818250815021505310 box36653_14_gram437_run0_eq (box36653_14_gram437_run8_eq)

private def box36653_14_gram437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram437_run8 0 0 0 8 (89710961707705) false).map Grid.toRows)
private def box36653_14_gram437_left : Option (Grid 11) := box36653_14_gram437_leftRows.map Grid.ofRows
private theorem box36653_14_gram437_left_eq : splitChild? row36653Orientation.signs box36653_14_gram437_run8 0 0 0 8 (89710961707705) false = box36653_14_gram437_left := by decide +kernel

private def box36653_14_gram437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_14_gram437_run8 0 0 0 8 (89710961707705) true).map Grid.toRows)
private def box36653_14_gram437_right : Option (Grid 11) := box36653_14_gram437_rightRows.map Grid.ofRows
private theorem box36653_14_gram437_right_eq : splitChild? row36653Orientation.signs box36653_14_gram437_run8 0 0 0 8 (89710961707705) true = box36653_14_gram437_right := by decide +kernel

private def box36653_14_gram438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram437_left.bind (run row36653Orientation.signs 8 0x326132414321438061203210428661846453658240815380318082508150))).map Grid.toRows)
private def box36653_14_gram438_run0 : Option (Grid 11) := box36653_14_gram438_run0Rows.map Grid.ofRows
private theorem box36653_14_gram438_run0_eq : (box36653_14_gram437_left.bind (run row36653Orientation.signs 8 0x326132414321438061203210428661846453658240815380318082508150)) = box36653_14_gram438_run0 := by decide +kernel

private def box36653_14_gram438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram438_run0.bind (run row36653Orientation.signs 7 0x3261324143214380612032104286))).map Grid.toRows)
private def box36653_14_gram438_run8 : Option (Grid 11) := box36653_14_gram438_run8Rows.map Grid.ofRows
private theorem box36653_14_gram438_run8_eq : (box36653_14_gram438_run0.bind (run row36653Orientation.signs 7 0x3261324143214380612032104286)) = box36653_14_gram438_run8 := by decide +kernel

private theorem box36653_14_gram438_run : box36653_14_gram437_left.bind (run row36653Orientation.signs 15 0x326132414321438061203210428661846453658240815380318082508150) = box36653_14_gram438_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x326132414321438061203210428661846453658240815380318082508150 box36653_14_gram438_run0_eq (box36653_14_gram438_run8_eq)

def box36653_14_gram438 : Tree 11 := .close 15 0x326132414321438061203210428661846453658240815380318082508150
private theorem box36653_14_gram438_checked : box36653_14_gram438.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram437_left = true :=
  Tree.checkToFrom_close_eq box36653_14_gram438_run (by decide +kernel)

private def box36653_14_gram439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_14_gram437_right.bind (run row36653Orientation.signs 3 0x80a5a083a380))).map Grid.toRows)
private def box36653_14_gram439_run0 : Option (Grid 11) := box36653_14_gram439_run0Rows.map Grid.ofRows
private theorem box36653_14_gram439_run0_eq : (box36653_14_gram437_right.bind (run row36653Orientation.signs 3 0x80a5a083a380)) = box36653_14_gram439_run0 := by decide +kernel

private theorem box36653_14_gram439_run : box36653_14_gram437_right.bind (run row36653Orientation.signs 3 0x80a5a083a380) = box36653_14_gram439_run0 :=
  box36653_14_gram439_run0_eq

def box36653_14_gram439 : Tree 11 := .close 3 0x80a5a083a380
private theorem box36653_14_gram439_checked : box36653_14_gram439.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram437_right = true :=
  Tree.checkToFrom_close_eq box36653_14_gram439_run (by decide +kernel)

def box36653_14_gram437 : Tree 11 := .split 14 0xa34053a8a083a340a085a05243804210a28540818250815021505310 0 8 (89710961707705) box36653_14_gram438 box36653_14_gram439
private theorem box36653_14_gram437_checked : box36653_14_gram437.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram435_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram437_run box36653_14_gram437_left_eq box36653_14_gram437_right_eq box36653_14_gram438_checked box36653_14_gram439_checked

def box36653_14_gram435 : Tree 11 := .split 5 0x4380a285318082508150 0 5 (163680793849423) box36653_14_gram436 box36653_14_gram437
private theorem box36653_14_gram435_checked : box36653_14_gram435.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram429_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram435_run box36653_14_gram435_left_eq box36653_14_gram435_right_eq box36653_14_gram436_checked box36653_14_gram437_checked

def box36653_14_gram429 : Tree 11 := .split 0 0x0 5 8 (-77382656350752) box36653_14_gram430 box36653_14_gram435
private theorem box36653_14_gram429_checked : box36653_14_gram429.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram421_right = true :=
  Tree.checkToFrom_split_eq box36653_14_gram429_run box36653_14_gram429_left_eq box36653_14_gram429_right_eq box36653_14_gram430_checked box36653_14_gram435_checked

def box36653_14_gram421 : Tree 11 := .split 1 0x2150 0 8 (77382656350752) box36653_14_gram422 box36653_14_gram429
theorem box36653_14_gram421_checked : box36653_14_gram421.checkToFrom row36653Orientation.signs (fun _ => false) box36653_14_gram420_left = true :=
  Tree.checkToFrom_split_eq box36653_14_gram421_run box36653_14_gram421_left_eq box36653_14_gram421_right_eq box36653_14_gram422_checked box36653_14_gram429_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
