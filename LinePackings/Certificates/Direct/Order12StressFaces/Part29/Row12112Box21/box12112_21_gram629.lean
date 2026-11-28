module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box21.Bounds

/-! # Gram checks for row 12112 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_21_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram628_left.bind (run row12112Orientation.signs 4 0x5063516261326032))).map Grid.toRows)
private def box12112_21_gram629_run0 : Option (Grid 12) := box12112_21_gram629_run0Rows.map Grid.ofRows
private theorem box12112_21_gram629_run0_eq : (box12112_21_gram628_left.bind (run row12112Orientation.signs 4 0x5063516261326032)) = box12112_21_gram629_run0 := by decide +kernel

private theorem box12112_21_gram629_run : box12112_21_gram628_left.bind (run row12112Orientation.signs 4 0x5063516261326032) = box12112_21_gram629_run0 :=
  box12112_21_gram629_run0_eq

private def box12112_21_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram629_run0 0 0 2 8 (-139263774643869) false).map Grid.toRows)
private def box12112_21_gram629_left : Option (Grid 12) := box12112_21_gram629_leftRows.map Grid.ofRows
private theorem box12112_21_gram629_left_eq : splitChild? row12112Orientation.signs box12112_21_gram629_run0 0 0 2 8 (-139263774643869) false = box12112_21_gram629_left := by decide +kernel

private def box12112_21_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram629_run0 0 0 2 8 (-139263774643869) true).map Grid.toRows)
private def box12112_21_gram629_right : Option (Grid 12) := box12112_21_gram629_rightRows.map Grid.ofRows
private theorem box12112_21_gram629_right_eq : splitChild? row12112Orientation.signs box12112_21_gram629_run0 0 0 2 8 (-139263774643869) true = box12112_21_gram629_right := by decide +kernel

private def box12112_21_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram629_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_21_gram630_run0 : Option (Grid 12) := box12112_21_gram630_run0Rows.map Grid.ofRows
private theorem box12112_21_gram630_run0_eq : (box12112_21_gram629_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_21_gram630_run0 := by decide +kernel

private theorem box12112_21_gram630_run : box12112_21_gram629_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_21_gram630_run0 :=
  box12112_21_gram630_run0_eq

private def box12112_21_gram630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram630_run0 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram630_left : Option (Grid 12) := box12112_21_gram630_leftRows.map Grid.ofRows
private theorem box12112_21_gram630_left_eq : splitChild? row12112Orientation.signs box12112_21_gram630_run0 0 0 2 3 (64579533259247) false = box12112_21_gram630_left := by decide +kernel

private def box12112_21_gram630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram630_run0 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram630_right : Option (Grid 12) := box12112_21_gram630_rightRows.map Grid.ofRows
private theorem box12112_21_gram630_right_eq : splitChild? row12112Orientation.signs box12112_21_gram630_run0 0 0 2 3 (64579533259247) true = box12112_21_gram630_right := by decide +kernel

private def box12112_21_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram630_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b372703292717285752172858673a2517521a194728391837183b2639362b16290628152805281325132503292712130))).map Grid.toRows)
private def box12112_21_gram631_run0 : Option (Grid 12) := box12112_21_gram631_run0Rows.map Grid.ofRows
private theorem box12112_21_gram631_run0_eq : (box12112_21_gram630_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b372703292717285752172858673a2517521a194728391837183b2639362b16290628152805281325132503292712130)) = box12112_21_gram631_run0 := by decide +kernel

private def box12112_21_gram631_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram631_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_21_gram631_run32 : Option (Grid 12) := box12112_21_gram631_run32Rows.map Grid.ofRows
private theorem box12112_21_gram631_run32_eq : (box12112_21_gram631_run0.bind (run row12112Orientation.signs 8 0xb263b372b263b372b263b372b263b372)) = box12112_21_gram631_run32 := by decide +kernel

private theorem box12112_21_gram631_run : box12112_21_gram630_left.bind (run row12112Orientation.signs 40 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b372703292717285752172858673a2517521a194728391837183b2639362b16290628152805281325132503292712130) = box12112_21_gram631_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b372703292717285752172858673a2517521a194728391837183b2639362b16290628152805281325132503292712130 box12112_21_gram631_run0_eq (box12112_21_gram631_run32_eq)

private def box12112_21_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram631_run32 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram631_left : Option (Grid 12) := box12112_21_gram631_leftRows.map Grid.ofRows
private theorem box12112_21_gram631_left_eq : splitChild? row12112Orientation.signs box12112_21_gram631_run32 0 0 3 6 (29869923550216) false = box12112_21_gram631_left := by decide +kernel

private def box12112_21_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram631_run32 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram631_right : Option (Grid 12) := box12112_21_gram631_rightRows.map Grid.ofRows
private theorem box12112_21_gram631_right_eq : splitChild? row12112Orientation.signs box12112_21_gram631_run32 0 0 3 6 (29869923550216) true = box12112_21_gram631_right := by decide +kernel

private def box12112_21_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram631_left.bind (run row12112Orientation.signs 32 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321a321b1a59183b563b263b3729362a152a2b1a341a3b79286b1a5b563b263b372b1324391b3218690b1a59183b563b263b3729362906286326532b13261326032))).map Grid.toRows)
private def box12112_21_gram632_run0 : Option (Grid 12) := box12112_21_gram632_run0Rows.map Grid.ofRows
private theorem box12112_21_gram632_run0_eq : (box12112_21_gram631_left.bind (run row12112Orientation.signs 32 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321a321b1a59183b563b263b3729362a152a2b1a341a3b79286b1a5b563b263b372b1324391b3218690b1a59183b563b263b3729362906286326532b13261326032)) = box12112_21_gram632_run0 := by decide +kernel

private def box12112_21_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram632_run0.bind (run row12112Orientation.signs 13 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321))).map Grid.toRows)
private def box12112_21_gram632_run32 : Option (Grid 12) := box12112_21_gram632_run32Rows.map Grid.ofRows
private theorem box12112_21_gram632_run32_eq : (box12112_21_gram632_run0.bind (run row12112Orientation.signs 13 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321)) = box12112_21_gram632_run32 := by decide +kernel

private theorem box12112_21_gram632_run : box12112_21_gram631_left.bind (run row12112Orientation.signs 45 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321a321b1a59183b563b263b3729362a152a2b1a341a3b79286b1a5b563b263b372b1324391b3218690b1a59183b563b263b3729362906286326532b13261326032) = box12112_21_gram632_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321a321b1a59183b563b263b3729362a152a2b1a341a3b79286b1a5b563b263b372b1324391b3218690b1a59183b563b263b3729362906286326532b13261326032 box12112_21_gram632_run0_eq (box12112_21_gram632_run32_eq)

def box12112_21_gram632 : Tree 12 := .close 45 0x51baa1b6a194a6b3b563a653b372a152a632b132a2b1a941b321a321b1a59183b563b263b3729362a152a2b1a341a3b79286b1a5b563b263b372b1324391b3218690b1a59183b563b263b3729362906286326532b13261326032
private theorem box12112_21_gram632_checked : box12112_21_gram632.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram631_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram632_run (by decide +kernel)

private def box12112_21_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram631_right.bind (run row12112Orientation.signs 18 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152a2b1b1a5b563b2636532b132))).map Grid.toRows)
private def box12112_21_gram633_run0 : Option (Grid 12) := box12112_21_gram633_run0Rows.map Grid.ofRows
private theorem box12112_21_gram633_run0_eq : (box12112_21_gram631_right.bind (run row12112Orientation.signs 18 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152a2b1b1a5b563b2636532b132)) = box12112_21_gram633_run0 := by decide +kernel

private theorem box12112_21_gram633_run : box12112_21_gram631_right.bind (run row12112Orientation.signs 18 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152a2b1b1a5b563b2636532b132) = box12112_21_gram633_run0 :=
  box12112_21_gram633_run0_eq

def box12112_21_gram633 : Tree 12 := .close 18 0xa1b2b1a2a152b132a2b1a25151bab1a5b563b263b372a152a2b1b1a5b563b2636532b132
private theorem box12112_21_gram633_checked : box12112_21_gram633.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram631_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram633_run (by decide +kernel)

def box12112_21_gram631 : Tree 12 := .split 40 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729071b263b372703292717285752172858673a2517521a194728391837183b2639362b16290628152805281325132503292712130 3 6 (29869923550216) box12112_21_gram632 box12112_21_gram633
private theorem box12112_21_gram631_checked : box12112_21_gram631.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram630_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram631_run box12112_21_gram631_left_eq box12112_21_gram631_right_eq box12112_21_gram632_checked box12112_21_gram633_checked

private def box12112_21_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram630_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_21_gram634_run0 : Option (Grid 12) := box12112_21_gram634_run0Rows.map Grid.ofRows
private theorem box12112_21_gram634_run0_eq : (box12112_21_gram630_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_21_gram634_run0 := by decide +kernel

private theorem box12112_21_gram634_run : box12112_21_gram630_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_21_gram634_run0 :=
  box12112_21_gram634_run0_eq

def box12112_21_gram634 : Tree 12 := .close 1 0x8032
private theorem box12112_21_gram634_checked : box12112_21_gram634.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram630_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram634_run (by decide +kernel)

def box12112_21_gram630 : Tree 12 := .split 1 0x7283 2 3 (64579533259247) box12112_21_gram631 box12112_21_gram634
private theorem box12112_21_gram630_checked : box12112_21_gram630.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram629_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram630_run box12112_21_gram630_left_eq box12112_21_gram630_right_eq box12112_21_gram631_checked box12112_21_gram634_checked

private theorem box12112_21_gram635_run : box12112_21_gram629_right.bind (run row12112Orientation.signs 0 0x0) = box12112_21_gram629_right :=
  run_from_zero row12112Orientation.signs 0 box12112_21_gram629_right

private def box12112_21_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram629_right 0 0 2 3 (64579533259247) false).map Grid.toRows)
private def box12112_21_gram635_left : Option (Grid 12) := box12112_21_gram635_leftRows.map Grid.ofRows
private theorem box12112_21_gram635_left_eq : splitChild? row12112Orientation.signs box12112_21_gram629_right 0 0 2 3 (64579533259247) false = box12112_21_gram635_left := by decide +kernel

private def box12112_21_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram629_right 0 0 2 3 (64579533259247) true).map Grid.toRows)
private def box12112_21_gram635_right : Option (Grid 12) := box12112_21_gram635_rightRows.map Grid.ofRows
private theorem box12112_21_gram635_right_eq : splitChild? row12112Orientation.signs box12112_21_gram629_right 0 0 2 3 (64579533259247) true = box12112_21_gram635_right := by decide +kernel

private def box12112_21_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram635_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130))).map Grid.toRows)
private def box12112_21_gram636_run0 : Option (Grid 12) := box12112_21_gram636_run0Rows.map Grid.ofRows
private theorem box12112_21_gram636_run0_eq : (box12112_21_gram635_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130)) = box12112_21_gram636_run0 := by decide +kernel

private theorem box12112_21_gram636_run : box12112_21_gram635_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130) = box12112_21_gram636_run0 :=
  box12112_21_gram636_run0_eq

private def box12112_21_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram636_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram636_left : Option (Grid 12) := box12112_21_gram636_leftRows.map Grid.ofRows
private theorem box12112_21_gram636_left_eq : splitChild? row12112Orientation.signs box12112_21_gram636_run0 0 0 3 6 (29869923550216) false = box12112_21_gram636_left := by decide +kernel

private def box12112_21_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram636_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram636_right : Option (Grid 12) := box12112_21_gram636_rightRows.map Grid.ofRows
private theorem box12112_21_gram636_right_eq : splitChild? row12112Orientation.signs box12112_21_gram636_run0 0 0 3 6 (29869923550216) true = box12112_21_gram636_right := by decide +kernel

private def box12112_21_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram636_left.bind (run row12112Orientation.signs 2 0xb2636532))).map Grid.toRows)
private def box12112_21_gram637_run0 : Option (Grid 12) := box12112_21_gram637_run0Rows.map Grid.ofRows
private theorem box12112_21_gram637_run0_eq : (box12112_21_gram636_left.bind (run row12112Orientation.signs 2 0xb2636532)) = box12112_21_gram637_run0 := by decide +kernel

private theorem box12112_21_gram637_run : box12112_21_gram636_left.bind (run row12112Orientation.signs 2 0xb2636532) = box12112_21_gram637_run0 :=
  box12112_21_gram637_run0_eq

private def box12112_21_gram637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram637_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram637_left : Option (Grid 12) := box12112_21_gram637_leftRows.map Grid.ofRows
private theorem box12112_21_gram637_left_eq : splitChild? row12112Orientation.signs box12112_21_gram637_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram637_left := by decide +kernel

private def box12112_21_gram637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram637_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram637_right : Option (Grid 12) := box12112_21_gram637_rightRows.map Grid.ofRows
private theorem box12112_21_gram637_right_eq : splitChild? row12112Orientation.signs box12112_21_gram637_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram637_right := by decide +kernel

private def box12112_21_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram637_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b13292717521b321b1a5a1949183b563b263b372b17293627132927172859183b263b37275217285b263b3729362713292717521b263b372728575217283718381528132))).map Grid.toRows)
private def box12112_21_gram638_run0 : Option (Grid 12) := box12112_21_gram638_run0Rows.map Grid.ofRows
private theorem box12112_21_gram638_run0_eq : (box12112_21_gram637_left.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b13292717521b321b1a5a1949183b563b263b372b17293627132927172859183b263b37275217285b263b3729362713292717521b263b372728575217283718381528132)) = box12112_21_gram638_run0 := by decide +kernel

private def box12112_21_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram638_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b1329271))).map Grid.toRows)
private def box12112_21_gram638_run32 : Option (Grid 12) := box12112_21_gram638_run32Rows.map Grid.ofRows
private theorem box12112_21_gram638_run32_eq : (box12112_21_gram638_run0.bind (run row12112Orientation.signs 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b1329271)) = box12112_21_gram638_run32 := by decide +kernel

private theorem box12112_21_gram638_run : box12112_21_gram637_left.bind (run row12112Orientation.signs 64 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b13292717521b321b1a5a1949183b563b263b372b17293627132927172859183b263b37275217285b263b3729362713292717521b263b372728575217283718381528132) = box12112_21_gram638_run32 :=
  run_from_eq row12112Orientation.signs 32 32 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b13292717521b321b1a5a1949183b563b263b372b17293627132927172859183b263b37275217285b263b3729362713292717521b263b372728575217283718381528132 box12112_21_gram638_run0_eq (box12112_21_gram638_run32_eq)

def box12112_21_gram638 : Tree 12 := .close 64 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5a1949183b563b263b3729362a152b132a2b1b321b1a57285b563b263b372b13292717521b321b1a5a1949183b563b263b372b17293627132927172859183b263b37275217285b263b3729362713292717521b263b372728575217283718381528132
private theorem box12112_21_gram638_checked : box12112_21_gram638.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram637_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram638_run (by decide +kernel)

private def box12112_21_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram637_right.bind (run row12112Orientation.signs 30 0x825151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17293628132b263b3728152653271325132927172835382))).map Grid.toRows)
private def box12112_21_gram639_run0 : Option (Grid 12) := box12112_21_gram639_run0Rows.map Grid.ofRows
private theorem box12112_21_gram639_run0_eq : (box12112_21_gram637_right.bind (run row12112Orientation.signs 30 0x825151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17293628132b263b3728152653271325132927172835382)) = box12112_21_gram639_run0 := by decide +kernel

private theorem box12112_21_gram639_run : box12112_21_gram637_right.bind (run row12112Orientation.signs 30 0x825151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17293628132b263b3728152653271325132927172835382) = box12112_21_gram639_run0 :=
  box12112_21_gram639_run0_eq

def box12112_21_gram639 : Tree 12 := .close 30 0x825151bab1a5a1949183b563b3729362a152b132a2b19271b1a5a1949183b563b263b372b17293628132b263b3728152653271325132927172835382
private theorem box12112_21_gram639_checked : box12112_21_gram639.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram637_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram639_run (by decide +kernel)

def box12112_21_gram637 : Tree 12 := .split 2 0xb2636532 2 8 (-127832457398718) box12112_21_gram638 box12112_21_gram639
private theorem box12112_21_gram637_checked : box12112_21_gram637.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram636_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram637_run box12112_21_gram637_left_eq box12112_21_gram637_right_eq box12112_21_gram638_checked box12112_21_gram639_checked

private def box12112_21_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram636_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532))).map Grid.toRows)
private def box12112_21_gram640_run0 : Option (Grid 12) := box12112_21_gram640_run0Rows.map Grid.ofRows
private theorem box12112_21_gram640_run0_eq : (box12112_21_gram636_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532)) = box12112_21_gram640_run0 := by decide +kernel

private theorem box12112_21_gram640_run : box12112_21_gram636_right.bind (run row12112Orientation.signs 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532) = box12112_21_gram640_run0 :=
  box12112_21_gram640_run0_eq

private def box12112_21_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram640_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram640_left : Option (Grid 12) := box12112_21_gram640_leftRows.map Grid.ofRows
private theorem box12112_21_gram640_left_eq : splitChild? row12112Orientation.signs box12112_21_gram640_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram640_left := by decide +kernel

private def box12112_21_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram640_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram640_right : Option (Grid 12) := box12112_21_gram640_rightRows.map Grid.ofRows
private theorem box12112_21_gram640_right_eq : splitChild? row12112Orientation.signs box12112_21_gram640_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram640_right := by decide +kernel

private def box12112_21_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram640_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b3729362b13292717521b263b37272859183b263b37293627532713292717285b263b3727521728572838132))).map Grid.toRows)
private def box12112_21_gram641_run0 : Option (Grid 12) := box12112_21_gram641_run0Rows.map Grid.ofRows
private theorem box12112_21_gram641_run0_eq : (box12112_21_gram640_left.bind (run row12112Orientation.signs 32 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b3729362b13292717521b263b37272859183b263b37293627532713292717285b263b3727521728572838132)) = box12112_21_gram641_run0 := by decide +kernel

private def box12112_21_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram641_run0.bind (run row12112Orientation.signs 21 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372))).map Grid.toRows)
private def box12112_21_gram641_run32 : Option (Grid 12) := box12112_21_gram641_run32Rows.map Grid.ofRows
private theorem box12112_21_gram641_run32_eq : (box12112_21_gram641_run0.bind (run row12112Orientation.signs 21 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372)) = box12112_21_gram641_run32 := by decide +kernel

private theorem box12112_21_gram641_run : box12112_21_gram640_left.bind (run row12112Orientation.signs 53 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b3729362b13292717521b263b37272859183b263b37293627532713292717285b263b3727521728572838132) = box12112_21_gram641_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b3729362b13292717521b263b37272859183b263b37293627532713292717285b263b3727521728572838132 box12112_21_gram641_run0_eq (box12112_21_gram641_run32_eq)

def box12112_21_gram641 : Tree 12 := .close 53 0xb1a5a1949183b5638152532151bab1a5a1949183b563b3729362a152b132a2b19271b1a5b563b263b372a152b1327132a2b1b1a57285a1949183b563b263b3729362b13292717521b263b37272859183b263b37293627532713292717285b263b3727521728572838132
private theorem box12112_21_gram641_checked : box12112_21_gram641.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram640_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram641_run (by decide +kernel)

private def box12112_21_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram640_right.bind (run row12112Orientation.signs 32 0x5283532151bab1a5a194b5639182b372b172a152653281325132a2b853869286a8b5b873b863b563b263b372815286326532713251327283b2635382b3728652))).map Grid.toRows)
private def box12112_21_gram642_run0 : Option (Grid 12) := box12112_21_gram642_run0Rows.map Grid.ofRows
private theorem box12112_21_gram642_run0_eq : (box12112_21_gram640_right.bind (run row12112Orientation.signs 32 0x5283532151bab1a5a194b5639182b372b172a152653281325132a2b853869286a8b5b873b863b563b263b372815286326532713251327283b2635382b3728652)) = box12112_21_gram642_run0 := by decide +kernel

private theorem box12112_21_gram642_run : box12112_21_gram640_right.bind (run row12112Orientation.signs 32 0x5283532151bab1a5a194b5639182b372b172a152653281325132a2b853869286a8b5b873b863b563b263b372815286326532713251327283b2635382b3728652) = box12112_21_gram642_run0 :=
  box12112_21_gram642_run0_eq

def box12112_21_gram642 : Tree 12 := .close 32 0x5283532151bab1a5a194b5639182b372b172a152653281325132a2b853869286a8b5b873b863b563b263b372815286326532713251327283b2635382b3728652
private theorem box12112_21_gram642_checked : box12112_21_gram642.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram640_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram642_run (by decide +kernel)

def box12112_21_gram640 : Tree 12 := .split 17 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b2636532 2 8 (-127832457398718) box12112_21_gram641 box12112_21_gram642
private theorem box12112_21_gram640_checked : box12112_21_gram640.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram636_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram640_run box12112_21_gram640_left_eq box12112_21_gram640_right_eq box12112_21_gram641_checked box12112_21_gram642_checked

def box12112_21_gram636 : Tree 12 := .split 8 0x72857521728575217283b16251322130 3 6 (29869923550216) box12112_21_gram637 box12112_21_gram640
private theorem box12112_21_gram636_checked : box12112_21_gram636.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram635_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram636_run box12112_21_gram636_left_eq box12112_21_gram636_right_eq box12112_21_gram637_checked box12112_21_gram640_checked

private def box12112_21_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram635_right.bind (run row12112Orientation.signs 14 0x72857521728592717521728371834253b16281528132513250322130))).map Grid.toRows)
private def box12112_21_gram643_run0 : Option (Grid 12) := box12112_21_gram643_run0Rows.map Grid.ofRows
private theorem box12112_21_gram643_run0_eq : (box12112_21_gram635_right.bind (run row12112Orientation.signs 14 0x72857521728592717521728371834253b16281528132513250322130)) = box12112_21_gram643_run0 := by decide +kernel

private theorem box12112_21_gram643_run : box12112_21_gram635_right.bind (run row12112Orientation.signs 14 0x72857521728592717521728371834253b16281528132513250322130) = box12112_21_gram643_run0 :=
  box12112_21_gram643_run0_eq

private def box12112_21_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram643_run0 0 0 3 6 (29869923550216) false).map Grid.toRows)
private def box12112_21_gram643_left : Option (Grid 12) := box12112_21_gram643_leftRows.map Grid.ofRows
private theorem box12112_21_gram643_left_eq : splitChild? row12112Orientation.signs box12112_21_gram643_run0 0 0 3 6 (29869923550216) false = box12112_21_gram643_left := by decide +kernel

private def box12112_21_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram643_run0 0 0 3 6 (29869923550216) true).map Grid.toRows)
private def box12112_21_gram643_right : Option (Grid 12) := box12112_21_gram643_rightRows.map Grid.ofRows
private theorem box12112_21_gram643_right_eq : splitChild? row12112Orientation.signs box12112_21_gram643_run0 0 0 3 6 (29869923550216) true = box12112_21_gram643_right := by decide +kernel

private def box12112_21_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram643_left.bind (run row12112Orientation.signs 14 0x86909071706393629271a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_21_gram644_run0 : Option (Grid 12) := box12112_21_gram644_run0Rows.map Grid.ofRows
private theorem box12112_21_gram644_run0_eq : (box12112_21_gram643_left.bind (run row12112Orientation.signs 14 0x86909071706393629271a19476839183867393629062863261326032)) = box12112_21_gram644_run0 := by decide +kernel

private theorem box12112_21_gram644_run : box12112_21_gram643_left.bind (run row12112Orientation.signs 14 0x86909071706393629271a19476839183867393629062863261326032) = box12112_21_gram644_run0 :=
  box12112_21_gram644_run0_eq

private def box12112_21_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram644_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram644_left : Option (Grid 12) := box12112_21_gram644_leftRows.map Grid.ofRows
private theorem box12112_21_gram644_left_eq : splitChild? row12112Orientation.signs box12112_21_gram644_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram644_left := by decide +kernel

private def box12112_21_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram644_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram644_right : Option (Grid 12) := box12112_21_gram644_rightRows.map Grid.ofRows
private theorem box12112_21_gram644_right_eq : splitChild? row12112Orientation.signs box12112_21_gram644_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram644_right := by decide +kernel

private def box12112_21_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram644_left.bind (run row12112Orientation.signs 19 0x8461864186216198819681939183869293628491927192867285728391837183815286328132))).map Grid.toRows)
private def box12112_21_gram645_run0 : Option (Grid 12) := box12112_21_gram645_run0Rows.map Grid.ofRows
private theorem box12112_21_gram645_run0_eq : (box12112_21_gram644_left.bind (run row12112Orientation.signs 19 0x8461864186216198819681939183869293628491927192867285728391837183815286328132)) = box12112_21_gram645_run0 := by decide +kernel

private theorem box12112_21_gram645_run : box12112_21_gram644_left.bind (run row12112Orientation.signs 19 0x8461864186216198819681939183869293628491927192867285728391837183815286328132) = box12112_21_gram645_run0 :=
  box12112_21_gram645_run0_eq

def box12112_21_gram645 : Tree 12 := .close 19 0x8461864186216198819681939183869293628491927192867285728391837183815286328132
private theorem box12112_21_gram645_checked : box12112_21_gram645.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram644_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram645_run (by decide +kernel)

private def box12112_21_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram644_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285752191837183b26381528132))).map Grid.toRows)
private def box12112_21_gram646_run0 : Option (Grid 12) := box12112_21_gram646_run0Rows.map Grid.ofRows
private theorem box12112_21_gram646_run0_eq : (box12112_21_gram644_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285752191837183b26381528132)) = box12112_21_gram646_run0 := by decide +kernel

private theorem box12112_21_gram646_run : box12112_21_gram644_right.bind (run row12112Orientation.signs 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285752191837183b26381528132) = box12112_21_gram646_run0 :=
  box12112_21_gram646_run0_eq

private def box12112_21_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram646_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram646_left : Option (Grid 12) := box12112_21_gram646_leftRows.map Grid.ofRows
private theorem box12112_21_gram646_left_eq : splitChild? row12112Orientation.signs box12112_21_gram646_run0 0 0 2 3 (71184355103728) false = box12112_21_gram646_left := by decide +kernel

private def box12112_21_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram646_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram646_right : Option (Grid 12) := box12112_21_gram646_rightRows.map Grid.ofRows
private theorem box12112_21_gram646_right_eq : splitChild? row12112Orientation.signs box12112_21_gram646_run0 0 0 2 3 (71184355103728) true = box12112_21_gram646_right := by decide +kernel

private def box12112_21_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram646_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b1726532713251327283b2635382b3722130))).map Grid.toRows)
private def box12112_21_gram647_run0 : Option (Grid 12) := box12112_21_gram647_run0Rows.map Grid.ofRows
private theorem box12112_21_gram647_run0_eq : (box12112_21_gram646_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b1726532713251327283b2635382b3722130)) = box12112_21_gram647_run0 := by decide +kernel

private theorem box12112_21_gram647_run : box12112_21_gram646_left.bind (run row12112Orientation.signs 12 0xb1a5b563b372b1726532713251327283b2635382b3722130) = box12112_21_gram647_run0 :=
  box12112_21_gram647_run0_eq

def box12112_21_gram647 : Tree 12 := .close 12 0xb1a5b563b372b1726532713251327283b2635382b3722130
private theorem box12112_21_gram647_checked : box12112_21_gram647.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram646_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram647_run (by decide +kernel)

private def box12112_21_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram646_right.bind (run row12112Orientation.signs 32 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063936290628152863276326532813261325132603275212130))).map Grid.toRows)
private def box12112_21_gram648_run0 : Option (Grid 12) := box12112_21_gram648_run0Rows.map Grid.ofRows
private theorem box12112_21_gram648_run0_eq : (box12112_21_gram646_right.bind (run row12112Orientation.signs 32 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063936290628152863276326532813261325132603275212130)) = box12112_21_gram648_run0 := by decide +kernel

private def box12112_21_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram648_run0.bind (run row12112Orientation.signs 24 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285))).map Grid.toRows)
private def box12112_21_gram648_run32 : Option (Grid 12) := box12112_21_gram648_run32Rows.map Grid.ofRows
private theorem box12112_21_gram648_run32_eq : (box12112_21_gram648_run0.bind (run row12112Orientation.signs 24 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285)) = box12112_21_gram648_run32 := by decide +kernel

private theorem box12112_21_gram648_run : box12112_21_gram646_right.bind (run row12112Orientation.signs 56 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063936290628152863276326532813261325132603275212130) = box12112_21_gram648_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063936290628152863276326532813261325132603275212130 box12112_21_gram648_run0_eq (box12112_21_gram648_run32_eq)

def box12112_21_gram648 : Tree 12 := .close 56 0xb241b421b490b96042304310429692869086b263b06380634063b372b1729062b4329071403143218690648092867285b263806370634253b3727632849143919071546190317521869042107285728391837183b2637063936290628152863276326532813261325132603275212130
private theorem box12112_21_gram648_checked : box12112_21_gram648.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram646_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram648_run (by decide +kernel)

def box12112_21_gram646 : Tree 12 := .split 27 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372403143917285752191837183b26381528132 2 3 (71184355103728) box12112_21_gram647 box12112_21_gram648
private theorem box12112_21_gram646_checked : box12112_21_gram646.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram644_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram646_run box12112_21_gram646_left_eq box12112_21_gram646_right_eq box12112_21_gram647_checked box12112_21_gram648_checked

def box12112_21_gram644 : Tree 12 := .split 14 0x86909071706393629271a19476839183867393629062863261326032 2 8 (-127832457398718) box12112_21_gram645 box12112_21_gram646
private theorem box12112_21_gram644_checked : box12112_21_gram644.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram643_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram644_run box12112_21_gram644_left_eq box12112_21_gram644_right_eq box12112_21_gram645_checked box12112_21_gram646_checked

private def box12112_21_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram643_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391936292719183b263936290626032))).map Grid.toRows)
private def box12112_21_gram649_run0 : Option (Grid 12) := box12112_21_gram649_run0Rows.map Grid.ofRows
private theorem box12112_21_gram649_run0_eq : (box12112_21_gram643_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391936292719183b263936290626032)) = box12112_21_gram649_run0 := by decide +kernel

private theorem box12112_21_gram649_run : box12112_21_gram643_right.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391936292719183b263936290626032) = box12112_21_gram649_run0 :=
  box12112_21_gram649_run0_eq

private def box12112_21_gram649_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram649_run0 0 0 2 8 (-127832457398718) false).map Grid.toRows)
private def box12112_21_gram649_left : Option (Grid 12) := box12112_21_gram649_leftRows.map Grid.ofRows
private theorem box12112_21_gram649_left_eq : splitChild? row12112Orientation.signs box12112_21_gram649_run0 0 0 2 8 (-127832457398718) false = box12112_21_gram649_left := by decide +kernel

private def box12112_21_gram649_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram649_run0 0 0 2 8 (-127832457398718) true).map Grid.toRows)
private def box12112_21_gram649_right : Option (Grid 12) := box12112_21_gram649_rightRows.map Grid.ofRows
private theorem box12112_21_gram649_right_eq : splitChild? row12112Orientation.signs box12112_21_gram649_run0 0 0 2 8 (-127832457398718) true = box12112_21_gram649_right := by decide +kernel

private def box12112_21_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram649_left.bind (run row12112Orientation.signs 32 0xb172b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132))).map Grid.toRows)
private def box12112_21_gram650_run0 : Option (Grid 12) := box12112_21_gram650_run0Rows.map Grid.ofRows
private theorem box12112_21_gram650_run0_eq : (box12112_21_gram649_left.bind (run row12112Orientation.signs 32 0xb172b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132)) = box12112_21_gram650_run0 := by decide +kernel

private def box12112_21_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram650_run0.bind (run row12112Orientation.signs 11 0xb172b142b4324251432154ba42969286b563b2636582))).map Grid.toRows)
private def box12112_21_gram650_run32 : Option (Grid 12) := box12112_21_gram650_run32Rows.map Grid.ofRows
private theorem box12112_21_gram650_run32_eq : (box12112_21_gram650_run0.bind (run row12112Orientation.signs 11 0xb172b142b4324251432154ba42969286b563b2636582)) = box12112_21_gram650_run32 := by decide +kernel

private theorem box12112_21_gram650_run : box12112_21_gram649_left.bind (run row12112Orientation.signs 43 0xb172b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132) = box12112_21_gram650_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb172b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132 box12112_21_gram650_run0_eq (box12112_21_gram650_run32_eq)

def box12112_21_gram650 : Tree 12 := .close 43 0xb172b142b4324251432154ba42969286b563b2636582b372b172b4324321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132
private theorem box12112_21_gram650_checked : box12112_21_gram650.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram649_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram650_run (by decide +kernel)

private def box12112_21_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram649_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_21_gram651_run0 : Option (Grid 12) := box12112_21_gram651_run0Rows.map Grid.ofRows
private theorem box12112_21_gram651_run0_eq : (box12112_21_gram649_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_21_gram651_run0 := by decide +kernel

private theorem box12112_21_gram651_run : box12112_21_gram649_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_21_gram651_run0 :=
  box12112_21_gram651_run0_eq

private def box12112_21_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram651_run0 0 0 2 3 (71184355103728) false).map Grid.toRows)
private def box12112_21_gram651_left : Option (Grid 12) := box12112_21_gram651_leftRows.map Grid.ofRows
private theorem box12112_21_gram651_left_eq : splitChild? row12112Orientation.signs box12112_21_gram651_run0 0 0 2 3 (71184355103728) false = box12112_21_gram651_left := by decide +kernel

private def box12112_21_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_21_gram651_run0 0 0 2 3 (71184355103728) true).map Grid.toRows)
private def box12112_21_gram651_right : Option (Grid 12) := box12112_21_gram651_rightRows.map Grid.ofRows
private theorem box12112_21_gram651_right_eq : splitChild? row12112Orientation.signs box12112_21_gram651_run0 0 0 2 3 (71184355103728) true = box12112_21_gram651_right := by decide +kernel

private def box12112_21_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram651_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b372b172936265327132513272835382))).map Grid.toRows)
private def box12112_21_gram652_run0 : Option (Grid 12) := box12112_21_gram652_run0Rows.map Grid.ofRows
private theorem box12112_21_gram652_run0_eq : (box12112_21_gram651_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b372b172936265327132513272835382)) = box12112_21_gram652_run0 := by decide +kernel

private theorem box12112_21_gram652_run : box12112_21_gram651_left.bind (run row12112Orientation.signs 12 0xb1a5a1949183b563b372b172936265327132513272835382) = box12112_21_gram652_run0 :=
  box12112_21_gram652_run0_eq

def box12112_21_gram652 : Tree 12 := .close 12 0xb1a5a1949183b563b372b172936265327132513272835382
private theorem box12112_21_gram652_checked : box12112_21_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram651_left = true :=
  Tree.checkToFrom_close_eq box12112_21_gram652_run (by decide +kernel)

private def box12112_21_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_21_gram651_right.bind (run row12112Orientation.signs 23 0x61946451643054bab563b372b432439142107285728391834253b372936281526532813261325132927175212130))).map Grid.toRows)
private def box12112_21_gram653_run0 : Option (Grid 12) := box12112_21_gram653_run0Rows.map Grid.ofRows
private theorem box12112_21_gram653_run0_eq : (box12112_21_gram651_right.bind (run row12112Orientation.signs 23 0x61946451643054bab563b372b432439142107285728391834253b372936281526532813261325132927175212130)) = box12112_21_gram653_run0 := by decide +kernel

private theorem box12112_21_gram653_run : box12112_21_gram651_right.bind (run row12112Orientation.signs 23 0x61946451643054bab563b372b432439142107285728391834253b372936281526532813261325132927175212130) = box12112_21_gram653_run0 :=
  box12112_21_gram653_run0_eq

def box12112_21_gram653 : Tree 12 := .close 23 0x61946451643054bab563b372b432439142107285728391834253b372936281526532813261325132927175212130
private theorem box12112_21_gram653_checked : box12112_21_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram651_right = true :=
  Tree.checkToFrom_close_eq box12112_21_gram653_run (by decide +kernel)

def box12112_21_gram651 : Tree 12 := .split 3 0xb263b3727285 2 3 (71184355103728) box12112_21_gram652 box12112_21_gram653
private theorem box12112_21_gram651_checked : box12112_21_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram649_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram651_run box12112_21_gram651_left_eq box12112_21_gram651_right_eq box12112_21_gram652_checked box12112_21_gram653_checked

def box12112_21_gram649 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391936292719183b263936290626032 2 8 (-127832457398718) box12112_21_gram650 box12112_21_gram651
private theorem box12112_21_gram649_checked : box12112_21_gram649.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram643_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram649_run box12112_21_gram649_left_eq box12112_21_gram649_right_eq box12112_21_gram650_checked box12112_21_gram651_checked

def box12112_21_gram643 : Tree 12 := .split 14 0x72857521728592717521728371834253b16281528132513250322130 3 6 (29869923550216) box12112_21_gram644 box12112_21_gram649
private theorem box12112_21_gram643_checked : box12112_21_gram643.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram635_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram643_run box12112_21_gram643_left_eq box12112_21_gram643_right_eq box12112_21_gram644_checked box12112_21_gram649_checked

def box12112_21_gram635 : Tree 12 := .split 0 0x0 2 3 (64579533259247) box12112_21_gram636 box12112_21_gram643
private theorem box12112_21_gram635_checked : box12112_21_gram635.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram629_right = true :=
  Tree.checkToFrom_split_eq box12112_21_gram635_run box12112_21_gram635_left_eq box12112_21_gram635_right_eq box12112_21_gram636_checked box12112_21_gram643_checked

def box12112_21_gram629 : Tree 12 := .split 4 0x5063516261326032 2 8 (-139263774643869) box12112_21_gram630 box12112_21_gram635
theorem box12112_21_gram629_checked : box12112_21_gram629.checkToFrom row12112Orientation.signs (fun _ => false) box12112_21_gram628_left = true :=
  Tree.checkToFrom_split_eq box12112_21_gram629_run box12112_21_gram629_left_eq box12112_21_gram629_right_eq box12112_21_gram630_checked box12112_21_gram635_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
