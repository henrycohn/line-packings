module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box14.Bounds

/-! # Gram checks for row 29512 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram11_left.bind (run row29512Orientation.signs 1 0x8340))).map Grid.toRows)
private def box29512_14_gram12_run0 : Option (Grid 12) := box29512_14_gram12_run0Rows.map Grid.ofRows
private theorem box29512_14_gram12_run0_eq : (box29512_14_gram11_left.bind (run row29512Orientation.signs 1 0x8340)) = box29512_14_gram12_run0 := by decide +kernel

private theorem box29512_14_gram12_run : box29512_14_gram11_left.bind (run row29512Orientation.signs 1 0x8340) = box29512_14_gram12_run0 :=
  box29512_14_gram12_run0_eq

private def box29512_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram12_run0 0 0 4 8 (-141622774436083) false).map Grid.toRows)
private def box29512_14_gram12_left : Option (Grid 12) := box29512_14_gram12_leftRows.map Grid.ofRows
private theorem box29512_14_gram12_left_eq : splitChild? row29512Orientation.signs box29512_14_gram12_run0 0 0 4 8 (-141622774436083) false = box29512_14_gram12_left := by decide +kernel

private def box29512_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram12_run0 0 0 4 8 (-141622774436083) true).map Grid.toRows)
private def box29512_14_gram12_right : Option (Grid 12) := box29512_14_gram12_rightRows.map Grid.ofRows
private theorem box29512_14_gram12_right_eq : splitChild? row29512Orientation.signs box29512_14_gram12_run0 0 0 4 8 (-141622774436083) true = box29512_14_gram12_right := by decide +kernel

private def box29512_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram12_left.bind (run row29512Orientation.signs 2 0xa2848340))).map Grid.toRows)
private def box29512_14_gram13_run0 : Option (Grid 12) := box29512_14_gram13_run0Rows.map Grid.ofRows
private theorem box29512_14_gram13_run0_eq : (box29512_14_gram12_left.bind (run row29512Orientation.signs 2 0xa2848340)) = box29512_14_gram13_run0 := by decide +kernel

private theorem box29512_14_gram13_run : box29512_14_gram12_left.bind (run row29512Orientation.signs 2 0xa2848340) = box29512_14_gram13_run0 :=
  box29512_14_gram13_run0_eq

private def box29512_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram13_run0 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box29512_14_gram13_left : Option (Grid 12) := box29512_14_gram13_leftRows.map Grid.ofRows
private theorem box29512_14_gram13_left_eq : splitChild? row29512Orientation.signs box29512_14_gram13_run0 0 0 0 8 (143099958150569) false = box29512_14_gram13_left := by decide +kernel

private def box29512_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram13_run0 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box29512_14_gram13_right : Option (Grid 12) := box29512_14_gram13_rightRows.map Grid.ofRows
private theorem box29512_14_gram13_right_eq : splitChild? row29512Orientation.signs box29512_14_gram13_run0 0 0 0 8 (143099958150569) true = box29512_14_gram13_right := by decide +kernel

private def box29512_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram13_left.bind (run row29512Orientation.signs 6 0x80a4a084a087a784a0828740))).map Grid.toRows)
private def box29512_14_gram14_run0 : Option (Grid 12) := box29512_14_gram14_run0Rows.map Grid.ofRows
private theorem box29512_14_gram14_run0_eq : (box29512_14_gram13_left.bind (run row29512Orientation.signs 6 0x80a4a084a087a784a0828740)) = box29512_14_gram14_run0 := by decide +kernel

private theorem box29512_14_gram14_run : box29512_14_gram13_left.bind (run row29512Orientation.signs 6 0x80a4a084a087a784a0828740) = box29512_14_gram14_run0 :=
  box29512_14_gram14_run0_eq

def box29512_14_gram14 : Tree 12 := .close 6 0x80a4a084a087a784a0828740
private theorem box29512_14_gram14_checked : box29512_14_gram14.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram14_run (by decide +kernel)

private def box29512_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram13_right.bind (run row29512Orientation.signs 32 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740714061a5a2837082a672768132a0a685618587a485a3a28332a0a740a340a140a0848791a04161a581a4a184a1322130a2837082853232808740834081408130))).map Grid.toRows)
private def box29512_14_gram15_run0 : Option (Grid 12) := box29512_14_gram15_run0Rows.map Grid.ofRows
private theorem box29512_14_gram15_run0_eq : (box29512_14_gram13_right.bind (run row29512Orientation.signs 32 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740714061a5a2837082a672768132a0a685618587a485a3a28332a0a740a340a140a0848791a04161a581a4a184a1322130a2837082853232808740834081408130)) = box29512_14_gram15_run0 := by decide +kernel

private def box29512_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram15_run0.bind (run row29512Orientation.signs 32 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740))).map Grid.toRows)
private def box29512_14_gram15_run32 : Option (Grid 12) := box29512_14_gram15_run32Rows.map Grid.ofRows
private theorem box29512_14_gram15_run32_eq : (box29512_14_gram15_run0.bind (run row29512Orientation.signs 32 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740)) = box29512_14_gram15_run32 := by decide +kernel

private def box29512_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram15_run32.bind (run row29512Orientation.signs 24 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082))).map Grid.toRows)
private def box29512_14_gram15_run64 : Option (Grid 12) := box29512_14_gram15_run64Rows.map Grid.ofRows
private theorem box29512_14_gram15_run64_eq : (box29512_14_gram15_run32.bind (run row29512Orientation.signs 24 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082)) = box29512_14_gram15_run64 := by decide +kernel

private theorem box29512_14_gram15_run : box29512_14_gram13_right.bind (run row29512Orientation.signs 88 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740714061a5a2837082a672768132a0a685618587a485a3a28332a0a740a340a140a0848791a04161a581a4a184a1322130a2837082853232808740834081408130) = box29512_14_gram15_run64 :=
  run_from_eq row29512Orientation.signs 32 56 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740714061a5a2837082a672768132a0a685618587a485a3a28332a0a740a340a140a0848791a04161a581a4a184a1322130a2837082853232808740834081408130 box29512_14_gram15_run0_eq (run_from_eq row29512Orientation.signs 32 24 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740 box29512_14_gram15_run32_eq (box29512_14_gram15_run64_eq))

private def box29512_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram15_run64 0 0 4 8 (-152907215653820) false).map Grid.toRows)
private def box29512_14_gram15_left : Option (Grid 12) := box29512_14_gram15_leftRows.map Grid.ofRows
private theorem box29512_14_gram15_left_eq : splitChild? row29512Orientation.signs box29512_14_gram15_run64 0 0 4 8 (-152907215653820) false = box29512_14_gram15_left := by decide +kernel

private def box29512_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram15_run64 0 0 4 8 (-152907215653820) true).map Grid.toRows)
private def box29512_14_gram15_right : Option (Grid 12) := box29512_14_gram15_rightRows.map Grid.ofRows
private theorem box29512_14_gram15_right_eq : splitChild? row29512Orientation.signs box29512_14_gram15_run64 0 0 4 8 (-152907215653820) true = box29512_14_gram15_right := by decide +kernel

private def box29512_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram15_left.bind (run row29512Orientation.signs 3 0x318081308310))).map Grid.toRows)
private def box29512_14_gram16_run0 : Option (Grid 12) := box29512_14_gram16_run0Rows.map Grid.ofRows
private theorem box29512_14_gram16_run0_eq : (box29512_14_gram15_left.bind (run row29512Orientation.signs 3 0x318081308310)) = box29512_14_gram16_run0 := by decide +kernel

private theorem box29512_14_gram16_run : box29512_14_gram15_left.bind (run row29512Orientation.signs 3 0x318081308310) = box29512_14_gram16_run0 :=
  box29512_14_gram16_run0_eq

def box29512_14_gram16 : Tree 12 := .close 3 0x318081308310
private theorem box29512_14_gram16_checked : box29512_14_gram16.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram16_run (by decide +kernel)

private def box29512_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram15_right.bind (run row29512Orientation.signs 3 0x318081408310))).map Grid.toRows)
private def box29512_14_gram17_run0 : Option (Grid 12) := box29512_14_gram17_run0Rows.map Grid.ofRows
private theorem box29512_14_gram17_run0_eq : (box29512_14_gram15_right.bind (run row29512Orientation.signs 3 0x318081408310)) = box29512_14_gram17_run0 := by decide +kernel

private theorem box29512_14_gram17_run : box29512_14_gram15_right.bind (run row29512Orientation.signs 3 0x318081408310) = box29512_14_gram17_run0 :=
  box29512_14_gram17_run0_eq

def box29512_14_gram17 : Tree 12 := .close 3 0x318081408310
private theorem box29512_14_gram17_checked : box29512_14_gram17.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram17_run (by decide +kernel)

def box29512_14_gram15 : Tree 12 := .split 88 0x817661a5a67261727681867187612170a74087407140618761a583747082a67286728761a74087407340714061a57082a672879176818761a7407140213061a57082a672879176818761a740714061a57082a67276818761a7407140a28370827681876132a061a5a67287917681a740714061a5a2837082a672768132a0a685618587a485a3a28332a0a740a340a140a0848791a04161a581a4a184a1322130a2837082853232808740834081408130 4 8 (-152907215653820) box29512_14_gram16 box29512_14_gram17
private theorem box29512_14_gram15_checked : box29512_14_gram15.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram15_run box29512_14_gram15_left_eq box29512_14_gram15_right_eq box29512_14_gram16_checked box29512_14_gram17_checked

def box29512_14_gram13 : Tree 12 := .split 2 0xa2848340 0 8 (143099958150569) box29512_14_gram14 box29512_14_gram15
private theorem box29512_14_gram13_checked : box29512_14_gram13.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram12_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram13_run box29512_14_gram13_left_eq box29512_14_gram13_right_eq box29512_14_gram14_checked box29512_14_gram15_checked

private def box29512_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram12_right.bind (run row29512Orientation.signs 1 0xa284))).map Grid.toRows)
private def box29512_14_gram18_run0 : Option (Grid 12) := box29512_14_gram18_run0Rows.map Grid.ofRows
private theorem box29512_14_gram18_run0_eq : (box29512_14_gram12_right.bind (run row29512Orientation.signs 1 0xa284)) = box29512_14_gram18_run0 := by decide +kernel

private theorem box29512_14_gram18_run : box29512_14_gram12_right.bind (run row29512Orientation.signs 1 0xa284) = box29512_14_gram18_run0 :=
  box29512_14_gram18_run0_eq

private def box29512_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram18_run0 0 0 0 8 (143099958150569) false).map Grid.toRows)
private def box29512_14_gram18_left : Option (Grid 12) := box29512_14_gram18_leftRows.map Grid.ofRows
private theorem box29512_14_gram18_left_eq : splitChild? row29512Orientation.signs box29512_14_gram18_run0 0 0 0 8 (143099958150569) false = box29512_14_gram18_left := by decide +kernel

private def box29512_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram18_run0 0 0 0 8 (143099958150569) true).map Grid.toRows)
private def box29512_14_gram18_right : Option (Grid 12) := box29512_14_gram18_rightRows.map Grid.ofRows
private theorem box29512_14_gram18_right_eq : splitChild? row29512Orientation.signs box29512_14_gram18_run0 0 0 0 8 (143099958150569) true = box29512_14_gram18_right := by decide +kernel

private def box29512_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340))).map Grid.toRows)
private def box29512_14_gram19_run0 : Option (Grid 12) := box29512_14_gram19_run0Rows.map Grid.ofRows
private theorem box29512_14_gram19_run0_eq : (box29512_14_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340)) = box29512_14_gram19_run0 := by decide +kernel

private theorem box29512_14_gram19_run : box29512_14_gram18_left.bind (run row29512Orientation.signs 6 0x80a4a084a082a28332808340) = box29512_14_gram19_run0 :=
  box29512_14_gram19_run0_eq

def box29512_14_gram19 : Tree 12 := .close 6 0x80a4a084a082a28332808340
private theorem box29512_14_gram19_checked : box29512_14_gram19.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram19_run (by decide +kernel)

private def box29512_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram18_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130))).map Grid.toRows)
private def box29512_14_gram20_run0 : Option (Grid 12) := box29512_14_gram20_run0Rows.map Grid.ofRows
private theorem box29512_14_gram20_run0_eq : (box29512_14_gram18_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130)) = box29512_14_gram20_run0 := by decide +kernel

private theorem box29512_14_gram20_run : box29512_14_gram18_right.bind (run row29512Orientation.signs 5 0x2130a283328083408130) = box29512_14_gram20_run0 :=
  box29512_14_gram20_run0_eq

private def box29512_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram20_run0 0 0 4 8 (-130338333218346) false).map Grid.toRows)
private def box29512_14_gram20_left : Option (Grid 12) := box29512_14_gram20_leftRows.map Grid.ofRows
private theorem box29512_14_gram20_left_eq : splitChild? row29512Orientation.signs box29512_14_gram20_run0 0 0 4 8 (-130338333218346) false = box29512_14_gram20_left := by decide +kernel

private def box29512_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram20_run0 0 0 4 8 (-130338333218346) true).map Grid.toRows)
private def box29512_14_gram20_right : Option (Grid 12) := box29512_14_gram20_rightRows.map Grid.ofRows
private theorem box29512_14_gram20_right_eq : splitChild? row29512Orientation.signs box29512_14_gram20_run0 0 0 4 8 (-130338333218346) true = box29512_14_gram20_right := by decide +kernel

private def box29512_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram20_left.bind (run row29512Orientation.signs 32 0x817661a5a16576846184a67264818761a6516185618485a3a2836472768142803280a7408740a3408340a1408140618580a4a08485a3a341a04161a581a4a1848532a13283408140))).map Grid.toRows)
private def box29512_14_gram21_run0 : Option (Grid 12) := box29512_14_gram21_run0Rows.map Grid.ofRows
private theorem box29512_14_gram21_run0_eq : (box29512_14_gram20_left.bind (run row29512Orientation.signs 32 0x817661a5a16576846184a67264818761a6516185618485a3a2836472768142803280a7408740a3408340a1408140618580a4a08485a3a341a04161a581a4a1848532a13283408140)) = box29512_14_gram21_run0 := by decide +kernel

private def box29512_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram21_run0.bind (run row29512Orientation.signs 4 0x817661a5a1657684))).map Grid.toRows)
private def box29512_14_gram21_run32 : Option (Grid 12) := box29512_14_gram21_run32Rows.map Grid.ofRows
private theorem box29512_14_gram21_run32_eq : (box29512_14_gram21_run0.bind (run row29512Orientation.signs 4 0x817661a5a1657684)) = box29512_14_gram21_run32 := by decide +kernel

private theorem box29512_14_gram21_run : box29512_14_gram20_left.bind (run row29512Orientation.signs 36 0x817661a5a16576846184a67264818761a6516185618485a3a2836472768142803280a7408740a3408340a1408140618580a4a08485a3a341a04161a581a4a1848532a13283408140) = box29512_14_gram21_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0x817661a5a16576846184a67264818761a6516185618485a3a2836472768142803280a7408740a3408340a1408140618580a4a08485a3a341a04161a581a4a1848532a13283408140 box29512_14_gram21_run0_eq (box29512_14_gram21_run32_eq)

def box29512_14_gram21 : Tree 12 := .close 36 0x817661a5a16576846184a67264818761a6516185618485a3a2836472768142803280a7408740a3408340a1408140618580a4a08485a3a341a04161a581a4a1848532a13283408140
private theorem box29512_14_gram21_checked : box29512_14_gram21.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram21_run (by decide +kernel)

private def box29512_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram20_right.bind (run row29512Orientation.signs 14 0x61a56472768142808740a14061a580a4a084a041a685a184a1328140))).map Grid.toRows)
private def box29512_14_gram22_run0 : Option (Grid 12) := box29512_14_gram22_run0Rows.map Grid.ofRows
private theorem box29512_14_gram22_run0_eq : (box29512_14_gram20_right.bind (run row29512Orientation.signs 14 0x61a56472768142808740a14061a580a4a084a041a685a184a1328140)) = box29512_14_gram22_run0 := by decide +kernel

private theorem box29512_14_gram22_run : box29512_14_gram20_right.bind (run row29512Orientation.signs 14 0x61a56472768142808740a14061a580a4a084a041a685a184a1328140) = box29512_14_gram22_run0 :=
  box29512_14_gram22_run0_eq

private def box29512_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram22_run0 0 0 0 8 (157872295396146) false).map Grid.toRows)
private def box29512_14_gram22_left : Option (Grid 12) := box29512_14_gram22_leftRows.map Grid.ofRows
private theorem box29512_14_gram22_left_eq : splitChild? row29512Orientation.signs box29512_14_gram22_run0 0 0 0 8 (157872295396146) false = box29512_14_gram22_left := by decide +kernel

private def box29512_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_14_gram22_run0 0 0 0 8 (157872295396146) true).map Grid.toRows)
private def box29512_14_gram22_right : Option (Grid 12) := box29512_14_gram22_rightRows.map Grid.ofRows
private theorem box29512_14_gram22_right_eq : splitChild? row29512Orientation.signs box29512_14_gram22_run0 0 0 0 8 (157872295396146) true = box29512_14_gram22_right := by decide +kernel

private def box29512_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram22_left.bind (run row29512Orientation.signs 2 0xa08484a0))).map Grid.toRows)
private def box29512_14_gram23_run0 : Option (Grid 12) := box29512_14_gram23_run0Rows.map Grid.ofRows
private theorem box29512_14_gram23_run0_eq : (box29512_14_gram22_left.bind (run row29512Orientation.signs 2 0xa08484a0)) = box29512_14_gram23_run0 := by decide +kernel

private theorem box29512_14_gram23_run : box29512_14_gram22_left.bind (run row29512Orientation.signs 2 0xa08484a0) = box29512_14_gram23_run0 :=
  box29512_14_gram23_run0_eq

def box29512_14_gram23 : Tree 12 := .close 2 0xa08484a0
private theorem box29512_14_gram23_checked : box29512_14_gram23.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box29512_14_gram23_run (by decide +kernel)

private def box29512_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_14_gram22_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140))).map Grid.toRows)
private def box29512_14_gram24_run0 : Option (Grid 12) := box29512_14_gram24_run0Rows.map Grid.ofRows
private theorem box29512_14_gram24_run0_eq : (box29512_14_gram22_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140)) = box29512_14_gram24_run0 := by decide +kernel

private theorem box29512_14_gram24_run : box29512_14_gram22_right.bind (run row29512Orientation.signs 7 0xa165a68461846472648142808140) = box29512_14_gram24_run0 :=
  box29512_14_gram24_run0_eq

def box29512_14_gram24 : Tree 12 := .close 7 0xa165a68461846472648142808140
private theorem box29512_14_gram24_checked : box29512_14_gram24.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram22_right = true :=
  Tree.checkToFrom_close_eq box29512_14_gram24_run (by decide +kernel)

def box29512_14_gram22 : Tree 12 := .split 14 0x61a56472768142808740a14061a580a4a084a041a685a184a1328140 0 8 (157872295396146) box29512_14_gram23 box29512_14_gram24
private theorem box29512_14_gram22_checked : box29512_14_gram22.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram20_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram22_run box29512_14_gram22_left_eq box29512_14_gram22_right_eq box29512_14_gram23_checked box29512_14_gram24_checked

def box29512_14_gram20 : Tree 12 := .split 5 0x2130a283328083408130 4 8 (-130338333218346) box29512_14_gram21 box29512_14_gram22
private theorem box29512_14_gram20_checked : box29512_14_gram20.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram20_run box29512_14_gram20_left_eq box29512_14_gram20_right_eq box29512_14_gram21_checked box29512_14_gram22_checked

def box29512_14_gram18 : Tree 12 := .split 1 0xa284 0 8 (143099958150569) box29512_14_gram19 box29512_14_gram20
private theorem box29512_14_gram18_checked : box29512_14_gram18.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box29512_14_gram18_run box29512_14_gram18_left_eq box29512_14_gram18_right_eq box29512_14_gram19_checked box29512_14_gram20_checked

def box29512_14_gram12 : Tree 12 := .split 1 0x8340 4 8 (-141622774436083) box29512_14_gram13 box29512_14_gram18
theorem box29512_14_gram12_checked : box29512_14_gram12.checkToFrom row29512Orientation.signs (fun _ => false) box29512_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box29512_14_gram12_run box29512_14_gram12_left_eq box29512_14_gram12_right_eq box29512_14_gram13_checked box29512_14_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
