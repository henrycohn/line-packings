module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box27739_15_start : Option (Grid 12) := box27739_15_startRows.map Grid.ofRows
private theorem box27739_15_start_eq : (some (angleStart row27739Pattern row27739Cuts (209329421742506, 209698857649439))) = box27739_15_start := by decide +kernel

private def box27739_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_start.bind (run row27739Orientation.signs 8 0x3210a052857184714371854121506120))).map Grid.toRows)
private def box27739_15_gram0_run0 : Option (Grid 12) := box27739_15_gram0_run0Rows.map Grid.ofRows
private theorem box27739_15_gram0_run0_eq : (box27739_15_start.bind (run row27739Orientation.signs 8 0x3210a052857184714371854121506120)) = box27739_15_gram0_run0 := by decide +kernel

private theorem box27739_15_gram0_run : box27739_15_start.bind (run row27739Orientation.signs 8 0x3210a052857184714371854121506120) = box27739_15_gram0_run0 :=
  box27739_15_gram0_run0_eq

private def box27739_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram0_run0 0 0 0 7 (93911658186324) false).map Grid.toRows)
private def box27739_15_gram0_left : Option (Grid 12) := box27739_15_gram0_leftRows.map Grid.ofRows
private theorem box27739_15_gram0_left_eq : splitChild? row27739Orientation.signs box27739_15_gram0_run0 0 0 0 7 (93911658186324) false = box27739_15_gram0_left := by decide +kernel

private def box27739_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram0_run0 0 0 0 7 (93911658186324) true).map Grid.toRows)
private def box27739_15_gram0_right : Option (Grid 12) := box27739_15_gram0_rightRows.map Grid.ofRows
private theorem box27739_15_gram0_right_eq : splitChild? row27739Orientation.signs box27739_15_gram0_run0 0 0 0 7 (93911658186324) true = box27739_15_gram0_right := by decide +kernel

private def box27739_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram0_left.bind (run row27739Orientation.signs 32 0xb19321303210b3979174327097402130731032107051405150213270213073107051b2a4507150213270213073103210507470544071425150213270213073103210705440715021213032707310))).map Grid.toRows)
private def box27739_15_gram1_run0 : Option (Grid 12) := box27739_15_gram1_run0Rows.map Grid.ofRows
private theorem box27739_15_gram1_run0_eq : (box27739_15_gram0_left.bind (run row27739Orientation.signs 32 0xb19321303210b3979174327097402130731032107051405150213270213073107051b2a4507150213270213073103210507470544071425150213270213073103210705440715021213032707310)) = box27739_15_gram1_run0 := by decide +kernel

private def box27739_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram1_run0.bind (run row27739Orientation.signs 7 0xb19321303210b397917432709740))).map Grid.toRows)
private def box27739_15_gram1_run32 : Option (Grid 12) := box27739_15_gram1_run32Rows.map Grid.ofRows
private theorem box27739_15_gram1_run32_eq : (box27739_15_gram1_run0.bind (run row27739Orientation.signs 7 0xb19321303210b397917432709740)) = box27739_15_gram1_run32 := by decide +kernel

private theorem box27739_15_gram1_run : box27739_15_gram0_left.bind (run row27739Orientation.signs 39 0xb19321303210b3979174327097402130731032107051405150213270213073107051b2a4507150213270213073103210507470544071425150213270213073103210705440715021213032707310) = box27739_15_gram1_run32 :=
  run_from_eq row27739Orientation.signs 32 7 0xb19321303210b3979174327097402130731032107051405150213270213073107051b2a4507150213270213073103210507470544071425150213270213073103210705440715021213032707310 box27739_15_gram1_run0_eq (box27739_15_gram1_run32_eq)

private def box27739_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram1_run32 0 0 0 7 (80383633632484) false).map Grid.toRows)
private def box27739_15_gram1_left : Option (Grid 12) := box27739_15_gram1_leftRows.map Grid.ofRows
private theorem box27739_15_gram1_left_eq : splitChild? row27739Orientation.signs box27739_15_gram1_run32 0 0 0 7 (80383633632484) false = box27739_15_gram1_left := by decide +kernel

private def box27739_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram1_run32 0 0 0 7 (80383633632484) true).map Grid.toRows)
private def box27739_15_gram1_right : Option (Grid 12) := box27739_15_gram1_rightRows.map Grid.ofRows
private theorem box27739_15_gram1_right_eq : splitChild? row27739Orientation.signs box27739_15_gram1_run32 0 0 0 7 (80383633632484) true = box27739_15_gram1_right := by decide +kernel

private def box27739_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram1_left.bind (run row27739Orientation.signs 3 0x307173203210))).map Grid.toRows)
private def box27739_15_gram2_run0 : Option (Grid 12) := box27739_15_gram2_run0Rows.map Grid.ofRows
private theorem box27739_15_gram2_run0_eq : (box27739_15_gram1_left.bind (run row27739Orientation.signs 3 0x307173203210)) = box27739_15_gram2_run0 := by decide +kernel

private theorem box27739_15_gram2_run : box27739_15_gram1_left.bind (run row27739Orientation.signs 3 0x307173203210) = box27739_15_gram2_run0 :=
  box27739_15_gram2_run0_eq

def box27739_15_gram2 : Tree 12 := .close 3 0x307173203210
private theorem box27739_15_gram2_checked : box27739_15_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box27739_15_gram2_run (by decide +kernel)

private def box27739_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram1_right.bind (run row27739Orientation.signs 32 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184b084a084b5939253905361528132847182715271954021303210a8b4b0a4a0849053813240518270954021305310321080738271807150714071327021707310))).map Grid.toRows)
private def box27739_15_gram3_run0 : Option (Grid 12) := box27739_15_gram3_run0Rows.map Grid.ofRows
private theorem box27739_15_gram3_run0_eq : (box27739_15_gram1_right.bind (run row27739Orientation.signs 32 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184b084a084b5939253905361528132847182715271954021303210a8b4b0a4a0849053813240518270954021305310321080738271807150714071327021707310)) = box27739_15_gram3_run0 := by decide +kernel

private def box27739_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram3_run0.bind (run row27739Orientation.signs 32 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184))).map Grid.toRows)
private def box27739_15_gram3_run32 : Option (Grid 12) := box27739_15_gram3_run32Rows.map Grid.ofRows
private theorem box27739_15_gram3_run32_eq : (box27739_15_gram3_run0.bind (run row27739Orientation.signs 32 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184)) = box27739_15_gram3_run32 := by decide +kernel

private def box27739_15_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram3_run32.bind (run row27739Orientation.signs 29 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271))).map Grid.toRows)
private def box27739_15_gram3_run64 : Option (Grid 12) := box27739_15_gram3_run64Rows.map Grid.ofRows
private theorem box27739_15_gram3_run64_eq : (box27739_15_gram3_run32.bind (run row27739Orientation.signs 29 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271)) = box27739_15_gram3_run64 := by decide +kernel

private theorem box27739_15_gram3_run : box27739_15_gram1_right.bind (run row27739Orientation.signs 93 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184b084a084b5939253905361528132847182715271954021303210a8b4b0a4a0849053813240518270954021305310321080738271807150714071327021707310) = box27739_15_gram3_run64 :=
  run_from_eq row27739Orientation.signs 32 61 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184b084a084b5939253905361528132847182715271954021303210a8b4b0a4a0849053813240518270954021305310321080738271807150714071327021707310 box27739_15_gram3_run0_eq (run_from_eq row27739Orientation.signs 32 29 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184 box27739_15_gram3_run32_eq (box27739_15_gram3_run64_eq))

private def box27739_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram3_run64 0 0 0 7 (87147645909404) false).map Grid.toRows)
private def box27739_15_gram3_left : Option (Grid 12) := box27739_15_gram3_leftRows.map Grid.ofRows
private theorem box27739_15_gram3_left_eq : splitChild? row27739Orientation.signs box27739_15_gram3_run64 0 0 0 7 (87147645909404) false = box27739_15_gram3_left := by decide +kernel

private def box27739_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram3_run64 0 0 0 7 (87147645909404) true).map Grid.toRows)
private def box27739_15_gram3_right : Option (Grid 12) := box27739_15_gram3_rightRows.map Grid.ofRows
private theorem box27739_15_gram3_right_eq : splitChild? row27739Orientation.signs box27739_15_gram3_run64 0 0 0 7 (87147645909404) true = box27739_15_gram3_right := by decide +kernel

private def box27739_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram3_left.bind (run row27739Orientation.signs 11 0x21838273817381b2b152b28182715271327021707310))).map Grid.toRows)
private def box27739_15_gram4_run0 : Option (Grid 12) := box27739_15_gram4_run0Rows.map Grid.ofRows
private theorem box27739_15_gram4_run0_eq : (box27739_15_gram3_left.bind (run row27739Orientation.signs 11 0x21838273817381b2b152b28182715271327021707310)) = box27739_15_gram4_run0 := by decide +kernel

private theorem box27739_15_gram4_run : box27739_15_gram3_left.bind (run row27739Orientation.signs 11 0x21838273817381b2b152b28182715271327021707310) = box27739_15_gram4_run0 :=
  box27739_15_gram4_run0_eq

def box27739_15_gram4 : Tree 12 := .close 11 0x21838273817381b2b152b28182715271327021707310
private theorem box27739_15_gram4_checked : box27739_15_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27739_15_gram4_run (by decide +kernel)

private def box27739_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram3_right.bind (run row27739Orientation.signs 8 0x108381b2b152b2818271527180712170))).map Grid.toRows)
private def box27739_15_gram5_run0 : Option (Grid 12) := box27739_15_gram5_run0Rows.map Grid.ofRows
private theorem box27739_15_gram5_run0_eq : (box27739_15_gram3_right.bind (run row27739Orientation.signs 8 0x108381b2b152b2818271527180712170)) = box27739_15_gram5_run0 := by decide +kernel

private theorem box27739_15_gram5_run : box27739_15_gram3_right.bind (run row27739Orientation.signs 8 0x108381b2b152b2818271527180712170) = box27739_15_gram5_run0 :=
  box27739_15_gram5_run0_eq

def box27739_15_gram5 : Tree 12 := .close 8 0x108381b2b152b2818271527180712170
private theorem box27739_15_gram5_checked : box27739_15_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27739_15_gram5_run (by decide +kernel)

def box27739_15_gram3 : Tree 12 := .split 93 0xb187b721b187b593b352b15281328271b721b187b593b35281328271b721b18781328271b72121303210b18781328271b721b1878132b7818271b721b296b18492538132847182715271b621954021303210b296b1849053b1528132613284718271b6218132b2818271b5409540213032106197b296b0a4b184b084a084b5939253905361528132847182715271954021303210a8b4b0a4a0849053813240518270954021305310321080738271807150714071327021707310 0 7 (87147645909404) box27739_15_gram4 box27739_15_gram5
private theorem box27739_15_gram3_checked : box27739_15_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box27739_15_gram3_run box27739_15_gram3_left_eq box27739_15_gram3_right_eq box27739_15_gram4_checked box27739_15_gram5_checked

def box27739_15_gram1 : Tree 12 := .split 39 0xb19321303210b3979174327097402130731032107051405150213270213073107051b2a4507150213270213073103210507470544071425150213270213073103210705440715021213032707310 0 7 (80383633632484) box27739_15_gram2 box27739_15_gram3
private theorem box27739_15_gram1_checked : box27739_15_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box27739_15_gram1_run box27739_15_gram1_left_eq box27739_15_gram1_right_eq box27739_15_gram2_checked box27739_15_gram3_checked

private def box27739_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071))).map Grid.toRows)
private def box27739_15_gram6_run0 : Option (Grid 12) := box27739_15_gram6_run0Rows.map Grid.ofRows
private theorem box27739_15_gram6_run0_eq : (box27739_15_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071)) = box27739_15_gram6_run0 := by decide +kernel

private theorem box27739_15_gram6_run : box27739_15_gram0_right.bind (run row27739Orientation.signs 6 0x705476534031435080715071) = box27739_15_gram6_run0 :=
  box27739_15_gram6_run0_eq

private def box27739_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram6_run0 0 0 0 7 (124563338655298) false).map Grid.toRows)
private def box27739_15_gram6_left : Option (Grid 12) := box27739_15_gram6_leftRows.map Grid.ofRows
private theorem box27739_15_gram6_left_eq : splitChild? row27739Orientation.signs box27739_15_gram6_run0 0 0 0 7 (124563338655298) false = box27739_15_gram6_left := by decide +kernel

private def box27739_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram6_run0 0 0 0 7 (124563338655298) true).map Grid.toRows)
private def box27739_15_gram6_right : Option (Grid 12) := box27739_15_gram6_rightRows.map Grid.ofRows
private theorem box27739_15_gram6_right_eq : splitChild? row27739Orientation.signs box27739_15_gram6_run0 0 0 0 7 (124563338655298) true = box27739_15_gram6_right := by decide +kernel

private theorem box27739_15_gram7_run : box27739_15_gram6_left.bind (run row27739Orientation.signs 0 0x0) = box27739_15_gram6_left :=
  run_from_zero row27739Orientation.signs 0 box27739_15_gram6_left

private def box27739_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram6_left 0 0 0 7 (109237498420811) false).map Grid.toRows)
private def box27739_15_gram7_left : Option (Grid 12) := box27739_15_gram7_leftRows.map Grid.ofRows
private theorem box27739_15_gram7_left_eq : splitChild? row27739Orientation.signs box27739_15_gram6_left 0 0 0 7 (109237498420811) false = box27739_15_gram7_left := by decide +kernel

private def box27739_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram6_left 0 0 0 7 (109237498420811) true).map Grid.toRows)
private def box27739_15_gram7_right : Option (Grid 12) := box27739_15_gram7_rightRows.map Grid.ofRows
private theorem box27739_15_gram7_right_eq : splitChild? row27739Orientation.signs box27739_15_gram6_left 0 0 0 7 (109237498420811) true = box27739_15_gram7_right := by decide +kernel

private def box27739_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram7_left.bind (run row27739Orientation.signs 32 0xb296b184b19392539154649364539053435095405310b695b38490539143527150715341b29021704350b54095402130b0845074b083807342534371407132707310))).map Grid.toRows)
private def box27739_15_gram8_run0 : Option (Grid 12) := box27739_15_gram8_run0Rows.map Grid.ofRows
private theorem box27739_15_gram8_run0_eq : (box27739_15_gram7_left.bind (run row27739Orientation.signs 32 0xb296b184b19392539154649364539053435095405310b695b38490539143527150715341b29021704350b54095402130b0845074b083807342534371407132707310)) = box27739_15_gram8_run0 := by decide +kernel

private def box27739_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram8_run0.bind (run row27739Orientation.signs 1 0xb296))).map Grid.toRows)
private def box27739_15_gram8_run32 : Option (Grid 12) := box27739_15_gram8_run32Rows.map Grid.ofRows
private theorem box27739_15_gram8_run32_eq : (box27739_15_gram8_run0.bind (run row27739Orientation.signs 1 0xb296)) = box27739_15_gram8_run32 := by decide +kernel

private theorem box27739_15_gram8_run : box27739_15_gram7_left.bind (run row27739Orientation.signs 33 0xb296b184b19392539154649364539053435095405310b695b38490539143527150715341b29021704350b54095402130b0845074b083807342534371407132707310) = box27739_15_gram8_run32 :=
  run_from_eq row27739Orientation.signs 32 1 0xb296b184b19392539154649364539053435095405310b695b38490539143527150715341b29021704350b54095402130b0845074b083807342534371407132707310 box27739_15_gram8_run0_eq (box27739_15_gram8_run32_eq)

private def box27739_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram8_run32 0 0 0 7 (101574578303567) false).map Grid.toRows)
private def box27739_15_gram8_left : Option (Grid 12) := box27739_15_gram8_leftRows.map Grid.ofRows
private theorem box27739_15_gram8_left_eq : splitChild? row27739Orientation.signs box27739_15_gram8_run32 0 0 0 7 (101574578303567) false = box27739_15_gram8_left := by decide +kernel

private def box27739_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram8_run32 0 0 0 7 (101574578303567) true).map Grid.toRows)
private def box27739_15_gram8_right : Option (Grid 12) := box27739_15_gram8_rightRows.map Grid.ofRows
private theorem box27739_15_gram8_right_eq : splitChild? row27739Orientation.signs box27739_15_gram8_run32 0 0 0 7 (101574578303567) true = box27739_15_gram8_right := by decide +kernel

private def box27739_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram8_left.bind (run row27739Orientation.signs 24 0xb29692b4b294b482b642b281847182718130b296b184817380739253b642b28153718271527142713270217095407310))).map Grid.toRows)
private def box27739_15_gram9_run0 : Option (Grid 12) := box27739_15_gram9_run0Rows.map Grid.ofRows
private theorem box27739_15_gram9_run0_eq : (box27739_15_gram8_left.bind (run row27739Orientation.signs 24 0xb29692b4b294b482b642b281847182718130b296b184817380739253b642b28153718271527142713270217095407310)) = box27739_15_gram9_run0 := by decide +kernel

private theorem box27739_15_gram9_run : box27739_15_gram8_left.bind (run row27739Orientation.signs 24 0xb29692b4b294b482b642b281847182718130b296b184817380739253b642b28153718271527142713270217095407310) = box27739_15_gram9_run0 :=
  box27739_15_gram9_run0_eq

def box27739_15_gram9 : Tree 12 := .close 24 0xb29692b4b294b482b642b281847182718130b296b184817380739253b642b28153718271527142713270217095407310
private theorem box27739_15_gram9_checked : box27739_15_gram9.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box27739_15_gram9_run (by decide +kernel)

private def box27739_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram8_right.bind (run row27739Orientation.signs 24 0x108381b2b182b152b296b184b5939253b642b28184718271534143509540817380734371527142715071327021707310))).map Grid.toRows)
private def box27739_15_gram10_run0 : Option (Grid 12) := box27739_15_gram10_run0Rows.map Grid.ofRows
private theorem box27739_15_gram10_run0_eq : (box27739_15_gram8_right.bind (run row27739Orientation.signs 24 0x108381b2b182b152b296b184b5939253b642b28184718271534143509540817380734371527142715071327021707310)) = box27739_15_gram10_run0 := by decide +kernel

private theorem box27739_15_gram10_run : box27739_15_gram8_right.bind (run row27739Orientation.signs 24 0x108381b2b182b152b296b184b5939253b642b28184718271534143509540817380734371527142715071327021707310) = box27739_15_gram10_run0 :=
  box27739_15_gram10_run0_eq

def box27739_15_gram10 : Tree 12 := .close 24 0x108381b2b182b152b296b184b5939253b642b28184718271534143509540817380734371527142715071327021707310
private theorem box27739_15_gram10_checked : box27739_15_gram10.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram8_right = true :=
  Tree.checkToFrom_close_eq box27739_15_gram10_run (by decide +kernel)

def box27739_15_gram8 : Tree 12 := .split 33 0xb296b184b19392539154649364539053435095405310b695b38490539143527150715341b29021704350b54095402130b0845074b083807342534371407132707310 0 7 (101574578303567) box27739_15_gram9 box27739_15_gram10
private theorem box27739_15_gram8_checked : box27739_15_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box27739_15_gram8_run box27739_15_gram8_left_eq box27739_15_gram8_right_eq box27739_15_gram9_checked box27739_15_gram10_checked

private def box27739_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram7_right.bind (run row27739Orientation.signs 17 0x90539540425390535341403143509540975390535341403143509540507132707310))).map Grid.toRows)
private def box27739_15_gram11_run0 : Option (Grid 12) := box27739_15_gram11_run0Rows.map Grid.ofRows
private theorem box27739_15_gram11_run0_eq : (box27739_15_gram7_right.bind (run row27739Orientation.signs 17 0x90539540425390535341403143509540975390535341403143509540507132707310)) = box27739_15_gram11_run0 := by decide +kernel

private theorem box27739_15_gram11_run : box27739_15_gram7_right.bind (run row27739Orientation.signs 17 0x90539540425390535341403143509540975390535341403143509540507132707310) = box27739_15_gram11_run0 :=
  box27739_15_gram11_run0_eq

private def box27739_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram11_run0 0 0 0 7 (116900418538054) false).map Grid.toRows)
private def box27739_15_gram11_left : Option (Grid 12) := box27739_15_gram11_leftRows.map Grid.ofRows
private theorem box27739_15_gram11_left_eq : splitChild? row27739Orientation.signs box27739_15_gram11_run0 0 0 0 7 (116900418538054) false = box27739_15_gram11_left := by decide +kernel

private def box27739_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram11_run0 0 0 0 7 (116900418538054) true).map Grid.toRows)
private def box27739_15_gram11_right : Option (Grid 12) := box27739_15_gram11_rightRows.map Grid.ofRows
private theorem box27739_15_gram11_right_eq : splitChild? row27739Orientation.signs box27739_15_gram11_run0 0 0 0 7 (116900418538054) true = box27739_15_gram11_right := by decide +kernel

private def box27739_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram11_left.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593b193925390536532847182715271427150715341b29092702170974095409140b384b08491745074b08381732173807390537632537143714071327097407310))).map Grid.toRows)
private def box27739_15_gram12_run0 : Option (Grid 12) := box27739_15_gram12_run0Rows.map Grid.ofRows
private theorem box27739_15_gram12_run0_eq : (box27739_15_gram11_left.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593b193925390536532847182715271427150715341b29092702170974095409140b384b08491745074b08381732173807390537632537143714071327097407310)) = box27739_15_gram12_run0 := by decide +kernel

private def box27739_15_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram12_run0.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593))).map Grid.toRows)
private def box27739_15_gram12_run32 : Option (Grid 12) := box27739_15_gram12_run32Rows.map Grid.ofRows
private theorem box27739_15_gram12_run32_eq : (box27739_15_gram12_run0.bind (run row27739Orientation.signs 32 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593)) = box27739_15_gram12_run32 := by decide +kernel

private def box27739_15_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram12_run32.bind (run row27739Orientation.signs 11 0x21b8b296b6a59265b174b593b3526532b721954065ba))).map Grid.toRows)
private def box27739_15_gram12_run64 : Option (Grid 12) := box27739_15_gram12_run64Rows.map Grid.ofRows
private theorem box27739_15_gram12_run64_eq : (box27739_15_gram12_run32.bind (run row27739Orientation.signs 11 0x21b8b296b6a59265b174b593b3526532b721954065ba)) = box27739_15_gram12_run64 := by decide +kernel

private theorem box27739_15_gram12_run : box27739_15_gram11_left.bind (run row27739Orientation.signs 75 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593b193925390536532847182715271427150715341b29092702170974095409140b384b08491745074b08381732173807390537632537143714071327097407310) = box27739_15_gram12_run64 :=
  run_from_eq row27739Orientation.signs 32 43 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593b193925390536532847182715271427150715341b29092702170974095409140b384b08491745074b08381732173807390537632537143714071327097407310 box27739_15_gram12_run0_eq (run_from_eq row27739Orientation.signs 32 11 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593 box27739_15_gram12_run32_eq (box27739_15_gram12_run64_eq))

def box27739_15_gram12 : Tree 12 := .close 75 0x21b8b296b6a59265b174b593b3526532b721954065bab296639532959265b593b1939053b352b621954065ba65976197b2969174b593b19392539053b3525341b6214350974095406197b296b695b284b1849174b593b193925390536532847182715271427150715341b29092702170974095409140b384b08491745074b08381732173807390537632537143714071327097407310
private theorem box27739_15_gram12_checked : box27739_15_gram12.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box27739_15_gram12_run (by decide +kernel)

private def box27739_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram11_right.bind (run row27739Orientation.signs 29 0x65bab6956597a175b59397409540a785a8b49053b4909540b083527390535341504140319540b384b08486739053763243718071507132707310))).map Grid.toRows)
private def box27739_15_gram13_run0 : Option (Grid 12) := box27739_15_gram13_run0Rows.map Grid.ofRows
private theorem box27739_15_gram13_run0_eq : (box27739_15_gram11_right.bind (run row27739Orientation.signs 29 0x65bab6956597a175b59397409540a785a8b49053b4909540b083527390535341504140319540b384b08486739053763243718071507132707310)) = box27739_15_gram13_run0 := by decide +kernel

private theorem box27739_15_gram13_run : box27739_15_gram11_right.bind (run row27739Orientation.signs 29 0x65bab6956597a175b59397409540a785a8b49053b4909540b083527390535341504140319540b384b08486739053763243718071507132707310) = box27739_15_gram13_run0 :=
  box27739_15_gram13_run0_eq

private def box27739_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram13_run0 0 0 0 7 (120731878596676) false).map Grid.toRows)
private def box27739_15_gram13_left : Option (Grid 12) := box27739_15_gram13_leftRows.map Grid.ofRows
private theorem box27739_15_gram13_left_eq : splitChild? row27739Orientation.signs box27739_15_gram13_run0 0 0 0 7 (120731878596676) false = box27739_15_gram13_left := by decide +kernel

private def box27739_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_15_gram13_run0 0 0 0 7 (120731878596676) true).map Grid.toRows)
private def box27739_15_gram13_right : Option (Grid 12) := box27739_15_gram13_rightRows.map Grid.ofRows
private theorem box27739_15_gram13_right_eq : splitChild? row27739Orientation.signs box27739_15_gram13_run0 0 0 0 7 (120731878596676) true = box27739_15_gram13_right := by decide +kernel

private def box27739_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram13_left.bind (run row27739Orientation.signs 32 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b7409740954065bab296b6a586a5b6956175a265a165a0b4b084a0845074a354b593b083657352738173617321738073925361539053763253714371407132707310))).map Grid.toRows)
private def box27739_15_gram14_run0 : Option (Grid 12) := box27739_15_gram14_run0Rows.map Grid.ofRows
private theorem box27739_15_gram14_run0_eq : (box27739_15_gram13_left.bind (run row27739Orientation.signs 32 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b7409740954065bab296b6a586a5b6956175a265a165a0b4b084a0845074a354b593b083657352738173617321738073925361539053763253714371407132707310)) = box27739_15_gram14_run0 := by decide +kernel

private def box27739_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram14_run0.bind (run row27739Orientation.signs 32 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b740))).map Grid.toRows)
private def box27739_15_gram14_run32 : Option (Grid 12) := box27739_15_gram14_run32Rows.map Grid.ofRows
private theorem box27739_15_gram14_run32_eq : (box27739_15_gram14_run0.bind (run row27739Orientation.signs 32 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b740)) = box27739_15_gram14_run32 := by decide +kernel

private theorem box27739_15_gram14_run : box27739_15_gram13_left.bind (run row27739Orientation.signs 64 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b7409740954065bab296b6a586a5b6956175a265a165a0b4b084a0845074a354b593b083657352738173617321738073925361539053763253714371407132707310) = box27739_15_gram14_run32 :=
  run_from_eq row27739Orientation.signs 32 32 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b7409740954065bab296b6a586a5b6956175a265a165a0b4b084a0845074a354b593b083657352738173617321738073925361539053763253714371407132707310 box27739_15_gram14_run0_eq (box27739_15_gram14_run32_eq)

def box27739_15_gram14 : Tree 12 := .close 64 0xb086b0768076b7a5b6a586a576956095a875a8b4b593b6838673a7639053b352a352635260526532857184715271507153418621a321b49082702170a350b7409740954065bab296b6a586a5b6956175a265a165a0b4b084a0845074a354b593b083657352738173617321738073925361539053763253714371407132707310
private theorem box27739_15_gram14_checked : box27739_15_gram14.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box27739_15_gram14_run (by decide +kernel)

private def box27739_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram13_right.bind (run row27739Orientation.signs 15 0x217552735263534165ba63b9b6a5b695b384657376324371327021707310))).map Grid.toRows)
private def box27739_15_gram15_run0 : Option (Grid 12) := box27739_15_gram15_run0Rows.map Grid.ofRows
private theorem box27739_15_gram15_run0_eq : (box27739_15_gram13_right.bind (run row27739Orientation.signs 15 0x217552735263534165ba63b9b6a5b695b384657376324371327021707310)) = box27739_15_gram15_run0 := by decide +kernel

private theorem box27739_15_gram15_run : box27739_15_gram13_right.bind (run row27739Orientation.signs 15 0x217552735263534165ba63b9b6a5b695b384657376324371327021707310) = box27739_15_gram15_run0 :=
  box27739_15_gram15_run0_eq

def box27739_15_gram15 : Tree 12 := .close 15 0x217552735263534165ba63b9b6a5b695b384657376324371327021707310
private theorem box27739_15_gram15_checked : box27739_15_gram15.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box27739_15_gram15_run (by decide +kernel)

def box27739_15_gram13 : Tree 12 := .split 29 0x65bab6956597a175b59397409540a785a8b49053b4909540b083527390535341504140319540b384b08486739053763243718071507132707310 0 7 (120731878596676) box27739_15_gram14 box27739_15_gram15
private theorem box27739_15_gram13_checked : box27739_15_gram13.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box27739_15_gram13_run box27739_15_gram13_left_eq box27739_15_gram13_right_eq box27739_15_gram14_checked box27739_15_gram15_checked

def box27739_15_gram11 : Tree 12 := .split 17 0x90539540425390535341403143509540975390535341403143509540507132707310 0 7 (116900418538054) box27739_15_gram12 box27739_15_gram13
private theorem box27739_15_gram11_checked : box27739_15_gram11.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box27739_15_gram11_run box27739_15_gram11_left_eq box27739_15_gram11_right_eq box27739_15_gram12_checked box27739_15_gram13_checked

def box27739_15_gram7 : Tree 12 := .split 0 0x0 0 7 (109237498420811) box27739_15_gram8 box27739_15_gram11
private theorem box27739_15_gram7_checked : box27739_15_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box27739_15_gram7_run box27739_15_gram7_left_eq box27739_15_gram7_right_eq box27739_15_gram8_checked box27739_15_gram11_checked

private def box27739_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_15_gram6_right.bind (run row27739Orientation.signs 28 0x52b8b5a6b296b6a5b695b5938573657382739253763253715271534182703270217095407310b38490535371437180715071407170317310))).map Grid.toRows)
private def box27739_15_gram16_run0 : Option (Grid 12) := box27739_15_gram16_run0Rows.map Grid.ofRows
private theorem box27739_15_gram16_run0_eq : (box27739_15_gram6_right.bind (run row27739Orientation.signs 28 0x52b8b5a6b296b6a5b695b5938573657382739253763253715271534182703270217095407310b38490535371437180715071407170317310)) = box27739_15_gram16_run0 := by decide +kernel

private theorem box27739_15_gram16_run : box27739_15_gram6_right.bind (run row27739Orientation.signs 28 0x52b8b5a6b296b6a5b695b5938573657382739253763253715271534182703270217095407310b38490535371437180715071407170317310) = box27739_15_gram16_run0 :=
  box27739_15_gram16_run0_eq

def box27739_15_gram16 : Tree 12 := .close 28 0x52b8b5a6b296b6a5b695b5938573657382739253763253715271534182703270217095407310b38490535371437180715071407170317310
private theorem box27739_15_gram16_checked : box27739_15_gram16.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram6_right = true :=
  Tree.checkToFrom_close_eq box27739_15_gram16_run (by decide +kernel)

def box27739_15_gram6 : Tree 12 := .split 6 0x705476534031435080715071 0 7 (124563338655298) box27739_15_gram7 box27739_15_gram16
private theorem box27739_15_gram6_checked : box27739_15_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_15_gram6_run box27739_15_gram6_left_eq box27739_15_gram6_right_eq box27739_15_gram7_checked box27739_15_gram16_checked

def box27739_15_gram0 : Tree 12 := .split 8 0x3210a052857184714371854121506120 0 7 (93911658186324) box27739_15_gram1 box27739_15_gram6
private theorem box27739_15_gram0_checked : box27739_15_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_15_start = true :=
  Tree.checkToFrom_split_eq box27739_15_gram0_run box27739_15_gram0_left_eq box27739_15_gram0_right_eq box27739_15_gram1_checked box27739_15_gram6_checked

def box27739_15 : CoherenceTree 12 := .box box27739_15_gram0

theorem box27739_15_checked : box27739_15.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box27739_15_gram0)
    box27739_15_start_eq box27739_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
