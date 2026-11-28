module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box01.Bounds

/-! # Gram checks for row 26365 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_1_gram1_run : box26365_1_gram0_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram0_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram0_left

private def box26365_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram0_left 0 0 2 4 (-111230461202243) false).map Grid.toRows)
private def box26365_1_gram1_left : Option (Grid 12) := box26365_1_gram1_leftRows.map Grid.ofRows
private theorem box26365_1_gram1_left_eq : splitChild? row26365Orientation.signs box26365_1_gram0_left 0 0 2 4 (-111230461202243) false = box26365_1_gram1_left := by decide +kernel

private def box26365_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram0_left 0 0 2 4 (-111230461202243) true).map Grid.toRows)
private def box26365_1_gram1_right : Option (Grid 12) := box26365_1_gram1_rightRows.map Grid.ofRows
private theorem box26365_1_gram1_right_eq : splitChild? row26365Orientation.signs box26365_1_gram0_left 0 0 2 4 (-111230461202243) true = box26365_1_gram1_right := by decide +kernel

private def box26365_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram1_left.bind (run row26365Orientation.signs 4 0x7120843232402140))).map Grid.toRows)
private def box26365_1_gram2_run0 : Option (Grid 12) := box26365_1_gram2_run0Rows.map Grid.ofRows
private theorem box26365_1_gram2_run0_eq : (box26365_1_gram1_left.bind (run row26365Orientation.signs 4 0x7120843232402140)) = box26365_1_gram2_run0 := by decide +kernel

private theorem box26365_1_gram2_run : box26365_1_gram1_left.bind (run row26365Orientation.signs 4 0x7120843232402140) = box26365_1_gram2_run0 :=
  box26365_1_gram2_run0_eq

private def box26365_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram2_run0 0 0 2 9 (-157065249771695) false).map Grid.toRows)
private def box26365_1_gram2_left : Option (Grid 12) := box26365_1_gram2_leftRows.map Grid.ofRows
private theorem box26365_1_gram2_left_eq : splitChild? row26365Orientation.signs box26365_1_gram2_run0 0 0 2 9 (-157065249771695) false = box26365_1_gram2_left := by decide +kernel

private def box26365_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram2_run0 0 0 2 9 (-157065249771695) true).map Grid.toRows)
private def box26365_1_gram2_right : Option (Grid 12) := box26365_1_gram2_rightRows.map Grid.ofRows
private theorem box26365_1_gram2_right_eq : splitChild? row26365Orientation.signs box26365_1_gram2_run0 0 0 2 9 (-157065249771695) true = box26365_1_gram2_right := by decide +kernel

private def box26365_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram2_left.bind (run row26365Orientation.signs 13 0xa16565a1a261a186a16565a1a821a16565a1a261a186a821a165))).map Grid.toRows)
private def box26365_1_gram3_run0 : Option (Grid 12) := box26365_1_gram3_run0Rows.map Grid.ofRows
private theorem box26365_1_gram3_run0_eq : (box26365_1_gram2_left.bind (run row26365Orientation.signs 13 0xa16565a1a261a186a16565a1a821a16565a1a261a186a821a165)) = box26365_1_gram3_run0 := by decide +kernel

private theorem box26365_1_gram3_run : box26365_1_gram2_left.bind (run row26365Orientation.signs 13 0xa16565a1a261a186a16565a1a821a16565a1a261a186a821a165) = box26365_1_gram3_run0 :=
  box26365_1_gram3_run0_eq

private def box26365_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram3_run0 0 0 2 4 (-150510800837260) false).map Grid.toRows)
private def box26365_1_gram3_left : Option (Grid 12) := box26365_1_gram3_leftRows.map Grid.ofRows
private theorem box26365_1_gram3_left_eq : splitChild? row26365Orientation.signs box26365_1_gram3_run0 0 0 2 4 (-150510800837260) false = box26365_1_gram3_left := by decide +kernel

private def box26365_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram3_run0 0 0 2 4 (-150510800837260) true).map Grid.toRows)
private def box26365_1_gram3_right : Option (Grid 12) := box26365_1_gram3_rightRows.map Grid.ofRows
private theorem box26365_1_gram3_right_eq : splitChild? row26365Orientation.signs box26365_1_gram3_run0 0 0 2 4 (-150510800837260) true = box26365_1_gram3_right := by decide +kernel

private def box26365_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_1_gram4_run0 : Option (Grid 12) := box26365_1_gram4_run0Rows.map Grid.ofRows
private theorem box26365_1_gram4_run0_eq : (box26365_1_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_1_gram4_run0 := by decide +kernel

private theorem box26365_1_gram4_run : box26365_1_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_1_gram4_run0 :=
  box26365_1_gram4_run0_eq

def box26365_1_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_1_gram4_checked : box26365_1_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram4_run (by decide +kernel)

private def box26365_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram3_right.bind (run row26365Orientation.signs 8 0xa261a186a821a16565a1a261a186a821))).map Grid.toRows)
private def box26365_1_gram5_run0 : Option (Grid 12) := box26365_1_gram5_run0Rows.map Grid.ofRows
private theorem box26365_1_gram5_run0_eq : (box26365_1_gram3_right.bind (run row26365Orientation.signs 8 0xa261a186a821a16565a1a261a186a821)) = box26365_1_gram5_run0 := by decide +kernel

private theorem box26365_1_gram5_run : box26365_1_gram3_right.bind (run row26365Orientation.signs 8 0xa261a186a821a16565a1a261a186a821) = box26365_1_gram5_run0 :=
  box26365_1_gram5_run0_eq

private def box26365_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram5_run0 0 0 2 9 (-180796002362037) false).map Grid.toRows)
private def box26365_1_gram5_left : Option (Grid 12) := box26365_1_gram5_leftRows.map Grid.ofRows
private theorem box26365_1_gram5_left_eq : splitChild? row26365Orientation.signs box26365_1_gram5_run0 0 0 2 9 (-180796002362037) false = box26365_1_gram5_left := by decide +kernel

private def box26365_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram5_run0 0 0 2 9 (-180796002362037) true).map Grid.toRows)
private def box26365_1_gram5_right : Option (Grid 12) := box26365_1_gram5_rightRows.map Grid.ofRows
private theorem box26365_1_gram5_right_eq : splitChild? row26365Orientation.signs box26365_1_gram5_run0 0 0 2 9 (-180796002362037) true = box26365_1_gram5_right := by decide +kernel

private theorem box26365_1_gram6_run : box26365_1_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram5_left

private def box26365_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram5_left 0 0 2 4 (-130870631019752) false).map Grid.toRows)
private def box26365_1_gram6_left : Option (Grid 12) := box26365_1_gram6_leftRows.map Grid.ofRows
private theorem box26365_1_gram6_left_eq : splitChild? row26365Orientation.signs box26365_1_gram5_left 0 0 2 4 (-130870631019752) false = box26365_1_gram6_left := by decide +kernel

private def box26365_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram5_left 0 0 2 4 (-130870631019752) true).map Grid.toRows)
private def box26365_1_gram6_right : Option (Grid 12) := box26365_1_gram6_rightRows.map Grid.ofRows
private theorem box26365_1_gram6_right_eq : splitChild? row26365Orientation.signs box26365_1_gram5_left 0 0 2 4 (-130870631019752) true = box26365_1_gram6_right := by decide +kernel

private def box26365_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram6_left.bind (run row26365Orientation.signs 25 0xa16565a1a261b287a186a16587b265a1b2878761a821a16576427142704265a1a2617120a186749260428432a82132402140))).map Grid.toRows)
private def box26365_1_gram7_run0 : Option (Grid 12) := box26365_1_gram7_run0Rows.map Grid.ofRows
private theorem box26365_1_gram7_run0_eq : (box26365_1_gram6_left.bind (run row26365Orientation.signs 25 0xa16565a1a261b287a186a16587b265a1b2878761a821a16576427142704265a1a2617120a186749260428432a82132402140)) = box26365_1_gram7_run0 := by decide +kernel

private theorem box26365_1_gram7_run : box26365_1_gram6_left.bind (run row26365Orientation.signs 25 0xa16565a1a261b287a186a16587b265a1b2878761a821a16576427142704265a1a2617120a186749260428432a82132402140) = box26365_1_gram7_run0 :=
  box26365_1_gram7_run0_eq

private def box26365_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram7_run0 0 0 2 9 (-192661378657208) false).map Grid.toRows)
private def box26365_1_gram7_left : Option (Grid 12) := box26365_1_gram7_leftRows.map Grid.ofRows
private theorem box26365_1_gram7_left_eq : splitChild? row26365Orientation.signs box26365_1_gram7_run0 0 0 2 9 (-192661378657208) false = box26365_1_gram7_left := by decide +kernel

private def box26365_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram7_run0 0 0 2 9 (-192661378657208) true).map Grid.toRows)
private def box26365_1_gram7_right : Option (Grid 12) := box26365_1_gram7_rightRows.map Grid.ofRows
private theorem box26365_1_gram7_right_eq : splitChild? row26365Orientation.signs box26365_1_gram7_run0 0 0 2 9 (-192661378657208) true = box26365_1_gram7_right := by decide +kernel

private def box26365_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram7_left.bind (run row26365Orientation.signs 32 0xb294b274b964b693b683b483b392b382b972b472b6a1b281826163216340b287b1a6a186b1a561942194b5328761a82191409130a2746074529376927492b3829072916290629642))).map Grid.toRows)
private def box26365_1_gram8_run0 : Option (Grid 12) := box26365_1_gram8_run0Rows.map Grid.ofRows
private theorem box26365_1_gram8_run0_eq : (box26365_1_gram7_left.bind (run row26365Orientation.signs 32 0xb294b274b964b693b683b483b392b382b972b472b6a1b281826163216340b287b1a6a186b1a561942194b5328761a82191409130a2746074529376927492b3829072916290629642)) = box26365_1_gram8_run0 := by decide +kernel

private def box26365_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram8_run0.bind (run row26365Orientation.signs 4 0xb294b274b964b693))).map Grid.toRows)
private def box26365_1_gram8_run32 : Option (Grid 12) := box26365_1_gram8_run32Rows.map Grid.ofRows
private theorem box26365_1_gram8_run32_eq : (box26365_1_gram8_run0.bind (run row26365Orientation.signs 4 0xb294b274b964b693)) = box26365_1_gram8_run32 := by decide +kernel

private theorem box26365_1_gram8_run : box26365_1_gram7_left.bind (run row26365Orientation.signs 36 0xb294b274b964b693b683b483b392b382b972b472b6a1b281826163216340b287b1a6a186b1a561942194b5328761a82191409130a2746074529376927492b3829072916290629642) = box26365_1_gram8_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xb294b274b964b693b683b483b392b382b972b472b6a1b281826163216340b287b1a6a186b1a561942194b5328761a82191409130a2746074529376927492b3829072916290629642 box26365_1_gram8_run0_eq (box26365_1_gram8_run32_eq)

def box26365_1_gram8 : Tree 12 := .close 36 0xb294b274b964b693b683b483b392b382b972b472b6a1b281826163216340b287b1a6a186b1a561942194b5328761a82191409130a2746074529376927492b3829072916290629642
private theorem box26365_1_gram8_checked : box26365_1_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram8_run (by decide +kernel)

private def box26365_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram7_right.bind (run row26365Orientation.signs 32 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287a186b1a5a165719461942194529387b2b382b3527142b53265a18761a821532191409130b287a186a165529387b276927492b382907291629062964265a1a821))).map Grid.toRows)
private def box26365_1_gram9_run0 : Option (Grid 12) := box26365_1_gram9_run0Rows.map Grid.ofRows
private theorem box26365_1_gram9_run0_eq : (box26365_1_gram7_right.bind (run row26365Orientation.signs 32 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287a186b1a5a165719461942194529387b2b382b3527142b53265a18761a821532191409130b287a186a165529387b276927492b382907291629062964265a1a821)) = box26365_1_gram9_run0 := by decide +kernel

private def box26365_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram9_run0.bind (run row26365Orientation.signs 21 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287))).map Grid.toRows)
private def box26365_1_gram9_run32 : Option (Grid 12) := box26365_1_gram9_run32Rows.map Grid.ofRows
private theorem box26365_1_gram9_run32_eq : (box26365_1_gram9_run0.bind (run row26365Orientation.signs 21 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287)) = box26365_1_gram9_run32 := by decide +kernel

private theorem box26365_1_gram9_run : box26365_1_gram7_right.bind (run row26365Orientation.signs 53 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287a186b1a5a165719461942194529387b2b382b3527142b53265a18761a821532191409130b287a186a165529387b276927492b382907291629062964265a1a821) = box26365_1_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 21 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287a186b1a5a165719461942194529387b2b382b3527142b53265a18761a821532191409130b287a186a165529387b276927492b382907291629062964265a1a821 box26365_1_gram9_run0_eq (box26365_1_gram9_run32_eq)

def box26365_1_gram9 : Tree 12 := .close 53 0x21b882b7b297b1a5a165b1a4b483b382b972b3528152b932b53265a1b281528187618261532185bab287a186b1a5a165719461942194529387b2b382b3527142b53265a18761a821532191409130b287a186a165529387b276927492b382907291629062964265a1a821
private theorem box26365_1_gram9_checked : box26365_1_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram9_run (by decide +kernel)

def box26365_1_gram7 : Tree 12 := .split 25 0xa16565a1a261b287a186a16587b265a1b2878761a821a16576427142704265a1a2617120a186749260428432a82132402140 2 9 (-192661378657208) box26365_1_gram8 box26365_1_gram9
private theorem box26365_1_gram7_checked : box26365_1_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram7_run box26365_1_gram7_left_eq box26365_1_gram7_right_eq box26365_1_gram8_checked box26365_1_gram9_checked

private def box26365_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram6_right.bind (run row26365Orientation.signs 4 0x9072714270427492))).map Grid.toRows)
private def box26365_1_gram10_run0 : Option (Grid 12) := box26365_1_gram10_run0Rows.map Grid.ofRows
private theorem box26365_1_gram10_run0_eq : (box26365_1_gram6_right.bind (run row26365Orientation.signs 4 0x9072714270427492)) = box26365_1_gram10_run0 := by decide +kernel

private theorem box26365_1_gram10_run : box26365_1_gram6_right.bind (run row26365Orientation.signs 4 0x9072714270427492) = box26365_1_gram10_run0 :=
  box26365_1_gram10_run0_eq

private def box26365_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram10_run0 0 0 2 9 (-192661378657208) false).map Grid.toRows)
private def box26365_1_gram10_left : Option (Grid 12) := box26365_1_gram10_leftRows.map Grid.ofRows
private theorem box26365_1_gram10_left_eq : splitChild? row26365Orientation.signs box26365_1_gram10_run0 0 0 2 9 (-192661378657208) false = box26365_1_gram10_left := by decide +kernel

private def box26365_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram10_run0 0 0 2 9 (-192661378657208) true).map Grid.toRows)
private def box26365_1_gram10_right : Option (Grid 12) := box26365_1_gram10_rightRows.map Grid.ofRows
private theorem box26365_1_gram10_right_eq : splitChild? row26365Orientation.signs box26365_1_gram10_run0 0 0 2 9 (-192661378657208) true = box26365_1_gram10_right := by decide +kernel

private def box26365_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram10_left.bind (run row26365Orientation.signs 32 0xb072b032b2818261b3213240b287b1a681a6a186b1a5a165b382b082a842b53265a152a18761a2618261324187215321802121407120b287a18661942194876476427142704284609140913060945293749296429042))).map Grid.toRows)
private def box26365_1_gram11_run0 : Option (Grid 12) := box26365_1_gram11_run0Rows.map Grid.ofRows
private theorem box26365_1_gram11_run0_eq : (box26365_1_gram10_left.bind (run row26365Orientation.signs 32 0xb072b032b2818261b3213240b287b1a681a6a186b1a5a165b382b082a842b53265a152a18761a2618261324187215321802121407120b287a18661942194876476427142704284609140913060945293749296429042)) = box26365_1_gram11_run0 := by decide +kernel

private def box26365_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram11_run0.bind (run row26365Orientation.signs 11 0xb072b032b2818261b3213240b287b1a681a6a186b1a5))).map Grid.toRows)
private def box26365_1_gram11_run32 : Option (Grid 12) := box26365_1_gram11_run32Rows.map Grid.ofRows
private theorem box26365_1_gram11_run32_eq : (box26365_1_gram11_run0.bind (run row26365Orientation.signs 11 0xb072b032b2818261b3213240b287b1a681a6a186b1a5)) = box26365_1_gram11_run32 := by decide +kernel

private theorem box26365_1_gram11_run : box26365_1_gram10_left.bind (run row26365Orientation.signs 43 0xb072b032b2818261b3213240b287b1a681a6a186b1a5a165b382b082a842b53265a152a18761a2618261324187215321802121407120b287a18661942194876476427142704284609140913060945293749296429042) = box26365_1_gram11_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xb072b032b2818261b3213240b287b1a681a6a186b1a5a165b382b082a842b53265a152a18761a2618261324187215321802121407120b287a18661942194876476427142704284609140913060945293749296429042 box26365_1_gram11_run0_eq (box26365_1_gram11_run32_eq)

def box26365_1_gram11 : Tree 12 := .close 43 0xb072b032b2818261b3213240b287b1a681a6a186b1a5a165b382b082a842b53265a152a18761a2618261324187215321802121407120b287a18661942194876476427142704284609140913060945293749296429042
private theorem box26365_1_gram11_checked : box26365_1_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram11_run (by decide +kernel)

private def box26365_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram10_right.bind (run row26365Orientation.signs 32 0xb084b074b4838043b392b382b082b972b472b072b2818261806184212140b287b1a6b1a5619421946094b5328761914091307120b28790427042876152937692749290729642))).map Grid.toRows)
private def box26365_1_gram12_run0 : Option (Grid 12) := box26365_1_gram12_run0Rows.map Grid.ofRows
private theorem box26365_1_gram12_run0_eq : (box26365_1_gram10_right.bind (run row26365Orientation.signs 32 0xb084b074b4838043b392b382b082b972b472b072b2818261806184212140b287b1a6b1a5619421946094b5328761914091307120b28790427042876152937692749290729642)) = box26365_1_gram12_run0 := by decide +kernel

private def box26365_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram12_run0.bind (run row26365Orientation.signs 3 0xb084b074b483))).map Grid.toRows)
private def box26365_1_gram12_run32 : Option (Grid 12) := box26365_1_gram12_run32Rows.map Grid.ofRows
private theorem box26365_1_gram12_run32_eq : (box26365_1_gram12_run0.bind (run row26365Orientation.signs 3 0xb084b074b483)) = box26365_1_gram12_run32 := by decide +kernel

private theorem box26365_1_gram12_run : box26365_1_gram10_right.bind (run row26365Orientation.signs 35 0xb084b074b4838043b392b382b082b972b472b072b2818261806184212140b287b1a6b1a5619421946094b5328761914091307120b28790427042876152937692749290729642) = box26365_1_gram12_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0xb084b074b4838043b392b382b082b972b472b072b2818261806184212140b287b1a6b1a5619421946094b5328761914091307120b28790427042876152937692749290729642 box26365_1_gram12_run0_eq (box26365_1_gram12_run32_eq)

def box26365_1_gram12 : Tree 12 := .close 35 0xb084b074b4838043b392b382b082b972b472b072b2818261806184212140b287b1a6b1a5619421946094b5328761914091307120b28790427042876152937692749290729642
private theorem box26365_1_gram12_checked : box26365_1_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram12_run (by decide +kernel)

def box26365_1_gram10 : Tree 12 := .split 4 0x9072714270427492 2 9 (-192661378657208) box26365_1_gram11 box26365_1_gram12
private theorem box26365_1_gram10_checked : box26365_1_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram10_run box26365_1_gram10_left_eq box26365_1_gram10_right_eq box26365_1_gram11_checked box26365_1_gram12_checked

def box26365_1_gram6 : Tree 12 := .split 0 0x0 2 4 (-130870631019752) box26365_1_gram7 box26365_1_gram10
private theorem box26365_1_gram6_checked : box26365_1_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram6_run box26365_1_gram6_left_eq box26365_1_gram6_right_eq box26365_1_gram7_checked box26365_1_gram10_checked

private def box26365_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram5_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_1_gram13_run0 : Option (Grid 12) := box26365_1_gram13_run0Rows.map Grid.ofRows
private theorem box26365_1_gram13_run0_eq : (box26365_1_gram5_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_1_gram13_run0 := by decide +kernel

private theorem box26365_1_gram13_run : box26365_1_gram5_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_1_gram13_run0 :=
  box26365_1_gram13_run0_eq

private def box26365_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram13_run0 0 0 2 4 (-130870631019752) false).map Grid.toRows)
private def box26365_1_gram13_left : Option (Grid 12) := box26365_1_gram13_leftRows.map Grid.ofRows
private theorem box26365_1_gram13_left_eq : splitChild? row26365Orientation.signs box26365_1_gram13_run0 0 0 2 4 (-130870631019752) false = box26365_1_gram13_left := by decide +kernel

private def box26365_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram13_run0 0 0 2 4 (-130870631019752) true).map Grid.toRows)
private def box26365_1_gram13_right : Option (Grid 12) := box26365_1_gram13_rightRows.map Grid.ofRows
private theorem box26365_1_gram13_right_eq : splitChild? row26365Orientation.signs box26365_1_gram13_run0 0 0 2 4 (-130870631019752) true = box26365_1_gram13_right := by decide +kernel

private def box26365_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram13_left.bind (run row26365Orientation.signs 32 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a1865293b3825321b28787b28761a821b2877196a1655293764265a18761a25153219140913071207196a18652937492907296427642714270429132a82132402140))).map Grid.toRows)
private def box26365_1_gram14_run0 : Option (Grid 12) := box26365_1_gram14_run0Rows.map Grid.ofRows
private theorem box26365_1_gram14_run0_eq : (box26365_1_gram13_left.bind (run row26365Orientation.signs 32 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a1865293b3825321b28787b28761a821b2877196a1655293764265a18761a25153219140913071207196a18652937492907296427642714270429132a82132402140)) = box26365_1_gram14_run0 := by decide +kernel

private def box26365_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram14_run0.bind (run row26365Orientation.signs 19 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a186))).map Grid.toRows)
private def box26365_1_gram14_run32 : Option (Grid 12) := box26365_1_gram14_run32Rows.map Grid.ofRows
private theorem box26365_1_gram14_run32_eq : (box26365_1_gram14_run0.bind (run row26365Orientation.signs 19 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a186)) = box26365_1_gram14_run32 := by decide +kernel

private theorem box26365_1_gram14_run : box26365_1_gram13_left.bind (run row26365Orientation.signs 51 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a1865293b3825321b28787b28761a821b2877196a1655293764265a18761a25153219140913071207196a18652937492907296427642714270429132a82132402140) = box26365_1_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 19 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a1865293b3825321b28787b28761a821b2877196a1655293764265a18761a25153219140913071207196a18652937492907296427642714270429132a82132402140 box26365_1_gram14_run0_eq (box26365_1_gram14_run32_eq)

def box26365_1_gram14 : Tree 12 := .close 51 0x82b78253b28152818761532185bab1a552938152b53252818521532185bab28787b2b532a1865293b3825321b28787b28761a821b2877196a1655293764265a18761a25153219140913071207196a18652937492907296427642714270429132a82132402140
private theorem box26365_1_gram14_checked : box26365_1_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram14_run (by decide +kernel)

private def box26365_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram13_right.bind (run row26365Orientation.signs 3 0x714270427492))).map Grid.toRows)
private def box26365_1_gram15_run0 : Option (Grid 12) := box26365_1_gram15_run0Rows.map Grid.ofRows
private theorem box26365_1_gram15_run0_eq : (box26365_1_gram13_right.bind (run row26365Orientation.signs 3 0x714270427492)) = box26365_1_gram15_run0 := by decide +kernel

private theorem box26365_1_gram15_run : box26365_1_gram13_right.bind (run row26365Orientation.signs 3 0x714270427492) = box26365_1_gram15_run0 :=
  box26365_1_gram15_run0_eq

private def box26365_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram15_run0 0 0 2 9 (-168930626066866) false).map Grid.toRows)
private def box26365_1_gram15_left : Option (Grid 12) := box26365_1_gram15_leftRows.map Grid.ofRows
private theorem box26365_1_gram15_left_eq : splitChild? row26365Orientation.signs box26365_1_gram15_run0 0 0 2 9 (-168930626066866) false = box26365_1_gram15_left := by decide +kernel

private def box26365_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram15_run0 0 0 2 9 (-168930626066866) true).map Grid.toRows)
private def box26365_1_gram15_right : Option (Grid 12) := box26365_1_gram15_rightRows.map Grid.ofRows
private theorem box26365_1_gram15_right_eq : splitChild? row26365Orientation.signs box26365_1_gram15_run0 0 0 2 9 (-168930626066866) true = box26365_1_gram15_right := by decide +kernel

private def box26365_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram15_left.bind (run row26365Orientation.signs 32 0xb084b074b4838043b392b382b082b972b472b072b28182618061324184212140b1a6b1a56194219460947042b53291409130b28770929042876152937692749290729642))).map Grid.toRows)
private def box26365_1_gram16_run0 : Option (Grid 12) := box26365_1_gram16_run0Rows.map Grid.ofRows
private theorem box26365_1_gram16_run0_eq : (box26365_1_gram15_left.bind (run row26365Orientation.signs 32 0xb084b074b4838043b392b382b082b972b472b072b28182618061324184212140b1a6b1a56194219460947042b53291409130b28770929042876152937692749290729642)) = box26365_1_gram16_run0 := by decide +kernel

private def box26365_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram16_run0.bind (run row26365Orientation.signs 2 0xb084b074))).map Grid.toRows)
private def box26365_1_gram16_run32 : Option (Grid 12) := box26365_1_gram16_run32Rows.map Grid.ofRows
private theorem box26365_1_gram16_run32_eq : (box26365_1_gram16_run0.bind (run row26365Orientation.signs 2 0xb084b074)) = box26365_1_gram16_run32 := by decide +kernel

private theorem box26365_1_gram16_run : box26365_1_gram15_left.bind (run row26365Orientation.signs 34 0xb084b074b4838043b392b382b082b972b472b072b28182618061324184212140b1a6b1a56194219460947042b53291409130b28770929042876152937692749290729642) = box26365_1_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0xb084b074b4838043b392b382b082b972b472b072b28182618061324184212140b1a6b1a56194219460947042b53291409130b28770929042876152937692749290729642 box26365_1_gram16_run0_eq (box26365_1_gram16_run32_eq)

def box26365_1_gram16 : Tree 12 := .close 34 0xb084b074b4838043b392b382b082b972b472b072b28182618061324184212140b1a6b1a56194219460947042b53291409130b28770929042876152937692749290729642
private theorem box26365_1_gram16_checked : box26365_1_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram16_run (by decide +kernel)

private def box26365_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram15_right.bind (run row26365Orientation.signs 32 0x612021a661a5a195a294a19465936042a951a940934063409140a186a1656194a0946094904265a1a8219140a1866194219490727042a951a0519041a82191409130a2976394a764749290729642))).map Grid.toRows)
private def box26365_1_gram17_run0 : Option (Grid 12) := box26365_1_gram17_run0Rows.map Grid.ofRows
private theorem box26365_1_gram17_run0_eq : (box26365_1_gram15_right.bind (run row26365Orientation.signs 32 0x612021a661a5a195a294a19465936042a951a940934063409140a186a1656194a0946094904265a1a8219140a1866194219490727042a951a0519041a82191409130a2976394a764749290729642)) = box26365_1_gram17_run0 := by decide +kernel

private def box26365_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram17_run0.bind (run row26365Orientation.signs 7 0x612021a661a5a195a294a1946593))).map Grid.toRows)
private def box26365_1_gram17_run32 : Option (Grid 12) := box26365_1_gram17_run32Rows.map Grid.ofRows
private theorem box26365_1_gram17_run32_eq : (box26365_1_gram17_run0.bind (run row26365Orientation.signs 7 0x612021a661a5a195a294a1946593)) = box26365_1_gram17_run32 := by decide +kernel

private theorem box26365_1_gram17_run : box26365_1_gram15_right.bind (run row26365Orientation.signs 39 0x612021a661a5a195a294a19465936042a951a940934063409140a186a1656194a0946094904265a1a8219140a1866194219490727042a951a0519041a82191409130a2976394a764749290729642) = box26365_1_gram17_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0x612021a661a5a195a294a19465936042a951a940934063409140a186a1656194a0946094904265a1a8219140a1866194219490727042a951a0519041a82191409130a2976394a764749290729642 box26365_1_gram17_run0_eq (box26365_1_gram17_run32_eq)

def box26365_1_gram17 : Tree 12 := .close 39 0x612021a661a5a195a294a19465936042a951a940934063409140a186a1656194a0946094904265a1a8219140a1866194219490727042a951a0519041a82191409130a2976394a764749290729642
private theorem box26365_1_gram17_checked : box26365_1_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram15_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram17_run (by decide +kernel)

def box26365_1_gram15 : Tree 12 := .split 3 0x714270427492 2 9 (-168930626066866) box26365_1_gram16 box26365_1_gram17
private theorem box26365_1_gram15_checked : box26365_1_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram13_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram15_run box26365_1_gram15_left_eq box26365_1_gram15_right_eq box26365_1_gram16_checked box26365_1_gram17_checked

def box26365_1_gram13 : Tree 12 := .split 1 0x7492 2 4 (-130870631019752) box26365_1_gram14 box26365_1_gram15
private theorem box26365_1_gram13_checked : box26365_1_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram13_run box26365_1_gram13_left_eq box26365_1_gram13_right_eq box26365_1_gram14_checked box26365_1_gram15_checked

def box26365_1_gram5 : Tree 12 := .split 8 0xa261a186a821a16565a1a261a186a821 2 9 (-180796002362037) box26365_1_gram6 box26365_1_gram13
private theorem box26365_1_gram5_checked : box26365_1_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram5_run box26365_1_gram5_left_eq box26365_1_gram5_right_eq box26365_1_gram6_checked box26365_1_gram13_checked

def box26365_1_gram3 : Tree 12 := .split 13 0xa16565a1a261a186a16565a1a821a16565a1a261a186a821a165 2 4 (-150510800837260) box26365_1_gram4 box26365_1_gram5
private theorem box26365_1_gram3_checked : box26365_1_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram3_run box26365_1_gram3_left_eq box26365_1_gram3_right_eq box26365_1_gram4_checked box26365_1_gram5_checked

private def box26365_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram2_right.bind (run row26365Orientation.signs 1 0xa165))).map Grid.toRows)
private def box26365_1_gram18_run0 : Option (Grid 12) := box26365_1_gram18_run0Rows.map Grid.ofRows
private theorem box26365_1_gram18_run0_eq : (box26365_1_gram2_right.bind (run row26365Orientation.signs 1 0xa165)) = box26365_1_gram18_run0 := by decide +kernel

private theorem box26365_1_gram18_run : box26365_1_gram2_right.bind (run row26365Orientation.signs 1 0xa165) = box26365_1_gram18_run0 :=
  box26365_1_gram18_run0_eq

private def box26365_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram18_run0 0 0 2 4 (-150510800837260) false).map Grid.toRows)
private def box26365_1_gram18_left : Option (Grid 12) := box26365_1_gram18_leftRows.map Grid.ofRows
private theorem box26365_1_gram18_left_eq : splitChild? row26365Orientation.signs box26365_1_gram18_run0 0 0 2 4 (-150510800837260) false = box26365_1_gram18_left := by decide +kernel

private def box26365_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram18_run0 0 0 2 4 (-150510800837260) true).map Grid.toRows)
private def box26365_1_gram18_right : Option (Grid 12) := box26365_1_gram18_rightRows.map Grid.ofRows
private theorem box26365_1_gram18_right_eq : splitChild? row26365Orientation.signs box26365_1_gram18_run0 0 0 2 4 (-150510800837260) true = box26365_1_gram18_right := by decide +kernel

private def box26365_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram18_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_1_gram19_run0 : Option (Grid 12) := box26365_1_gram19_run0Rows.map Grid.ofRows
private theorem box26365_1_gram19_run0_eq : (box26365_1_gram18_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_1_gram19_run0 := by decide +kernel

private theorem box26365_1_gram19_run : box26365_1_gram18_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_1_gram19_run0 :=
  box26365_1_gram19_run0_eq

def box26365_1_gram19 : Tree 12 := .close 1 0x4120
private theorem box26365_1_gram19_checked : box26365_1_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram19_run (by decide +kernel)

private def box26365_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram18_right.bind (run row26365Orientation.signs 5 0xa16565a1a261a186a821))).map Grid.toRows)
private def box26365_1_gram20_run0 : Option (Grid 12) := box26365_1_gram20_run0Rows.map Grid.ofRows
private theorem box26365_1_gram20_run0_eq : (box26365_1_gram18_right.bind (run row26365Orientation.signs 5 0xa16565a1a261a186a821)) = box26365_1_gram20_run0 := by decide +kernel

private theorem box26365_1_gram20_run : box26365_1_gram18_right.bind (run row26365Orientation.signs 5 0xa16565a1a261a186a821) = box26365_1_gram20_run0 :=
  box26365_1_gram20_run0_eq

private def box26365_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram20_run0 0 0 2 9 (-133334497181353) false).map Grid.toRows)
private def box26365_1_gram20_left : Option (Grid 12) := box26365_1_gram20_leftRows.map Grid.ofRows
private theorem box26365_1_gram20_left_eq : splitChild? row26365Orientation.signs box26365_1_gram20_run0 0 0 2 9 (-133334497181353) false = box26365_1_gram20_left := by decide +kernel

private def box26365_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram20_run0 0 0 2 9 (-133334497181353) true).map Grid.toRows)
private def box26365_1_gram20_right : Option (Grid 12) := box26365_1_gram20_rightRows.map Grid.ofRows
private theorem box26365_1_gram20_right_eq : splitChild? row26365Orientation.signs box26365_1_gram20_run0 0 0 2 9 (-133334497181353) true = box26365_1_gram20_right := by decide +kernel

private def box26365_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram20_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a16565a1a951a251a186a821a297a951a251a186a16565a1a8219130a165907265a1a2517096a1869072a82170969072704260945293769274929642))).map Grid.toRows)
private def box26365_1_gram21_run0 : Option (Grid 12) := box26365_1_gram21_run0Rows.map Grid.ofRows
private theorem box26365_1_gram21_run0_eq : (box26365_1_gram20_left.bind (run row26365Orientation.signs 32 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a16565a1a951a251a186a821a297a951a251a186a16565a1a8219130a165907265a1a2517096a1869072a82170969072704260945293769274929642)) = box26365_1_gram21_run0 := by decide +kernel

private def box26365_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram21_run0.bind (run row26365Orientation.signs 24 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951))).map Grid.toRows)
private def box26365_1_gram21_run32 : Option (Grid 12) := box26365_1_gram21_run32Rows.map Grid.ofRows
private theorem box26365_1_gram21_run32_eq : (box26365_1_gram21_run0.bind (run row26365Orientation.signs 24 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951)) = box26365_1_gram21_run32 := by decide +kernel

private theorem box26365_1_gram21_run : box26365_1_gram20_left.bind (run row26365Orientation.signs 56 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a16565a1a951a251a186a821a297a951a251a186a16565a1a8219130a165907265a1a2517096a1869072a82170969072704260945293769274929642) = box26365_1_gram21_run32 :=
  run_from_eq row26365Orientation.signs 32 24 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a16565a1a951a251a186a821a297a951a251a186a16565a1a8219130a165907265a1a2517096a1869072a82170969072704260945293769274929642 box26365_1_gram21_run0_eq (box26365_1_gram21_run32_eq)

private def box26365_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram21_run32 0 0 2 4 (-130870631019752) false).map Grid.toRows)
private def box26365_1_gram21_left : Option (Grid 12) := box26365_1_gram21_leftRows.map Grid.ofRows
private theorem box26365_1_gram21_left_eq : splitChild? row26365Orientation.signs box26365_1_gram21_run32 0 0 2 4 (-130870631019752) false = box26365_1_gram21_left := by decide +kernel

private def box26365_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram21_run32 0 0 2 4 (-130870631019752) true).map Grid.toRows)
private def box26365_1_gram21_right : Option (Grid 12) := box26365_1_gram21_rightRows.map Grid.ofRows
private theorem box26365_1_gram21_right_eq : splitChild? row26365Orientation.signs box26365_1_gram21_run32 0 0 2 4 (-130870631019752) true = box26365_1_gram21_right := by decide +kernel

private def box26365_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram21_left.bind (run row26365Orientation.signs 32 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a82193409140b297a297a186a165b3829072b93265a1a951a2519041a82191409130b297a297a186a16552937092907296427042b93265a1a951a251a82132402140))).map Grid.toRows)
private def box26365_1_gram22_run0 : Option (Grid 12) := box26365_1_gram22_run0Rows.map Grid.ofRows
private theorem box26365_1_gram22_run0_eq : (box26365_1_gram21_left.bind (run row26365Orientation.signs 32 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a82193409140b297a297a186a165b3829072b93265a1a951a2519041a82191409130b297a297a186a16552937092907296427042b93265a1a951a251a82132402140)) = box26365_1_gram22_run0 := by decide +kernel

private def box26365_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram22_run0.bind (run row26365Orientation.signs 15 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a821))).map Grid.toRows)
private def box26365_1_gram22_run32 : Option (Grid 12) := box26365_1_gram22_run32Rows.map Grid.ofRows
private theorem box26365_1_gram22_run32_eq : (box26365_1_gram22_run0.bind (run row26365Orientation.signs 15 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a821)) = box26365_1_gram22_run32 := by decide +kernel

private theorem box26365_1_gram22_run : box26365_1_gram21_left.bind (run row26365Orientation.signs 47 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a82193409140b297a297a186a165b3829072b93265a1a951a2519041a82191409130b297a297a186a16552937092907296427042b93265a1a951a251a82132402140) = box26365_1_gram22_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a82193409140b297a297a186a165b3829072b93265a1a951a2519041a82191409130b297a297a186a16552937092907296427042b93265a1a951a251a82132402140 box26365_1_gram22_run0_eq (box26365_1_gram22_run32_eq)

def box26365_1_gram22 : Tree 12 := .close 47 0x852185ba21b8b29782a6b1a5a1955293a962b932b53252a1a951a251a82193409140b297a297a186a165b3829072b93265a1a951a2519041a82191409130b297a297a186a16552937092907296427042b93265a1a951a251a82132402140
private theorem box26365_1_gram22_checked : box26365_1_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram22_run (by decide +kernel)

private def box26365_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram21_right.bind (run row26365Orientation.signs 3 0x709660929642))).map Grid.toRows)
private def box26365_1_gram23_run0 : Option (Grid 12) := box26365_1_gram23_run0Rows.map Grid.ofRows
private theorem box26365_1_gram23_run0_eq : (box26365_1_gram21_right.bind (run row26365Orientation.signs 3 0x709660929642)) = box26365_1_gram23_run0 := by decide +kernel

private theorem box26365_1_gram23_run : box26365_1_gram21_right.bind (run row26365Orientation.signs 3 0x709660929642) = box26365_1_gram23_run0 :=
  box26365_1_gram23_run0_eq

private def box26365_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram23_run0 0 0 2 9 (-145199873476524) false).map Grid.toRows)
private def box26365_1_gram23_left : Option (Grid 12) := box26365_1_gram23_leftRows.map Grid.ofRows
private theorem box26365_1_gram23_left_eq : splitChild? row26365Orientation.signs box26365_1_gram23_run0 0 0 2 9 (-145199873476524) false = box26365_1_gram23_left := by decide +kernel

private def box26365_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram23_run0 0 0 2 9 (-145199873476524) true).map Grid.toRows)
private def box26365_1_gram23_right : Option (Grid 12) := box26365_1_gram23_rightRows.map Grid.ofRows
private theorem box26365_1_gram23_right_eq : splitChild? row26365Orientation.signs box26365_1_gram23_run0 0 0 2 9 (-145199873476524) true = box26365_1_gram23_right := by decide +kernel

private def box26365_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram23_left.bind (run row26365Orientation.signs 6 0x942090429072709660929642))).map Grid.toRows)
private def box26365_1_gram24_run0 : Option (Grid 12) := box26365_1_gram24_run0Rows.map Grid.ofRows
private theorem box26365_1_gram24_run0_eq : (box26365_1_gram23_left.bind (run row26365Orientation.signs 6 0x942090429072709660929642)) = box26365_1_gram24_run0 := by decide +kernel

private theorem box26365_1_gram24_run : box26365_1_gram23_left.bind (run row26365Orientation.signs 6 0x942090429072709660929642) = box26365_1_gram24_run0 :=
  box26365_1_gram24_run0_eq

def box26365_1_gram24 : Tree 12 := .close 6 0x942090429072709660929642
private theorem box26365_1_gram24_checked : box26365_1_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram24_run (by decide +kernel)

private def box26365_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram23_right.bind (run row26365Orientation.signs 6 0x907270427420749270929072))).map Grid.toRows)
private def box26365_1_gram25_run0 : Option (Grid 12) := box26365_1_gram25_run0Rows.map Grid.ofRows
private theorem box26365_1_gram25_run0_eq : (box26365_1_gram23_right.bind (run row26365Orientation.signs 6 0x907270427420749270929072)) = box26365_1_gram25_run0 := by decide +kernel

private theorem box26365_1_gram25_run : box26365_1_gram23_right.bind (run row26365Orientation.signs 6 0x907270427420749270929072) = box26365_1_gram25_run0 :=
  box26365_1_gram25_run0_eq

def box26365_1_gram25 : Tree 12 := .close 6 0x907270427420749270929072
private theorem box26365_1_gram25_checked : box26365_1_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram25_run (by decide +kernel)

def box26365_1_gram23 : Tree 12 := .split 3 0x709660929642 2 9 (-145199873476524) box26365_1_gram24 box26365_1_gram25
private theorem box26365_1_gram23_checked : box26365_1_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram21_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram23_run box26365_1_gram23_left_eq box26365_1_gram23_right_eq box26365_1_gram24_checked box26365_1_gram25_checked

def box26365_1_gram21 : Tree 12 := .split 56 0xa297a186a16565a1a951a251a821a186a16565a1a251a821a297a186a16565a1a951a251a821a297a186a16565a1a951a821a297a16565a1a951a251a186a821a297a951a251a186a16565a1a8219130a165907265a1a2517096a1869072a82170969072704260945293769274929642 2 4 (-130870631019752) box26365_1_gram22 box26365_1_gram23
private theorem box26365_1_gram21_checked : box26365_1_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram21_run box26365_1_gram21_left_eq box26365_1_gram21_right_eq box26365_1_gram22_checked box26365_1_gram23_checked

private def box26365_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram20_right.bind (run row26365Orientation.signs 32 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165b0729072b93265a1a251a0513290b297a186529370929072b9329041a82132909130b287709690728761a2517196709671945293769274926092964290429132))).map Grid.toRows)
private def box26365_1_gram26_run0 : Option (Grid 12) := box26365_1_gram26_run0Rows.map Grid.ofRows
private theorem box26365_1_gram26_run0_eq : (box26365_1_gram20_right.bind (run row26365Orientation.signs 32 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165b0729072b93265a1a251a0513290b297a186529370929072b9329041a82132909130b287709690728761a2517196709671945293769274926092964290429132)) = box26365_1_gram26_run0 := by decide +kernel

private def box26365_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram26_run0.bind (run row26365Orientation.signs 27 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165))).map Grid.toRows)
private def box26365_1_gram26_run32 : Option (Grid 12) := box26365_1_gram26_run32Rows.map Grid.ofRows
private theorem box26365_1_gram26_run32_eq : (box26365_1_gram26_run0.bind (run row26365Orientation.signs 27 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165)) = box26365_1_gram26_run32 := by decide +kernel

private theorem box26365_1_gram26_run : box26365_1_gram20_right.bind (run row26365Orientation.signs 59 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165b0729072b93265a1a251a0513290b297a186529370929072b9329041a82132909130b287709690728761a2517196709671945293769274926092964290429132) = box26365_1_gram26_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165b0729072b93265a1a251a0513290b297a186529370929072b9329041a82132909130b287709690728761a2517196709671945293769274926092964290429132 box26365_1_gram26_run0_eq (box26365_1_gram26_run32_eq)

def box26365_1_gram26 : Tree 12 := .close 59 0xb972b932b281b130321021b8b297b1a5b1a4b0a4a094b483b392b382b932b532a951b297a186b382b932a821329093409140b297a165b0729072b93265a1a251a0513290b297a186529370929072b9329041a82132909130b287709690728761a2517196709671945293769274926092964290429132
private theorem box26365_1_gram26_checked : box26365_1_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram26_run (by decide +kernel)

def box26365_1_gram20 : Tree 12 := .split 5 0xa16565a1a261a186a821 2 9 (-133334497181353) box26365_1_gram21 box26365_1_gram26
private theorem box26365_1_gram20_checked : box26365_1_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram20_run box26365_1_gram20_left_eq box26365_1_gram20_right_eq box26365_1_gram21_checked box26365_1_gram26_checked

def box26365_1_gram18 : Tree 12 := .split 1 0xa165 2 4 (-150510800837260) box26365_1_gram19 box26365_1_gram20
private theorem box26365_1_gram18_checked : box26365_1_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram18_run box26365_1_gram18_left_eq box26365_1_gram18_right_eq box26365_1_gram19_checked box26365_1_gram20_checked

def box26365_1_gram2 : Tree 12 := .split 4 0x7120843232402140 2 9 (-157065249771695) box26365_1_gram3 box26365_1_gram18
private theorem box26365_1_gram2_checked : box26365_1_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram2_run box26365_1_gram2_left_eq box26365_1_gram2_right_eq box26365_1_gram3_checked box26365_1_gram18_checked

private def box26365_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462))).map Grid.toRows)
private def box26365_1_gram27_run0 : Option (Grid 12) := box26365_1_gram27_run0Rows.map Grid.ofRows
private theorem box26365_1_gram27_run0_eq : (box26365_1_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462)) = box26365_1_gram27_run0 := by decide +kernel

private theorem box26365_1_gram27_run : box26365_1_gram1_right.bind (run row26365Orientation.signs 3 0x328080438462) = box26365_1_gram27_run0 :=
  box26365_1_gram27_run0_eq

private def box26365_1_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_run0 0 0 2 9 (-157065249771695) false).map Grid.toRows)
private def box26365_1_gram27_left : Option (Grid 12) := box26365_1_gram27_leftRows.map Grid.ofRows
private theorem box26365_1_gram27_left_eq : splitChild? row26365Orientation.signs box26365_1_gram27_run0 0 0 2 9 (-157065249771695) false = box26365_1_gram27_left := by decide +kernel

private def box26365_1_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_run0 0 0 2 9 (-157065249771695) true).map Grid.toRows)
private def box26365_1_gram27_right : Option (Grid 12) := box26365_1_gram27_rightRows.map Grid.ofRows
private theorem box26365_1_gram27_right_eq : splitChild? row26365Orientation.signs box26365_1_gram27_run0 0 0 2 9 (-157065249771695) true = box26365_1_gram27_right := by decide +kernel

private theorem box26365_1_gram28_run : box26365_1_gram27_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram27_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram27_left

private def box26365_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_left 0 0 2 4 (-65357015975149) false).map Grid.toRows)
private def box26365_1_gram28_left : Option (Grid 12) := box26365_1_gram28_leftRows.map Grid.ofRows
private theorem box26365_1_gram28_left_eq : splitChild? row26365Orientation.signs box26365_1_gram27_left 0 0 2 4 (-65357015975149) false = box26365_1_gram28_left := by decide +kernel

private def box26365_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_left 0 0 2 4 (-65357015975149) true).map Grid.toRows)
private def box26365_1_gram28_right : Option (Grid 12) := box26365_1_gram28_rightRows.map Grid.ofRows
private theorem box26365_1_gram28_right_eq : splitChild? row26365Orientation.signs box26365_1_gram27_left 0 0 2 4 (-65357015975149) true = box26365_1_gram28_right := by decide +kernel

private theorem box26365_1_gram29_run : box26365_1_gram28_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram28_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram28_left

private def box26365_1_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram28_left 0 0 2 9 (-180796002362037) false).map Grid.toRows)
private def box26365_1_gram29_left : Option (Grid 12) := box26365_1_gram29_leftRows.map Grid.ofRows
private theorem box26365_1_gram29_left_eq : splitChild? row26365Orientation.signs box26365_1_gram28_left 0 0 2 9 (-180796002362037) false = box26365_1_gram29_left := by decide +kernel

private def box26365_1_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram28_left 0 0 2 9 (-180796002362037) true).map Grid.toRows)
private def box26365_1_gram29_right : Option (Grid 12) := box26365_1_gram29_rightRows.map Grid.ofRows
private theorem box26365_1_gram29_right_eq : splitChild? row26365Orientation.signs box26365_1_gram28_left 0 0 2 9 (-180796002362037) true = box26365_1_gram29_right := by decide +kernel

private theorem box26365_1_gram30_run : box26365_1_gram29_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram29_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram29_left

private def box26365_1_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram29_left 0 0 2 4 (-88293738588696) false).map Grid.toRows)
private def box26365_1_gram30_left : Option (Grid 12) := box26365_1_gram30_leftRows.map Grid.ofRows
private theorem box26365_1_gram30_left_eq : splitChild? row26365Orientation.signs box26365_1_gram29_left 0 0 2 4 (-88293738588696) false = box26365_1_gram30_left := by decide +kernel

private def box26365_1_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram29_left 0 0 2 4 (-88293738588696) true).map Grid.toRows)
private def box26365_1_gram30_right : Option (Grid 12) := box26365_1_gram30_rightRows.map Grid.ofRows
private theorem box26365_1_gram30_right_eq : splitChild? row26365Orientation.signs box26365_1_gram29_left 0 0 2 4 (-88293738588696) true = box26365_1_gram30_right := by decide +kernel

private def box26365_1_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram30_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b542813265a152a1a2615421b48021808240324081408420b287b1a6a1865293b48387b2b682b382b0828042546152613261a82121806340824084206120a16580646042846060748742764270427492))).map Grid.toRows)
private def box26365_1_gram31_run0 : Option (Grid 12) := box26365_1_gram31_run0Rows.map Grid.ofRows
private theorem box26365_1_gram31_run0_eq : (box26365_1_gram30_left.bind (run row26365Orientation.signs 32 0xb1a5a165b182b542813265a152a1a2615421b48021808240324081408420b287b1a6a1865293b48387b2b682b382b0828042546152613261a82121806340824084206120a16580646042846060748742764270427492)) = box26365_1_gram31_run0 := by decide +kernel

private def box26365_1_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram31_run0.bind (run row26365Orientation.signs 11 0xb1a5a165b182b542813265a152a1a2615421b4802180))).map Grid.toRows)
private def box26365_1_gram31_run32 : Option (Grid 12) := box26365_1_gram31_run32Rows.map Grid.ofRows
private theorem box26365_1_gram31_run32_eq : (box26365_1_gram31_run0.bind (run row26365Orientation.signs 11 0xb1a5a165b182b542813265a152a1a2615421b4802180)) = box26365_1_gram31_run32 := by decide +kernel

private theorem box26365_1_gram31_run : box26365_1_gram30_left.bind (run row26365Orientation.signs 43 0xb1a5a165b182b542813265a152a1a2615421b48021808240324081408420b287b1a6a1865293b48387b2b682b382b0828042546152613261a82121806340824084206120a16580646042846060748742764270427492) = box26365_1_gram31_run32 :=
  run_from_eq row26365Orientation.signs 32 11 0xb1a5a165b182b542813265a152a1a2615421b48021808240324081408420b287b1a6a1865293b48387b2b682b382b0828042546152613261a82121806340824084206120a16580646042846060748742764270427492 box26365_1_gram31_run0_eq (box26365_1_gram31_run32_eq)

def box26365_1_gram31 : Tree 12 := .close 43 0xb1a5a165b182b542813265a152a1a2615421b48021808240324081408420b287b1a6a1865293b48387b2b682b382b0828042546152613261a82121806340824084206120a16580646042846060748742764270427492
private theorem box26365_1_gram31_checked : box26365_1_gram31.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram30_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram31_run (by decide +kernel)

private def box26365_1_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram30_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_1_gram32_run0 : Option (Grid 12) := box26365_1_gram32_run0Rows.map Grid.ofRows
private theorem box26365_1_gram32_run0_eq : (box26365_1_gram30_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_1_gram32_run0 := by decide +kernel

private theorem box26365_1_gram32_run : box26365_1_gram30_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_1_gram32_run0 :=
  box26365_1_gram32_run0_eq

def box26365_1_gram32 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_1_gram32_checked : box26365_1_gram32.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram30_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram32_run (by decide +kernel)

def box26365_1_gram30 : Tree 12 := .split 0 0x0 2 4 (-88293738588696) box26365_1_gram31 box26365_1_gram32
private theorem box26365_1_gram30_checked : box26365_1_gram30.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram29_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram30_run box26365_1_gram30_left_eq box26365_1_gram30_right_eq box26365_1_gram31_checked box26365_1_gram32_checked

private def box26365_1_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram29_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_1_gram33_run0 : Option (Grid 12) := box26365_1_gram33_run0Rows.map Grid.ofRows
private theorem box26365_1_gram33_run0_eq : (box26365_1_gram29_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_1_gram33_run0 := by decide +kernel

private theorem box26365_1_gram33_run : box26365_1_gram29_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_1_gram33_run0 :=
  box26365_1_gram33_run0_eq

private def box26365_1_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram33_run0 0 0 2 4 (-88293738588696) false).map Grid.toRows)
private def box26365_1_gram33_left : Option (Grid 12) := box26365_1_gram33_leftRows.map Grid.ofRows
private theorem box26365_1_gram33_left_eq : splitChild? row26365Orientation.signs box26365_1_gram33_run0 0 0 2 4 (-88293738588696) false = box26365_1_gram33_left := by decide +kernel

private def box26365_1_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram33_run0 0 0 2 4 (-88293738588696) true).map Grid.toRows)
private def box26365_1_gram33_right : Option (Grid 12) := box26365_1_gram33_rightRows.map Grid.ofRows
private theorem box26365_1_gram33_right_eq : splitChild? row26365Orientation.signs box26365_1_gram33_run0 0 0 2 4 (-88293738588696) true = box26365_1_gram33_right := by decide +kernel

private def box26365_1_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram33_left.bind (run row26365Orientation.signs 32 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821872187902180a260984093406340824091407140842071206120a186a16561942194a06480649062a84260429041846091409130607490729642764270423240))).map Grid.toRows)
private def box26365_1_gram34_run0 : Option (Grid 12) := box26365_1_gram34_run0Rows.map Grid.ofRows
private theorem box26365_1_gram34_run0_eq : (box26365_1_gram33_left.bind (run row26365Orientation.signs 32 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821872187902180a260984093406340824091407140842071206120a186a16561942194a06480649062a84260429041846091409130607490729642764270423240)) = box26365_1_gram34_run0 := by decide +kernel

private def box26365_1_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram34_run0.bind (run row26365Orientation.signs 22 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821))).map Grid.toRows)
private def box26365_1_gram34_run32 : Option (Grid 12) := box26365_1_gram34_run32Rows.map Grid.ofRows
private theorem box26365_1_gram34_run32_eq : (box26365_1_gram34_run0.bind (run row26365Orientation.signs 22 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821)) = box26365_1_gram34_run32 := by decide +kernel

private theorem box26365_1_gram34_run : box26365_1_gram33_left.bind (run row26365Orientation.signs 54 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821872187902180a260984093406340824091407140842071206120a186a16561942194a06480649062a84260429041846091409130607490729642764270423240) = box26365_1_gram34_run32 :=
  run_from_eq row26365Orientation.signs 32 22 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821872187902180a260984093406340824091407140842071206120a186a16561942194a06480649062a84260429041846091409130607490729642764270423240 box26365_1_gram34_run0_eq (box26365_1_gram34_run32_eq)

def box26365_1_gram34 : Tree 12 := .close 54 0x85b2b582b532853252a1a2618521218082403240814084203210b287a186a1955293b38280423261a951a821872187902180a260984093406340824091407140842071206120a186a16561942194a06480649062a84260429041846091409130607490729642764270423240
private theorem box26365_1_gram34_checked : box26365_1_gram34.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram33_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram34_run (by decide +kernel)

private def box26365_1_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram33_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_1_gram35_run0 : Option (Grid 12) := box26365_1_gram35_run0Rows.map Grid.ofRows
private theorem box26365_1_gram35_run0_eq : (box26365_1_gram33_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_1_gram35_run0 := by decide +kernel

private theorem box26365_1_gram35_run : box26365_1_gram33_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_1_gram35_run0 :=
  box26365_1_gram35_run0_eq

def box26365_1_gram35 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_1_gram35_checked : box26365_1_gram35.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram33_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram35_run (by decide +kernel)

def box26365_1_gram33 : Tree 12 := .split 1 0x7492 2 4 (-88293738588696) box26365_1_gram34 box26365_1_gram35
private theorem box26365_1_gram33_checked : box26365_1_gram33.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram29_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram33_run box26365_1_gram33_left_eq box26365_1_gram33_right_eq box26365_1_gram34_checked box26365_1_gram35_checked

def box26365_1_gram29 : Tree 12 := .split 0 0x0 2 9 (-180796002362037) box26365_1_gram30 box26365_1_gram33
private theorem box26365_1_gram29_checked : box26365_1_gram29.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram28_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram29_run box26365_1_gram29_left_eq box26365_1_gram29_right_eq box26365_1_gram30_checked box26365_1_gram33_checked

private def box26365_1_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram28_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_1_gram36_run0 : Option (Grid 12) := box26365_1_gram36_run0Rows.map Grid.ofRows
private theorem box26365_1_gram36_run0_eq : (box26365_1_gram28_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_1_gram36_run0 := by decide +kernel

private theorem box26365_1_gram36_run : box26365_1_gram28_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_1_gram36_run0 :=
  box26365_1_gram36_run0_eq

def box26365_1_gram36 : Tree 12 := .close 3 0x846284323240
private theorem box26365_1_gram36_checked : box26365_1_gram36.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram36_run (by decide +kernel)

def box26365_1_gram28 : Tree 12 := .split 0 0x0 2 4 (-65357015975149) box26365_1_gram29 box26365_1_gram36
private theorem box26365_1_gram28_checked : box26365_1_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram27_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram28_run box26365_1_gram28_left_eq box26365_1_gram28_right_eq box26365_1_gram29_checked box26365_1_gram36_checked

private theorem box26365_1_gram37_run : box26365_1_gram27_right.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram27_right :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram27_right

private def box26365_1_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_right 0 0 2 4 (-65357015975149) false).map Grid.toRows)
private def box26365_1_gram37_left : Option (Grid 12) := box26365_1_gram37_leftRows.map Grid.ofRows
private theorem box26365_1_gram37_left_eq : splitChild? row26365Orientation.signs box26365_1_gram27_right 0 0 2 4 (-65357015975149) false = box26365_1_gram37_left := by decide +kernel

private def box26365_1_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram27_right 0 0 2 4 (-65357015975149) true).map Grid.toRows)
private def box26365_1_gram37_right : Option (Grid 12) := box26365_1_gram37_rightRows.map Grid.ofRows
private theorem box26365_1_gram37_right_eq : splitChild? row26365Orientation.signs box26365_1_gram27_right 0 0 2 4 (-65357015975149) true = box26365_1_gram37_right := by decide +kernel

private theorem box26365_1_gram38_run : box26365_1_gram37_left.bind (run row26365Orientation.signs 0 0x0) = box26365_1_gram37_left :=
  run_from_zero row26365Orientation.signs 0 box26365_1_gram37_left

private def box26365_1_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram37_left 0 0 2 9 (-133334497181353) false).map Grid.toRows)
private def box26365_1_gram38_left : Option (Grid 12) := box26365_1_gram38_leftRows.map Grid.ofRows
private theorem box26365_1_gram38_left_eq : splitChild? row26365Orientation.signs box26365_1_gram37_left 0 0 2 9 (-133334497181353) false = box26365_1_gram38_left := by decide +kernel

private def box26365_1_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram37_left 0 0 2 9 (-133334497181353) true).map Grid.toRows)
private def box26365_1_gram38_right : Option (Grid 12) := box26365_1_gram38_rightRows.map Grid.ofRows
private theorem box26365_1_gram38_right_eq : splitChild? row26365Orientation.signs box26365_1_gram37_left 0 0 2 9 (-133334497181353) true = box26365_1_gram38_right := by decide +kernel

private def box26365_1_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram38_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_1_gram39_run0 : Option (Grid 12) := box26365_1_gram39_run0Rows.map Grid.ofRows
private theorem box26365_1_gram39_run0_eq : (box26365_1_gram38_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_1_gram39_run0 := by decide +kernel

private theorem box26365_1_gram39_run : box26365_1_gram38_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_1_gram39_run0 :=
  box26365_1_gram39_run0_eq

private def box26365_1_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram39_run0 0 0 2 4 (-88293738588696) false).map Grid.toRows)
private def box26365_1_gram39_left : Option (Grid 12) := box26365_1_gram39_leftRows.map Grid.ofRows
private theorem box26365_1_gram39_left_eq : splitChild? row26365Orientation.signs box26365_1_gram39_run0 0 0 2 4 (-88293738588696) false = box26365_1_gram39_left := by decide +kernel

private def box26365_1_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_1_gram39_run0 0 0 2 4 (-88293738588696) true).map Grid.toRows)
private def box26365_1_gram39_right : Option (Grid 12) := box26365_1_gram39_rightRows.map Grid.ofRows
private theorem box26365_1_gram39_right_eq : splitChild? row26365Orientation.signs box26365_1_gram39_run0 0 0 2 4 (-88293738588696) true = box26365_1_gram39_right := by decide +kernel

private def box26365_1_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram39_left.bind (run row26365Orientation.signs 8 0x62406097709260929072964276427042))).map Grid.toRows)
private def box26365_1_gram40_run0 : Option (Grid 12) := box26365_1_gram40_run0Rows.map Grid.ofRows
private theorem box26365_1_gram40_run0_eq : (box26365_1_gram39_left.bind (run row26365Orientation.signs 8 0x62406097709260929072964276427042)) = box26365_1_gram40_run0 := by decide +kernel

private theorem box26365_1_gram40_run : box26365_1_gram39_left.bind (run row26365Orientation.signs 8 0x62406097709260929072964276427042) = box26365_1_gram40_run0 :=
  box26365_1_gram40_run0_eq

def box26365_1_gram40 : Tree 12 := .close 8 0x62406097709260929072964276427042
private theorem box26365_1_gram40_checked : box26365_1_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram39_left = true :=
  Tree.checkToFrom_close_eq box26365_1_gram40_run (by decide +kernel)

private def box26365_1_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram39_right.bind (run row26365Orientation.signs 7 0x7064769274926092907296427042))).map Grid.toRows)
private def box26365_1_gram41_run0 : Option (Grid 12) := box26365_1_gram41_run0Rows.map Grid.ofRows
private theorem box26365_1_gram41_run0_eq : (box26365_1_gram39_right.bind (run row26365Orientation.signs 7 0x7064769274926092907296427042)) = box26365_1_gram41_run0 := by decide +kernel

private theorem box26365_1_gram41_run : box26365_1_gram39_right.bind (run row26365Orientation.signs 7 0x7064769274926092907296427042) = box26365_1_gram41_run0 :=
  box26365_1_gram41_run0_eq

def box26365_1_gram41 : Tree 12 := .close 7 0x7064769274926092907296427042
private theorem box26365_1_gram41_checked : box26365_1_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram39_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram41_run (by decide +kernel)

def box26365_1_gram39 : Tree 12 := .split 1 0x7492 2 4 (-88293738588696) box26365_1_gram40 box26365_1_gram41
private theorem box26365_1_gram39_checked : box26365_1_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram38_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram39_run box26365_1_gram39_left_eq box26365_1_gram39_right_eq box26365_1_gram40_checked box26365_1_gram41_checked

private def box26365_1_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram38_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042))).map Grid.toRows)
private def box26365_1_gram42_run0 : Option (Grid 12) := box26365_1_gram42_run0Rows.map Grid.ofRows
private theorem box26365_1_gram42_run0_eq : (box26365_1_gram38_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042)) = box26365_1_gram42_run0 := by decide +kernel

private theorem box26365_1_gram42_run : box26365_1_gram38_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042) = box26365_1_gram42_run0 :=
  box26365_1_gram42_run0_eq

def box26365_1_gram42 : Tree 12 := .close 7 0x9072706476927492609296429042
private theorem box26365_1_gram42_checked : box26365_1_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram38_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram42_run (by decide +kernel)

def box26365_1_gram38 : Tree 12 := .split 0 0x0 2 9 (-133334497181353) box26365_1_gram39 box26365_1_gram42
private theorem box26365_1_gram38_checked : box26365_1_gram38.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram37_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram38_run box26365_1_gram38_left_eq box26365_1_gram38_right_eq box26365_1_gram39_checked box26365_1_gram42_checked

private def box26365_1_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_1_gram37_right.bind (run row26365Orientation.signs 3 0x846284323240))).map Grid.toRows)
private def box26365_1_gram43_run0 : Option (Grid 12) := box26365_1_gram43_run0Rows.map Grid.ofRows
private theorem box26365_1_gram43_run0_eq : (box26365_1_gram37_right.bind (run row26365Orientation.signs 3 0x846284323240)) = box26365_1_gram43_run0 := by decide +kernel

private theorem box26365_1_gram43_run : box26365_1_gram37_right.bind (run row26365Orientation.signs 3 0x846284323240) = box26365_1_gram43_run0 :=
  box26365_1_gram43_run0_eq

def box26365_1_gram43 : Tree 12 := .close 3 0x846284323240
private theorem box26365_1_gram43_checked : box26365_1_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram37_right = true :=
  Tree.checkToFrom_close_eq box26365_1_gram43_run (by decide +kernel)

def box26365_1_gram37 : Tree 12 := .split 0 0x0 2 4 (-65357015975149) box26365_1_gram38 box26365_1_gram43
private theorem box26365_1_gram37_checked : box26365_1_gram37.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram27_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram37_run box26365_1_gram37_left_eq box26365_1_gram37_right_eq box26365_1_gram38_checked box26365_1_gram43_checked

def box26365_1_gram27 : Tree 12 := .split 3 0x328080438462 2 9 (-157065249771695) box26365_1_gram28 box26365_1_gram37
private theorem box26365_1_gram27_checked : box26365_1_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_1_gram27_run box26365_1_gram27_left_eq box26365_1_gram27_right_eq box26365_1_gram28_checked box26365_1_gram37_checked

def box26365_1_gram1 : Tree 12 := .split 0 0x0 2 4 (-111230461202243) box26365_1_gram2 box26365_1_gram27
theorem box26365_1_gram1_checked : box26365_1_gram1.checkToFrom row26365Orientation.signs (fun _ => false) box26365_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box26365_1_gram1_run box26365_1_gram1_left_eq box26365_1_gram1_right_eq box26365_1_gram2_checked box26365_1_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
