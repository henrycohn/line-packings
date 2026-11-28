module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box02.Bounds

/-! # Gram checks for row 26365 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26365_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram1_left.bind (run row26365Orientation.signs 3 0x843232402140))).map Grid.toRows)
private def box26365_2_gram2_run0 : Option (Grid 12) := box26365_2_gram2_run0Rows.map Grid.ofRows
private theorem box26365_2_gram2_run0_eq : (box26365_2_gram1_left.bind (run row26365Orientation.signs 3 0x843232402140)) = box26365_2_gram2_run0 := by decide +kernel

private theorem box26365_2_gram2_run : box26365_2_gram1_left.bind (run row26365Orientation.signs 3 0x843232402140) = box26365_2_gram2_run0 :=
  box26365_2_gram2_run0_eq

private def box26365_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram2_run0 0 0 2 9 (-157610525625456) false).map Grid.toRows)
private def box26365_2_gram2_left : Option (Grid 12) := box26365_2_gram2_leftRows.map Grid.ofRows
private theorem box26365_2_gram2_left_eq : splitChild? row26365Orientation.signs box26365_2_gram2_run0 0 0 2 9 (-157610525625456) false = box26365_2_gram2_left := by decide +kernel

private def box26365_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram2_run0 0 0 2 9 (-157610525625456) true).map Grid.toRows)
private def box26365_2_gram2_right : Option (Grid 12) := box26365_2_gram2_rightRows.map Grid.ofRows
private theorem box26365_2_gram2_right_eq : splitChild? row26365Orientation.signs box26365_2_gram2_run0 0 0 2 9 (-157610525625456) true = box26365_2_gram2_right := by decide +kernel

private def box26365_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram2_left.bind (run row26365Orientation.signs 6 0xa16565a1a261a186a821a165))).map Grid.toRows)
private def box26365_2_gram3_run0 : Option (Grid 12) := box26365_2_gram3_run0Rows.map Grid.ofRows
private theorem box26365_2_gram3_run0_eq : (box26365_2_gram2_left.bind (run row26365Orientation.signs 6 0xa16565a1a261a186a821a165)) = box26365_2_gram3_run0 := by decide +kernel

private theorem box26365_2_gram3_run : box26365_2_gram2_left.bind (run row26365Orientation.signs 6 0xa16565a1a261a186a821a165) = box26365_2_gram3_run0 :=
  box26365_2_gram3_run0_eq

private def box26365_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram3_run0 0 0 2 4 (-149500925058967) false).map Grid.toRows)
private def box26365_2_gram3_left : Option (Grid 12) := box26365_2_gram3_leftRows.map Grid.ofRows
private theorem box26365_2_gram3_left_eq : splitChild? row26365Orientation.signs box26365_2_gram3_run0 0 0 2 4 (-149500925058967) false = box26365_2_gram3_left := by decide +kernel

private def box26365_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram3_run0 0 0 2 4 (-149500925058967) true).map Grid.toRows)
private def box26365_2_gram3_right : Option (Grid 12) := box26365_2_gram3_rightRows.map Grid.ofRows
private theorem box26365_2_gram3_right_eq : splitChild? row26365Orientation.signs box26365_2_gram3_run0 0 0 2 4 (-149500925058967) true = box26365_2_gram3_right := by decide +kernel

private def box26365_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram3_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_2_gram4_run0 : Option (Grid 12) := box26365_2_gram4_run0Rows.map Grid.ofRows
private theorem box26365_2_gram4_run0_eq : (box26365_2_gram3_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_2_gram4_run0 := by decide +kernel

private theorem box26365_2_gram4_run : box26365_2_gram3_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_2_gram4_run0 :=
  box26365_2_gram4_run0_eq

def box26365_2_gram4 : Tree 12 := .close 1 0x4120
private theorem box26365_2_gram4_checked : box26365_2_gram4.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram4_run (by decide +kernel)

private def box26365_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram3_right.bind (run row26365Orientation.signs 19 0xa261a186a821a16565a1a186a821a261a186a821a16565a1a261a16565a1a186a16565a1a821))).map Grid.toRows)
private def box26365_2_gram5_run0 : Option (Grid 12) := box26365_2_gram5_run0Rows.map Grid.ofRows
private theorem box26365_2_gram5_run0_eq : (box26365_2_gram3_right.bind (run row26365Orientation.signs 19 0xa261a186a821a16565a1a186a821a261a186a821a16565a1a261a16565a1a186a16565a1a821)) = box26365_2_gram5_run0 := by decide +kernel

private theorem box26365_2_gram5_run : box26365_2_gram3_right.bind (run row26365Orientation.signs 19 0xa261a186a821a16565a1a186a821a261a186a821a16565a1a261a16565a1a186a16565a1a821) = box26365_2_gram5_run0 :=
  box26365_2_gram5_run0_eq

private def box26365_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram5_run0 0 0 2 9 (-181253358242384) false).map Grid.toRows)
private def box26365_2_gram5_left : Option (Grid 12) := box26365_2_gram5_leftRows.map Grid.ofRows
private theorem box26365_2_gram5_left_eq : splitChild? row26365Orientation.signs box26365_2_gram5_run0 0 0 2 9 (-181253358242384) false = box26365_2_gram5_left := by decide +kernel

private def box26365_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram5_run0 0 0 2 9 (-181253358242384) true).map Grid.toRows)
private def box26365_2_gram5_right : Option (Grid 12) := box26365_2_gram5_rightRows.map Grid.ofRows
private theorem box26365_2_gram5_right_eq : splitChild? row26365Orientation.signs box26365_2_gram5_run0 0 0 2 9 (-181253358242384) true = box26365_2_gram5_right := by decide +kernel

private theorem box26365_2_gram6_run : box26365_2_gram5_left.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram5_left :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram5_left

private def box26365_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram5_left 0 0 2 4 (-130209461590651) false).map Grid.toRows)
private def box26365_2_gram6_left : Option (Grid 12) := box26365_2_gram6_leftRows.map Grid.ofRows
private theorem box26365_2_gram6_left_eq : splitChild? row26365Orientation.signs box26365_2_gram5_left 0 0 2 4 (-130209461590651) false = box26365_2_gram6_left := by decide +kernel

private def box26365_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram5_left 0 0 2 4 (-130209461590651) true).map Grid.toRows)
private def box26365_2_gram6_right : Option (Grid 12) := box26365_2_gram6_rightRows.map Grid.ofRows
private theorem box26365_2_gram6_right_eq : splitChild? row26365Orientation.signs box26365_2_gram5_left 0 0 2 4 (-130209461590651) true = box26365_2_gram6_right := by decide +kernel

private def box26365_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram6_left.bind (run row26365Orientation.signs 15 0xa16587b265a1b287a1868761a82176427142704271207492604232402140))).map Grid.toRows)
private def box26365_2_gram7_run0 : Option (Grid 12) := box26365_2_gram7_run0Rows.map Grid.ofRows
private theorem box26365_2_gram7_run0_eq : (box26365_2_gram6_left.bind (run row26365Orientation.signs 15 0xa16587b265a1b287a1868761a82176427142704271207492604232402140)) = box26365_2_gram7_run0 := by decide +kernel

private theorem box26365_2_gram7_run : box26365_2_gram6_left.bind (run row26365Orientation.signs 15 0xa16587b265a1b287a1868761a82176427142704271207492604232402140) = box26365_2_gram7_run0 :=
  box26365_2_gram7_run0_eq

private def box26365_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram7_run0 0 0 2 9 (-193074774550848) false).map Grid.toRows)
private def box26365_2_gram7_left : Option (Grid 12) := box26365_2_gram7_leftRows.map Grid.ofRows
private theorem box26365_2_gram7_left_eq : splitChild? row26365Orientation.signs box26365_2_gram7_run0 0 0 2 9 (-193074774550848) false = box26365_2_gram7_left := by decide +kernel

private def box26365_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram7_run0 0 0 2 9 (-193074774550848) true).map Grid.toRows)
private def box26365_2_gram7_right : Option (Grid 12) := box26365_2_gram7_rightRows.map Grid.ofRows
private theorem box26365_2_gram7_right_eq : splitChild? row26365Orientation.signs box26365_2_gram7_run0 0 0 2 9 (-193074774550848) true = box26365_2_gram7_right := by decide +kernel

private def box26365_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram7_left.bind (run row26365Orientation.signs 20 0x82b7b28187618261b1a6a186b1a56194219476427142b53291409130529374929072916290629642))).map Grid.toRows)
private def box26365_2_gram8_run0 : Option (Grid 12) := box26365_2_gram8_run0Rows.map Grid.ofRows
private theorem box26365_2_gram8_run0_eq : (box26365_2_gram7_left.bind (run row26365Orientation.signs 20 0x82b7b28187618261b1a6a186b1a56194219476427142b53291409130529374929072916290629642)) = box26365_2_gram8_run0 := by decide +kernel

private theorem box26365_2_gram8_run : box26365_2_gram7_left.bind (run row26365Orientation.signs 20 0x82b7b28187618261b1a6a186b1a56194219476427142b53291409130529374929072916290629642) = box26365_2_gram8_run0 :=
  box26365_2_gram8_run0_eq

def box26365_2_gram8 : Tree 12 := .close 20 0x82b7b28187618261b1a6a186b1a56194219476427142b53291409130529374929072916290629642
private theorem box26365_2_gram8_checked : box26365_2_gram8.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram7_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram8_run (by decide +kernel)

private def box26365_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram7_right.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321b287b1a6a186b1a5a1657194619421945293b3527142b53265a18761a261a821532191409130a186a165a274529376927492907291629062964265a1a261a821))).map Grid.toRows)
private def box26365_2_gram9_run0 : Option (Grid 12) := box26365_2_gram9_run0Rows.map Grid.ofRows
private theorem box26365_2_gram9_run0_eq : (box26365_2_gram7_right.bind (run row26365Orientation.signs 32 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321b287b1a6a186b1a5a1657194619421945293b3527142b53265a18761a261a821532191409130a186a165a274529376927492907291629062964265a1a261a821)) = box26365_2_gram9_run0 := by decide +kernel

private def box26365_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram9_run0.bind (run row26365Orientation.signs 28 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321))).map Grid.toRows)
private def box26365_2_gram9_run32 : Option (Grid 12) := box26365_2_gram9_run32Rows.map Grid.ofRows
private theorem box26365_2_gram9_run32_eq : (box26365_2_gram9_run0.bind (run row26365Orientation.signs 28 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321)) = box26365_2_gram9_run32 := by decide +kernel

private theorem box26365_2_gram9_run : box26365_2_gram7_right.bind (run row26365Orientation.signs 60 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321b287b1a6a186b1a5a1657194619421945293b3527142b53265a18761a261a821532191409130a186a165a274529376927492907291629062964265a1a261a821) = box26365_2_gram9_run32 :=
  run_from_eq row26365Orientation.signs 32 28 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321b287b1a6a186b1a5a1657194619421945293b3527142b53265a18761a261a821532191409130a186a165a274529376927492907291629062964265a1a261a821 box26365_2_gram9_run0_eq (box26365_2_gram9_run32_eq)

def box26365_2_gram9 : Tree 12 := .close 60 0xb392b382b972b932b28182b7b297b1a5b972b932b532b281b287b1a6a186b1a5a165529387b2b382b352b53265a1b28187618261a8215321b287b1a6a186b1a5a1657194619421945293b3527142b53265a18761a261a821532191409130a186a165a274529376927492907291629062964265a1a261a821
private theorem box26365_2_gram9_checked : box26365_2_gram9.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram7_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram9_run (by decide +kernel)

def box26365_2_gram7 : Tree 12 := .split 15 0xa16587b265a1b287a1868761a82176427142704271207492604232402140 2 9 (-193074774550848) box26365_2_gram8 box26365_2_gram9
private theorem box26365_2_gram7_checked : box26365_2_gram7.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram7_run box26365_2_gram7_left_eq box26365_2_gram7_right_eq box26365_2_gram8_checked box26365_2_gram9_checked

private def box26365_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram6_right.bind (run row26365Orientation.signs 15 0x87b2b28787b2b28787b2b28787b26340b287607487427642704274926042))).map Grid.toRows)
private def box26365_2_gram10_run0 : Option (Grid 12) := box26365_2_gram10_run0Rows.map Grid.ofRows
private theorem box26365_2_gram10_run0_eq : (box26365_2_gram6_right.bind (run row26365Orientation.signs 15 0x87b2b28787b2b28787b2b28787b26340b287607487427642704274926042)) = box26365_2_gram10_run0 := by decide +kernel

private theorem box26365_2_gram10_run : box26365_2_gram6_right.bind (run row26365Orientation.signs 15 0x87b2b28787b2b28787b2b28787b26340b287607487427642704274926042) = box26365_2_gram10_run0 :=
  box26365_2_gram10_run0_eq

private def box26365_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram10_run0 0 0 2 9 (-193074774550848) false).map Grid.toRows)
private def box26365_2_gram10_left : Option (Grid 12) := box26365_2_gram10_leftRows.map Grid.ofRows
private theorem box26365_2_gram10_left_eq : splitChild? row26365Orientation.signs box26365_2_gram10_run0 0 0 2 9 (-193074774550848) false = box26365_2_gram10_left := by decide +kernel

private def box26365_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram10_run0 0 0 2 9 (-193074774550848) true).map Grid.toRows)
private def box26365_2_gram10_right : Option (Grid 12) := box26365_2_gram10_rightRows.map Grid.ofRows
private theorem box26365_2_gram10_right_eq : splitChild? row26365Orientation.signs box26365_2_gram10_run0 0 0 2 9 (-193074774550848) true = box26365_2_gram10_right := by decide +kernel

private def box26365_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram10_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2906260428761a261a82163409140714091307120b287a186a16560746593b07290627642714290427042a8216340a165a2746074659352937692749290729642))).map Grid.toRows)
private def box26365_2_gram11_run0 : Option (Grid 12) := box26365_2_gram11_run0Rows.map Grid.ofRows
private theorem box26365_2_gram11_run0_eq : (box26365_2_gram10_left.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2906260428761a261a82163409140714091307120b287a186a16560746593b07290627642714290427042a8216340a165a2746074659352937692749290729642)) = box26365_2_gram11_run0 := by decide +kernel

private def box26365_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram11_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2))).map Grid.toRows)
private def box26365_2_gram11_run32 : Option (Grid 12) := box26365_2_gram11_run32Rows.map Grid.ofRows
private theorem box26365_2_gram11_run32_eq : (box26365_2_gram11_run0.bind (run row26365Orientation.signs 32 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2)) = box26365_2_gram11_run32 := by decide +kernel

private def box26365_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram11_run32.bind (run row26365Orientation.signs 10 0xb043b392b382b082b972b472b072b28182613241))).map Grid.toRows)
private def box26365_2_gram11_run64 : Option (Grid 12) := box26365_2_gram11_run64Rows.map Grid.ofRows
private theorem box26365_2_gram11_run64_eq : (box26365_2_gram11_run32.bind (run row26365Orientation.signs 10 0xb043b392b382b082b972b472b072b28182613241)) = box26365_2_gram11_run64 := by decide +kernel

private theorem box26365_2_gram11_run : box26365_2_gram10_left.bind (run row26365Orientation.signs 74 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2906260428761a261a82163409140714091307120b287a186a16560746593b07290627642714290427042a8216340a165a2746074659352937692749290729642) = box26365_2_gram11_run64 :=
  run_from_eq row26365Orientation.signs 32 42 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2906260428761a261a82163409140714091307120b287a186a16560746593b07290627642714290427042a8216340a165a2746074659352937692749290729642 box26365_2_gram11_run0_eq (run_from_eq row26365Orientation.signs 32 10 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2 box26365_2_gram11_run32_eq (box26365_2_gram11_run64_eq))

def box26365_2_gram11 : Tree 12 := .close 74 0xb043b392b382b082b972b472b072b28182613241b9802140b287b1a681a6b1a5a16521949864b483804387b2b382b082b53265a18761826132618061a82184606340914082b7b287a186a16561942194659387b2906260428761a261a82163409140714091307120b287a186a16560746593b07290627642714290427042a8216340a165a2746074659352937692749290729642
private theorem box26365_2_gram11_checked : box26365_2_gram11.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram11_run (by decide +kernel)

private def box26365_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram10_right.bind (run row26365Orientation.signs 32 0xb072b032b281b3213240b1a6a186b1a5b382b082a842b53252a1a26182618061324153212140b287a186619421946094876191409130712071429042704252937692749290729642))).map Grid.toRows)
private def box26365_2_gram12_run0 : Option (Grid 12) := box26365_2_gram12_run0Rows.map Grid.ofRows
private theorem box26365_2_gram12_run0_eq : (box26365_2_gram10_right.bind (run row26365Orientation.signs 32 0xb072b032b281b3213240b1a6a186b1a5b382b082a842b53252a1a26182618061324153212140b287a186619421946094876191409130712071429042704252937692749290729642)) = box26365_2_gram12_run0 := by decide +kernel

private def box26365_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram12_run0.bind (run row26365Orientation.signs 4 0xb072b032b281b321))).map Grid.toRows)
private def box26365_2_gram12_run32 : Option (Grid 12) := box26365_2_gram12_run32Rows.map Grid.ofRows
private theorem box26365_2_gram12_run32_eq : (box26365_2_gram12_run0.bind (run row26365Orientation.signs 4 0xb072b032b281b321)) = box26365_2_gram12_run32 := by decide +kernel

private theorem box26365_2_gram12_run : box26365_2_gram10_right.bind (run row26365Orientation.signs 36 0xb072b032b281b3213240b1a6a186b1a5b382b082a842b53252a1a26182618061324153212140b287a186619421946094876191409130712071429042704252937692749290729642) = box26365_2_gram12_run32 :=
  run_from_eq row26365Orientation.signs 32 4 0xb072b032b281b3213240b1a6a186b1a5b382b082a842b53252a1a26182618061324153212140b287a186619421946094876191409130712071429042704252937692749290729642 box26365_2_gram12_run0_eq (box26365_2_gram12_run32_eq)

def box26365_2_gram12 : Tree 12 := .close 36 0xb072b032b281b3213240b1a6a186b1a5b382b082a842b53252a1a26182618061324153212140b287a186619421946094876191409130712071429042704252937692749290729642
private theorem box26365_2_gram12_checked : box26365_2_gram12.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram12_run (by decide +kernel)

def box26365_2_gram10 : Tree 12 := .split 15 0x87b2b28787b2b28787b2b28787b26340b287607487427642704274926042 2 9 (-193074774550848) box26365_2_gram11 box26365_2_gram12
private theorem box26365_2_gram10_checked : box26365_2_gram10.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram10_run box26365_2_gram10_left_eq box26365_2_gram10_right_eq box26365_2_gram11_checked box26365_2_gram12_checked

def box26365_2_gram6 : Tree 12 := .split 0 0x0 2 4 (-130209461590651) box26365_2_gram7 box26365_2_gram10
private theorem box26365_2_gram6_checked : box26365_2_gram6.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram6_run box26365_2_gram6_left_eq box26365_2_gram6_right_eq box26365_2_gram7_checked box26365_2_gram10_checked

private def box26365_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram5_right.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_2_gram13_run0 : Option (Grid 12) := box26365_2_gram13_run0Rows.map Grid.ofRows
private theorem box26365_2_gram13_run0_eq : (box26365_2_gram5_right.bind (run row26365Orientation.signs 1 0x7492)) = box26365_2_gram13_run0 := by decide +kernel

private theorem box26365_2_gram13_run : box26365_2_gram5_right.bind (run row26365Orientation.signs 1 0x7492) = box26365_2_gram13_run0 :=
  box26365_2_gram13_run0_eq

private def box26365_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram13_run0 0 0 2 4 (-130209461590651) false).map Grid.toRows)
private def box26365_2_gram13_left : Option (Grid 12) := box26365_2_gram13_leftRows.map Grid.ofRows
private theorem box26365_2_gram13_left_eq : splitChild? row26365Orientation.signs box26365_2_gram13_run0 0 0 2 4 (-130209461590651) false = box26365_2_gram13_left := by decide +kernel

private def box26365_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram13_run0 0 0 2 4 (-130209461590651) true).map Grid.toRows)
private def box26365_2_gram13_right : Option (Grid 12) := box26365_2_gram13_rightRows.map Grid.ofRows
private theorem box26365_2_gram13_right_eq : splitChild? row26365Orientation.signs box26365_2_gram13_run0 0 0 2 4 (-130209461590651) true = box26365_2_gram13_right := by decide +kernel

private def box26365_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram13_left.bind (run row26365Orientation.signs 32 0x5321b287a186a165529387b265a18761a251a82153219140b2877196a1655293764265a18761a25190415321913071207196a186529374929072964276427142704284329132a82132402140))).map Grid.toRows)
private def box26365_2_gram14_run0 : Option (Grid 12) := box26365_2_gram14_run0Rows.map Grid.ofRows
private theorem box26365_2_gram14_run0_eq : (box26365_2_gram13_left.bind (run row26365Orientation.signs 32 0x5321b287a186a165529387b265a18761a251a82153219140b2877196a1655293764265a18761a25190415321913071207196a186529374929072964276427142704284329132a82132402140)) = box26365_2_gram14_run0 := by decide +kernel

private def box26365_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram14_run0.bind (run row26365Orientation.signs 6 0x5321b287a186a165529387b2))).map Grid.toRows)
private def box26365_2_gram14_run32 : Option (Grid 12) := box26365_2_gram14_run32Rows.map Grid.ofRows
private theorem box26365_2_gram14_run32_eq : (box26365_2_gram14_run0.bind (run row26365Orientation.signs 6 0x5321b287a186a165529387b2)) = box26365_2_gram14_run32 := by decide +kernel

private theorem box26365_2_gram14_run : box26365_2_gram13_left.bind (run row26365Orientation.signs 38 0x5321b287a186a165529387b265a18761a251a82153219140b2877196a1655293764265a18761a25190415321913071207196a186529374929072964276427142704284329132a82132402140) = box26365_2_gram14_run32 :=
  run_from_eq row26365Orientation.signs 32 6 0x5321b287a186a165529387b265a18761a251a82153219140b2877196a1655293764265a18761a25190415321913071207196a186529374929072964276427142704284329132a82132402140 box26365_2_gram14_run0_eq (box26365_2_gram14_run32_eq)

private def box26365_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram14_run32 0 0 2 9 (-169431941933920) false).map Grid.toRows)
private def box26365_2_gram14_left : Option (Grid 12) := box26365_2_gram14_leftRows.map Grid.ofRows
private theorem box26365_2_gram14_left_eq : splitChild? row26365Orientation.signs box26365_2_gram14_run32 0 0 2 9 (-169431941933920) false = box26365_2_gram14_left := by decide +kernel

private def box26365_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram14_run32 0 0 2 9 (-169431941933920) true).map Grid.toRows)
private def box26365_2_gram14_right : Option (Grid 12) := box26365_2_gram14_rightRows.map Grid.ofRows
private theorem box26365_2_gram14_right_eq : splitChild? row26365Orientation.signs box26365_2_gram14_run32 0 0 2 9 (-169431941933920) true = box26365_2_gram14_right := by decide +kernel

private def box26365_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram14_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186b1a563528152b53252818761a8218521532185bab2877196a186219452937142b5328761a251a821532191407196a165639421945293769274929072964265a1))).map Grid.toRows)
private def box26365_2_gram15_run0 : Option (Grid 12) := box26365_2_gram15_run0Rows.map Grid.ofRows
private theorem box26365_2_gram15_run0_eq : (box26365_2_gram14_left.bind (run row26365Orientation.signs 32 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186b1a563528152b53252818761a8218521532185bab2877196a186219452937142b5328761a251a821532191407196a165639421945293769274929072964265a1)) = box26365_2_gram15_run0 := by decide +kernel

private def box26365_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram15_run0.bind (run row26365Orientation.signs 17 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186))).map Grid.toRows)
private def box26365_2_gram15_run32 : Option (Grid 12) := box26365_2_gram15_run32Rows.map Grid.ofRows
private theorem box26365_2_gram15_run32_eq : (box26365_2_gram15_run0.bind (run row26365Orientation.signs 17 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186)) = box26365_2_gram15_run32 := by decide +kernel

private theorem box26365_2_gram15_run : box26365_2_gram14_left.bind (run row26365Orientation.signs 49 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186b1a563528152b53252818761a8218521532185bab2877196a186219452937142b5328761a251a821532191407196a165639421945293769274929072964265a1) = box26365_2_gram15_run32 :=
  run_from_eq row26365Orientation.signs 32 17 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186b1a563528152b53252818761a8218521532185bab2877196a186219452937142b5328761a251a821532191407196a165639421945293769274929072964265a1 box26365_2_gram15_run0_eq (box26365_2_gram15_run32_eq)

def box26365_2_gram15 : Tree 12 := .close 49 0xb186b1a5a165b1a4b674b683b583b483b392b382b972b472b6a165a1b281b287a186b1a563528152b53252818761a8218521532185bab2877196a186219452937142b5328761a251a821532191407196a165639421945293769274929072964265a1
private theorem box26365_2_gram15_checked : box26365_2_gram15.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram15_run (by decide +kernel)

private def box26365_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram14_right.bind (run row26365Orientation.signs 32 0x82b7b28552938253b5825382b532528187618521532185bab28782a6719621945293b5328761a251a82153219140a2977196a186a165529376929072a742964265a1a251a821))).map Grid.toRows)
private def box26365_2_gram16_run0 : Option (Grid 12) := box26365_2_gram16_run0Rows.map Grid.ofRows
private theorem box26365_2_gram16_run0_eq : (box26365_2_gram14_right.bind (run row26365Orientation.signs 32 0x82b7b28552938253b5825382b532528187618521532185bab28782a6719621945293b5328761a251a82153219140a2977196a186a165529376929072a742964265a1a251a821)) = box26365_2_gram16_run0 := by decide +kernel

private def box26365_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram16_run0.bind (run row26365Orientation.signs 3 0x82b7b2855293))).map Grid.toRows)
private def box26365_2_gram16_run32 : Option (Grid 12) := box26365_2_gram16_run32Rows.map Grid.ofRows
private theorem box26365_2_gram16_run32_eq : (box26365_2_gram16_run0.bind (run row26365Orientation.signs 3 0x82b7b2855293)) = box26365_2_gram16_run32 := by decide +kernel

private theorem box26365_2_gram16_run : box26365_2_gram14_right.bind (run row26365Orientation.signs 35 0x82b7b28552938253b5825382b532528187618521532185bab28782a6719621945293b5328761a251a82153219140a2977196a186a165529376929072a742964265a1a251a821) = box26365_2_gram16_run32 :=
  run_from_eq row26365Orientation.signs 32 3 0x82b7b28552938253b5825382b532528187618521532185bab28782a6719621945293b5328761a251a82153219140a2977196a186a165529376929072a742964265a1a251a821 box26365_2_gram16_run0_eq (box26365_2_gram16_run32_eq)

def box26365_2_gram16 : Tree 12 := .close 35 0x82b7b28552938253b5825382b532528187618521532185bab28782a6719621945293b5328761a251a82153219140a2977196a186a165529376929072a742964265a1a251a821
private theorem box26365_2_gram16_checked : box26365_2_gram16.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram16_run (by decide +kernel)

def box26365_2_gram14 : Tree 12 := .split 38 0x5321b287a186a165529387b265a18761a251a82153219140b2877196a1655293764265a18761a25190415321913071207196a186529374929072964276427142704284329132a82132402140 2 9 (-169431941933920) box26365_2_gram15 box26365_2_gram16
private theorem box26365_2_gram14_checked : box26365_2_gram14.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram14_run box26365_2_gram14_left_eq box26365_2_gram14_right_eq box26365_2_gram15_checked box26365_2_gram16_checked

private def box26365_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram13_right.bind (run row26365Orientation.signs 2 0x70427492))).map Grid.toRows)
private def box26365_2_gram17_run0 : Option (Grid 12) := box26365_2_gram17_run0Rows.map Grid.ofRows
private theorem box26365_2_gram17_run0_eq : (box26365_2_gram13_right.bind (run row26365Orientation.signs 2 0x70427492)) = box26365_2_gram17_run0 := by decide +kernel

private theorem box26365_2_gram17_run : box26365_2_gram13_right.bind (run row26365Orientation.signs 2 0x70427492) = box26365_2_gram17_run0 :=
  box26365_2_gram17_run0_eq

private def box26365_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram17_run0 0 0 2 9 (-169431941933920) false).map Grid.toRows)
private def box26365_2_gram17_left : Option (Grid 12) := box26365_2_gram17_leftRows.map Grid.ofRows
private theorem box26365_2_gram17_left_eq : splitChild? row26365Orientation.signs box26365_2_gram17_run0 0 0 2 9 (-169431941933920) false = box26365_2_gram17_left := by decide +kernel

private def box26365_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram17_run0 0 0 2 9 (-169431941933920) true).map Grid.toRows)
private def box26365_2_gram17_right : Option (Grid 12) := box26365_2_gram17_rightRows.map Grid.ofRows
private theorem box26365_2_gram17_right_eq : splitChild? row26365Orientation.signs box26365_2_gram17_run0 0 0 2 9 (-169431941933920) true = box26365_2_gram17_right := by decide +kernel

private def box26365_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram17_left.bind (run row26365Orientation.signs 22 0xa195a962a162a261a951a2512140a186619421945293a8219340914021949042914091309072704274929642))).map Grid.toRows)
private def box26365_2_gram18_run0 : Option (Grid 12) := box26365_2_gram18_run0Rows.map Grid.ofRows
private theorem box26365_2_gram18_run0_eq : (box26365_2_gram17_left.bind (run row26365Orientation.signs 22 0xa195a962a162a261a951a2512140a186619421945293a8219340914021949042914091309072704274929642)) = box26365_2_gram18_run0 := by decide +kernel

private theorem box26365_2_gram18_run : box26365_2_gram17_left.bind (run row26365Orientation.signs 22 0xa195a962a162a261a951a2512140a186619421945293a8219340914021949042914091309072704274929642) = box26365_2_gram18_run0 :=
  box26365_2_gram18_run0_eq

def box26365_2_gram18 : Tree 12 := .close 22 0xa195a962a162a261a951a2512140a186619421945293a8219340914021949042914091309072704274929642
private theorem box26365_2_gram18_checked : box26365_2_gram18.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram18_run (by decide +kernel)

private def box26365_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram17_right.bind (run row26365Orientation.signs 32 0xa15252a1a2612140a186a195619421945293a951a821329093409140a297a186a16561942194a742904265a1a2619140a18661949072704291409130749290729642))).map Grid.toRows)
private def box26365_2_gram19_run0 : Option (Grid 12) := box26365_2_gram19_run0Rows.map Grid.ofRows
private theorem box26365_2_gram19_run0_eq : (box26365_2_gram17_right.bind (run row26365Orientation.signs 32 0xa15252a1a2612140a186a195619421945293a951a821329093409140a297a186a16561942194a742904265a1a2619140a18661949072704291409130749290729642)) = box26365_2_gram19_run0 := by decide +kernel

private def box26365_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram19_run0.bind (run row26365Orientation.signs 1 0xa152))).map Grid.toRows)
private def box26365_2_gram19_run32 : Option (Grid 12) := box26365_2_gram19_run32Rows.map Grid.ofRows
private theorem box26365_2_gram19_run32_eq : (box26365_2_gram19_run0.bind (run row26365Orientation.signs 1 0xa152)) = box26365_2_gram19_run32 := by decide +kernel

private theorem box26365_2_gram19_run : box26365_2_gram17_right.bind (run row26365Orientation.signs 33 0xa15252a1a2612140a186a195619421945293a951a821329093409140a297a186a16561942194a742904265a1a2619140a18661949072704291409130749290729642) = box26365_2_gram19_run32 :=
  run_from_eq row26365Orientation.signs 32 1 0xa15252a1a2612140a186a195619421945293a951a821329093409140a297a186a16561942194a742904265a1a2619140a18661949072704291409130749290729642 box26365_2_gram19_run0_eq (box26365_2_gram19_run32_eq)

def box26365_2_gram19 : Tree 12 := .close 33 0xa15252a1a2612140a186a195619421945293a951a821329093409140a297a186a16561942194a742904265a1a2619140a18661949072704291409130749290729642
private theorem box26365_2_gram19_checked : box26365_2_gram19.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram19_run (by decide +kernel)

def box26365_2_gram17 : Tree 12 := .split 2 0x70427492 2 9 (-169431941933920) box26365_2_gram18 box26365_2_gram19
private theorem box26365_2_gram17_checked : box26365_2_gram17.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram17_run box26365_2_gram17_left_eq box26365_2_gram17_right_eq box26365_2_gram18_checked box26365_2_gram19_checked

def box26365_2_gram13 : Tree 12 := .split 1 0x7492 2 4 (-130209461590651) box26365_2_gram14 box26365_2_gram17
private theorem box26365_2_gram13_checked : box26365_2_gram13.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram13_run box26365_2_gram13_left_eq box26365_2_gram13_right_eq box26365_2_gram14_checked box26365_2_gram17_checked

def box26365_2_gram5 : Tree 12 := .split 19 0xa261a186a821a16565a1a186a821a261a186a821a16565a1a261a16565a1a186a16565a1a821 2 9 (-181253358242384) box26365_2_gram6 box26365_2_gram13
private theorem box26365_2_gram5_checked : box26365_2_gram5.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram5_run box26365_2_gram5_left_eq box26365_2_gram5_right_eq box26365_2_gram6_checked box26365_2_gram13_checked

def box26365_2_gram3 : Tree 12 := .split 6 0xa16565a1a261a186a821a165 2 4 (-149500925058967) box26365_2_gram4 box26365_2_gram5
private theorem box26365_2_gram3_checked : box26365_2_gram3.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram3_run box26365_2_gram3_left_eq box26365_2_gram3_right_eq box26365_2_gram4_checked box26365_2_gram5_checked

private theorem box26365_2_gram20_run : box26365_2_gram2_right.bind (run row26365Orientation.signs 0 0x0) = box26365_2_gram2_right :=
  run_from_zero row26365Orientation.signs 0 box26365_2_gram2_right

private def box26365_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram2_right 0 0 2 4 (-149500925058967) false).map Grid.toRows)
private def box26365_2_gram20_left : Option (Grid 12) := box26365_2_gram20_leftRows.map Grid.ofRows
private theorem box26365_2_gram20_left_eq : splitChild? row26365Orientation.signs box26365_2_gram2_right 0 0 2 4 (-149500925058967) false = box26365_2_gram20_left := by decide +kernel

private def box26365_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram2_right 0 0 2 4 (-149500925058967) true).map Grid.toRows)
private def box26365_2_gram20_right : Option (Grid 12) := box26365_2_gram20_rightRows.map Grid.ofRows
private theorem box26365_2_gram20_right_eq : splitChild? row26365Orientation.signs box26365_2_gram2_right 0 0 2 4 (-149500925058967) true = box26365_2_gram20_right := by decide +kernel

private def box26365_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram20_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_2_gram21_run0 : Option (Grid 12) := box26365_2_gram21_run0Rows.map Grid.ofRows
private theorem box26365_2_gram21_run0_eq : (box26365_2_gram20_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_2_gram21_run0 := by decide +kernel

private theorem box26365_2_gram21_run : box26365_2_gram20_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_2_gram21_run0 :=
  box26365_2_gram21_run0_eq

def box26365_2_gram21 : Tree 12 := .close 1 0x4120
private theorem box26365_2_gram21_checked : box26365_2_gram21.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram21_run (by decide +kernel)

private def box26365_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram20_right.bind (run row26365Orientation.signs 1 0xa165))).map Grid.toRows)
private def box26365_2_gram22_run0 : Option (Grid 12) := box26365_2_gram22_run0Rows.map Grid.ofRows
private theorem box26365_2_gram22_run0_eq : (box26365_2_gram20_right.bind (run row26365Orientation.signs 1 0xa165)) = box26365_2_gram22_run0 := by decide +kernel

private theorem box26365_2_gram22_run : box26365_2_gram20_right.bind (run row26365Orientation.signs 1 0xa165) = box26365_2_gram22_run0 :=
  box26365_2_gram22_run0_eq

private def box26365_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram22_run0 0 0 2 9 (-133967693008528) false).map Grid.toRows)
private def box26365_2_gram22_left : Option (Grid 12) := box26365_2_gram22_leftRows.map Grid.ofRows
private theorem box26365_2_gram22_left_eq : splitChild? row26365Orientation.signs box26365_2_gram22_run0 0 0 2 9 (-133967693008528) false = box26365_2_gram22_left := by decide +kernel

private def box26365_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram22_run0 0 0 2 9 (-133967693008528) true).map Grid.toRows)
private def box26365_2_gram22_right : Option (Grid 12) := box26365_2_gram22_rightRows.map Grid.ofRows
private theorem box26365_2_gram22_right_eq : splitChild? row26365Orientation.signs box26365_2_gram22_run0 0 0 2 9 (-133967693008528) true = box26365_2_gram22_right := by decide +kernel

private def box26365_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram22_left.bind (run row26365Orientation.signs 2 0x52937492))).map Grid.toRows)
private def box26365_2_gram23_run0 : Option (Grid 12) := box26365_2_gram23_run0Rows.map Grid.ofRows
private theorem box26365_2_gram23_run0_eq : (box26365_2_gram22_left.bind (run row26365Orientation.signs 2 0x52937492)) = box26365_2_gram23_run0 := by decide +kernel

private theorem box26365_2_gram23_run : box26365_2_gram22_left.bind (run row26365Orientation.signs 2 0x52937492) = box26365_2_gram23_run0 :=
  box26365_2_gram23_run0_eq

private def box26365_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram23_run0 0 0 2 4 (-130209461590651) false).map Grid.toRows)
private def box26365_2_gram23_left : Option (Grid 12) := box26365_2_gram23_leftRows.map Grid.ofRows
private theorem box26365_2_gram23_left_eq : splitChild? row26365Orientation.signs box26365_2_gram23_run0 0 0 2 4 (-130209461590651) false = box26365_2_gram23_left := by decide +kernel

private def box26365_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram23_run0 0 0 2 4 (-130209461590651) true).map Grid.toRows)
private def box26365_2_gram23_right : Option (Grid 12) := box26365_2_gram23_rightRows.map Grid.ofRows
private theorem box26365_2_gram23_right_eq : splitChild? row26365Orientation.signs box26365_2_gram23_run0 0 0 2 4 (-130209461590651) true = box26365_2_gram23_right := by decide +kernel

private def box26365_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram23_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a25153219140b297a297a186a16552939072b93265a1a951a8219140b297a297a16570927042b93265a1a951a2519130b287a1867492907287427042a82132402140))).map Grid.toRows)
private def box26365_2_gram24_run0 : Option (Grid 12) := box26365_2_gram24_run0Rows.map Grid.ofRows
private theorem box26365_2_gram24_run0_eq : (box26365_2_gram23_left.bind (run row26365Orientation.signs 32 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a25153219140b297a297a186a16552939072b93265a1a951a8219140b297a297a16570927042b93265a1a951a2519130b287a1867492907287427042a82132402140)) = box26365_2_gram24_run0 := by decide +kernel

private def box26365_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram24_run0.bind (run row26365Orientation.signs 18 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a251))).map Grid.toRows)
private def box26365_2_gram24_run32 : Option (Grid 12) := box26365_2_gram24_run32Rows.map Grid.ofRows
private theorem box26365_2_gram24_run32_eq : (box26365_2_gram24_run0.bind (run row26365Orientation.signs 18 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a251)) = box26365_2_gram24_run32 := by decide +kernel

private theorem box26365_2_gram24_run : box26365_2_gram23_left.bind (run row26365Orientation.signs 50 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a25153219140b297a297a186a16552939072b93265a1a951a8219140b297a297a16570927042b93265a1a951a2519130b287a1867492907287427042a82132402140) = box26365_2_gram24_run32 :=
  run_from_eq row26365Orientation.signs 32 18 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a25153219140b297a297a186a16552939072b93265a1a951a8219140b297a297a16570927042b93265a1a951a2519130b287a1867492907287427042a82132402140 box26365_2_gram24_run0_eq (box26365_2_gram24_run32_eq)

def box26365_2_gram24 : Tree 12 := .close 50 0xb392b382b972b932b281b321b1a9b29782a6b1a591a5a165b382b932b53265a1a951a25153219140b297a297a186a16552939072b93265a1a951a8219140b297a297a16570927042b93265a1a951a2519130b287a1867492907287427042a82132402140
private theorem box26365_2_gram24_checked : box26365_2_gram24.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram24_run (by decide +kernel)

private def box26365_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram23_right.bind (run row26365Orientation.signs 28 0xa297a16565a1a951a251a186a821a297a16565a1a951a1869041a82191409130a165907265a1a2617096a18660949072964276427042a821))).map Grid.toRows)
private def box26365_2_gram25_run0 : Option (Grid 12) := box26365_2_gram25_run0Rows.map Grid.ofRows
private theorem box26365_2_gram25_run0_eq : (box26365_2_gram23_right.bind (run row26365Orientation.signs 28 0xa297a16565a1a951a251a186a821a297a16565a1a951a1869041a82191409130a165907265a1a2617096a18660949072964276427042a821)) = box26365_2_gram25_run0 := by decide +kernel

private theorem box26365_2_gram25_run : box26365_2_gram23_right.bind (run row26365Orientation.signs 28 0xa297a16565a1a951a251a186a821a297a16565a1a951a1869041a82191409130a165907265a1a2617096a18660949072964276427042a821) = box26365_2_gram25_run0 :=
  box26365_2_gram25_run0_eq

private def box26365_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram25_run0 0 0 2 9 (-145789109316992) false).map Grid.toRows)
private def box26365_2_gram25_left : Option (Grid 12) := box26365_2_gram25_leftRows.map Grid.ofRows
private theorem box26365_2_gram25_left_eq : splitChild? row26365Orientation.signs box26365_2_gram25_run0 0 0 2 9 (-145789109316992) false = box26365_2_gram25_left := by decide +kernel

private def box26365_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_2_gram25_run0 0 0 2 9 (-145789109316992) true).map Grid.toRows)
private def box26365_2_gram25_right : Option (Grid 12) := box26365_2_gram25_rightRows.map Grid.ofRows
private theorem box26365_2_gram25_right_eq : splitChild? row26365Orientation.signs box26365_2_gram25_run0 0 0 2 9 (-145789109316992) true = box26365_2_gram25_right := by decide +kernel

private def box26365_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram25_left.bind (run row26365Orientation.signs 8 0x94209042907270929072709660929642))).map Grid.toRows)
private def box26365_2_gram26_run0 : Option (Grid 12) := box26365_2_gram26_run0Rows.map Grid.ofRows
private theorem box26365_2_gram26_run0_eq : (box26365_2_gram25_left.bind (run row26365Orientation.signs 8 0x94209042907270929072709660929642)) = box26365_2_gram26_run0 := by decide +kernel

private theorem box26365_2_gram26_run : box26365_2_gram25_left.bind (run row26365Orientation.signs 8 0x94209042907270929072709660929642) = box26365_2_gram26_run0 :=
  box26365_2_gram26_run0_eq

def box26365_2_gram26 : Tree 12 := .close 8 0x94209042907270929072709660929642
private theorem box26365_2_gram26_checked : box26365_2_gram26.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box26365_2_gram26_run (by decide +kernel)

private def box26365_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram25_right.bind (run row26365Orientation.signs 13 0x9042904191a59072a962a2517096a1862194529360929642a821))).map Grid.toRows)
private def box26365_2_gram27_run0 : Option (Grid 12) := box26365_2_gram27_run0Rows.map Grid.ofRows
private theorem box26365_2_gram27_run0_eq : (box26365_2_gram25_right.bind (run row26365Orientation.signs 13 0x9042904191a59072a962a2517096a1862194529360929642a821)) = box26365_2_gram27_run0 := by decide +kernel

private theorem box26365_2_gram27_run : box26365_2_gram25_right.bind (run row26365Orientation.signs 13 0x9042904191a59072a962a2517096a1862194529360929642a821) = box26365_2_gram27_run0 :=
  box26365_2_gram27_run0_eq

def box26365_2_gram27 : Tree 12 := .close 13 0x9042904191a59072a962a2517096a1862194529360929642a821
private theorem box26365_2_gram27_checked : box26365_2_gram27.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram27_run (by decide +kernel)

def box26365_2_gram25 : Tree 12 := .split 28 0xa297a16565a1a951a251a186a821a297a16565a1a951a1869041a82191409130a165907265a1a2617096a18660949072964276427042a821 2 9 (-145789109316992) box26365_2_gram26 box26365_2_gram27
private theorem box26365_2_gram25_checked : box26365_2_gram25.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram25_run box26365_2_gram25_left_eq box26365_2_gram25_right_eq box26365_2_gram26_checked box26365_2_gram27_checked

def box26365_2_gram23 : Tree 12 := .split 2 0x52937492 2 4 (-130209461590651) box26365_2_gram24 box26365_2_gram25
private theorem box26365_2_gram23_checked : box26365_2_gram23.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram23_run box26365_2_gram23_left_eq box26365_2_gram23_right_eq box26365_2_gram24_checked box26365_2_gram25_checked

private def box26365_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram22_right.bind (run row26365Orientation.signs 32 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a82132909340b2879072876171407196a16576927092907265a1a251964091407096a1865293609290729041a8213290913070969072709676927492609296429042))).map Grid.toRows)
private def box26365_2_gram28_run0 : Option (Grid 12) := box26365_2_gram28_run0Rows.map Grid.ofRows
private theorem box26365_2_gram28_run0_eq : (box26365_2_gram22_right.bind (run row26365Orientation.signs 32 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a82132909340b2879072876171407196a16576927092907265a1a251964091407096a1865293609290729041a8213290913070969072709676927492609296429042)) = box26365_2_gram28_run0 := by decide +kernel

private def box26365_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram28_run0.bind (run row26365Orientation.signs 32 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a821))).map Grid.toRows)
private def box26365_2_gram28_run32 : Option (Grid 12) := box26365_2_gram28_run32Rows.map Grid.ofRows
private theorem box26365_2_gram28_run32_eq : (box26365_2_gram28_run0.bind (run row26365Orientation.signs 32 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a821)) = box26365_2_gram28_run32 := by decide +kernel

private def box26365_2_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_2_gram28_run32.bind (run row26365Orientation.signs 10 0x85325281825185215321321085ba21b8b297b1a5))).map Grid.toRows)
private def box26365_2_gram28_run64 : Option (Grid 12) := box26365_2_gram28_run64Rows.map Grid.ofRows
private theorem box26365_2_gram28_run64_eq : (box26365_2_gram28_run32.bind (run row26365Orientation.signs 10 0x85325281825185215321321085ba21b8b297b1a5)) = box26365_2_gram28_run64 := by decide +kernel

private theorem box26365_2_gram28_run : box26365_2_gram22_right.bind (run row26365Orientation.signs 74 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a82132909340b2879072876171407196a16576927092907265a1a251964091407096a1865293609290729041a8213290913070969072709676927492609296429042) = box26365_2_gram28_run64 :=
  run_from_eq row26365Orientation.signs 32 42 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a82132909340b2879072876171407196a16576927092907265a1a251964091407096a1865293609290729041a8213290913070969072709676927492609296429042 box26365_2_gram28_run0_eq (run_from_eq row26365Orientation.signs 32 10 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a821 box26365_2_gram28_run32_eq (box26365_2_gram28_run64_eq))

def box26365_2_gram28 : Tree 12 := .close 74 0x85325281825185215321321085ba21b8b297b1a5b1a4b483b392b382b932b532a821b297b392b382b932a251b297a186a165b392b382b93265a1a821b297a165b93265a1a251b297a186a1655293b93265a1a82132909340b2879072876171407196a16576927092907265a1a251964091407096a1865293609290729041a8213290913070969072709676927492609296429042
private theorem box26365_2_gram28_checked : box26365_2_gram28.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box26365_2_gram28_run (by decide +kernel)

def box26365_2_gram22 : Tree 12 := .split 1 0xa165 2 9 (-133967693008528) box26365_2_gram23 box26365_2_gram28
private theorem box26365_2_gram22_checked : box26365_2_gram22.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram20_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram22_run box26365_2_gram22_left_eq box26365_2_gram22_right_eq box26365_2_gram23_checked box26365_2_gram28_checked

def box26365_2_gram20 : Tree 12 := .split 0 0x0 2 4 (-149500925058967) box26365_2_gram21 box26365_2_gram22
private theorem box26365_2_gram20_checked : box26365_2_gram20.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box26365_2_gram20_run box26365_2_gram20_left_eq box26365_2_gram20_right_eq box26365_2_gram21_checked box26365_2_gram22_checked

def box26365_2_gram2 : Tree 12 := .split 3 0x843232402140 2 9 (-157610525625456) box26365_2_gram3 box26365_2_gram20
theorem box26365_2_gram2_checked : box26365_2_gram2.checkToFrom row26365Orientation.signs (fun _ => false) box26365_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box26365_2_gram2_run box26365_2_gram2_left_eq box26365_2_gram2_right_eq box26365_2_gram3_checked box26365_2_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
