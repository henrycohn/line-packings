module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box02.Bounds

/-! # Gram checks for row 11663 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_2_gram1_run : box11663_2_gram0_left.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram0_left :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram0_left

private def box11663_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram0_left 0 0 8 11 (-109527157289590) false).map Grid.toRows)
private def box11663_2_gram1_left : Option (Grid 12) := box11663_2_gram1_leftRows.map Grid.ofRows
private theorem box11663_2_gram1_left_eq : splitChild? row11663Orientation.signs box11663_2_gram0_left 0 0 8 11 (-109527157289590) false = box11663_2_gram1_left := by decide +kernel

private def box11663_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram0_left 0 0 8 11 (-109527157289590) true).map Grid.toRows)
private def box11663_2_gram1_right : Option (Grid 12) := box11663_2_gram1_rightRows.map Grid.ofRows
private theorem box11663_2_gram1_right_eq : splitChild? row11663Orientation.signs box11663_2_gram0_left 0 0 8 11 (-109527157289590) true = box11663_2_gram1_right := by decide +kernel

private def box11663_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380))).map Grid.toRows)
private def box11663_2_gram2_run0 : Option (Grid 12) := box11663_2_gram2_run0Rows.map Grid.ofRows
private theorem box11663_2_gram2_run0_eq : (box11663_2_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380)) = box11663_2_gram2_run0 := by decide +kernel

private theorem box11663_2_gram2_run : box11663_2_gram1_left.bind (run row11663Orientation.signs 2 0xb083b380) = box11663_2_gram2_run0 :=
  box11663_2_gram2_run0_eq

private def box11663_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram2_run0 0 0 0 11 (11451864325412) false).map Grid.toRows)
private def box11663_2_gram2_left : Option (Grid 12) := box11663_2_gram2_leftRows.map Grid.ofRows
private theorem box11663_2_gram2_left_eq : splitChild? row11663Orientation.signs box11663_2_gram2_run0 0 0 0 11 (11451864325412) false = box11663_2_gram2_left := by decide +kernel

private def box11663_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram2_run0 0 0 0 11 (11451864325412) true).map Grid.toRows)
private def box11663_2_gram2_right : Option (Grid 12) := box11663_2_gram2_rightRows.map Grid.ofRows
private theorem box11663_2_gram2_right_eq : splitChild? row11663Orientation.signs box11663_2_gram2_run0 0 0 0 11 (11451864325412) true = box11663_2_gram2_right := by decide +kernel

private def box11663_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130))).map Grid.toRows)
private def box11663_2_gram3_run0 : Option (Grid 12) := box11663_2_gram3_run0Rows.map Grid.ofRows
private theorem box11663_2_gram3_run0_eq : (box11663_2_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130)) = box11663_2_gram3_run0 := by decide +kernel

private theorem box11663_2_gram3_run : box11663_2_gram2_left.bind (run row11663Orientation.signs 9 0xb1989183b130813081b380b3b380b830b130) = box11663_2_gram3_run0 :=
  box11663_2_gram3_run0_eq

def box11663_2_gram3 : Tree 12 := .close 9 0xb1989183b130813081b380b3b380b830b130
private theorem box11663_2_gram3_checked : box11663_2_gram3.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram3_run (by decide +kernel)

private def box11663_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380))).map Grid.toRows)
private def box11663_2_gram4_run0 : Option (Grid 12) := box11663_2_gram4_run0Rows.map Grid.ofRows
private theorem box11663_2_gram4_run0_eq : (box11663_2_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380)) = box11663_2_gram4_run0 := by decide +kernel

private theorem box11663_2_gram4_run : box11663_2_gram2_right.bind (run row11663Orientation.signs 3 0x81b3b130b380) = box11663_2_gram4_run0 :=
  box11663_2_gram4_run0_eq

private def box11663_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram4_run0 0 0 8 11 (-144254039044420) false).map Grid.toRows)
private def box11663_2_gram4_left : Option (Grid 12) := box11663_2_gram4_leftRows.map Grid.ofRows
private theorem box11663_2_gram4_left_eq : splitChild? row11663Orientation.signs box11663_2_gram4_run0 0 0 8 11 (-144254039044420) false = box11663_2_gram4_left := by decide +kernel

private def box11663_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram4_run0 0 0 8 11 (-144254039044420) true).map Grid.toRows)
private def box11663_2_gram4_right : Option (Grid 12) := box11663_2_gram4_rightRows.map Grid.ofRows
private theorem box11663_2_gram4_right_eq : splitChild? row11663Orientation.signs box11663_2_gram4_run0 0 0 8 11 (-144254039044420) true = box11663_2_gram4_right := by decide +kernel

private def box11663_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram4_left.bind (run row11663Orientation.signs 8 0xb19881b39183b830b13093baba83b380))).map Grid.toRows)
private def box11663_2_gram5_run0 : Option (Grid 12) := box11663_2_gram5_run0Rows.map Grid.ofRows
private theorem box11663_2_gram5_run0_eq : (box11663_2_gram4_left.bind (run row11663Orientation.signs 8 0xb19881b39183b830b13093baba83b380)) = box11663_2_gram5_run0 := by decide +kernel

private theorem box11663_2_gram5_run : box11663_2_gram4_left.bind (run row11663Orientation.signs 8 0xb19881b39183b830b13093baba83b380) = box11663_2_gram5_run0 :=
  box11663_2_gram5_run0_eq

def box11663_2_gram5 : Tree 12 := .close 8 0xb19881b39183b830b13093baba83b380
private theorem box11663_2_gram5_checked : box11663_2_gram5.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram5_run (by decide +kernel)

private def box11663_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram4_right.bind (run row11663Orientation.signs 32 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380b13090b880b6b28681b39183603282b032b0b380938090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8))).map Grid.toRows)
private def box11663_2_gram6_run0 : Option (Grid 12) := box11663_2_gram6_run0Rows.map Grid.ofRows
private theorem box11663_2_gram6_run0_eq : (box11663_2_gram4_right.bind (run row11663Orientation.signs 32 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380b13090b880b6b28681b39183603282b032b0b380938090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8)) = box11663_2_gram6_run0 := by decide +kernel

private def box11663_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram6_run0.bind (run row11663Orientation.signs 32 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380))).map Grid.toRows)
private def box11663_2_gram6_run32 : Option (Grid 12) := box11663_2_gram6_run32Rows.map Grid.ofRows
private theorem box11663_2_gram6_run32_eq : (box11663_2_gram6_run0.bind (run row11663Orientation.signs 32 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380)) = box11663_2_gram6_run32 := by decide +kernel

private def box11663_2_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram6_run32.bind (run row11663Orientation.signs 12 0x81b9b19861989183938081b991839041938081b980b69183))).map Grid.toRows)
private def box11663_2_gram6_run64 : Option (Grid 12) := box11663_2_gram6_run64Rows.map Grid.ofRows
private theorem box11663_2_gram6_run64_eq : (box11663_2_gram6_run32.bind (run row11663Orientation.signs 12 0x81b9b19861989183938081b991839041938081b980b69183)) = box11663_2_gram6_run64 := by decide +kernel

private theorem box11663_2_gram6_run : box11663_2_gram4_right.bind (run row11663Orientation.signs 76 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380b13090b880b6b28681b39183603282b032b0b380938090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8) = box11663_2_gram6_run64 :=
  run_from_eq row11663Orientation.signs 32 44 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380b13090b880b6b28681b39183603282b032b0b380938090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8 box11663_2_gram6_run0_eq (run_from_eq row11663Orientation.signs 32 12 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380 box11663_2_gram6_run32_eq (box11663_2_gram6_run64_eq))

private def box11663_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram6_run64 0 0 3 11 (46983544035505) false).map Grid.toRows)
private def box11663_2_gram6_left : Option (Grid 12) := box11663_2_gram6_leftRows.map Grid.ofRows
private theorem box11663_2_gram6_left_eq : splitChild? row11663Orientation.signs box11663_2_gram6_run64 0 0 3 11 (46983544035505) false = box11663_2_gram6_left := by decide +kernel

private def box11663_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram6_run64 0 0 3 11 (46983544035505) true).map Grid.toRows)
private def box11663_2_gram6_right : Option (Grid 12) := box11663_2_gram6_rightRows.map Grid.ofRows
private theorem box11663_2_gram6_right_eq : splitChild? row11663Orientation.signs box11663_2_gram6_run64 0 0 3 11 (46983544035505) true = box11663_2_gram6_right := by decide +kernel

private def box11663_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram6_left.bind (run row11663Orientation.signs 6 0xb19891b6613232b0b1302130))).map Grid.toRows)
private def box11663_2_gram7_run0 : Option (Grid 12) := box11663_2_gram7_run0Rows.map Grid.ofRows
private theorem box11663_2_gram7_run0_eq : (box11663_2_gram6_left.bind (run row11663Orientation.signs 6 0xb19891b6613232b0b1302130)) = box11663_2_gram7_run0 := by decide +kernel

private theorem box11663_2_gram7_run : box11663_2_gram6_left.bind (run row11663Orientation.signs 6 0xb19891b6613232b0b1302130) = box11663_2_gram7_run0 :=
  box11663_2_gram7_run0_eq

def box11663_2_gram7 : Tree 12 := .close 6 0xb19891b6613232b0b1302130
private theorem box11663_2_gram7_checked : box11663_2_gram7.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram7_run (by decide +kernel)

private def box11663_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram6_right.bind (run row11663Orientation.signs 12 0x21b992b891b821b8b19892b682b6b286b26382b0b8302130))).map Grid.toRows)
private def box11663_2_gram8_run0 : Option (Grid 12) := box11663_2_gram8_run0Rows.map Grid.ofRows
private theorem box11663_2_gram8_run0_eq : (box11663_2_gram6_right.bind (run row11663Orientation.signs 12 0x21b992b891b821b8b19892b682b6b286b26382b0b8302130)) = box11663_2_gram8_run0 := by decide +kernel

private theorem box11663_2_gram8_run : box11663_2_gram6_right.bind (run row11663Orientation.signs 12 0x21b992b891b821b8b19892b682b6b286b26382b0b8302130) = box11663_2_gram8_run0 :=
  box11663_2_gram8_run0_eq

def box11663_2_gram8 : Tree 12 := .close 12 0x21b992b891b821b8b19892b682b6b286b26382b0b8302130
private theorem box11663_2_gram8_checked : box11663_2_gram8.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram8_run (by decide +kernel)

def box11663_2_gram6 : Tree 12 := .split 76 0x81b9b19861989183938081b991839041938081b980b691836032904132b081b9b2869183938081b99183904182b0938081b990b880b691836032904132b0b380938090b880b6b28681b391836032904182b032b0b3809380b13090b880b6b28681b39183603282b032b0b380938090b880b6b2866032904182b032b0b286918382b09380613090b890b6b286603282b032b0b26096b860b8 3 11 (46983544035505) box11663_2_gram7 box11663_2_gram8
private theorem box11663_2_gram6_checked : box11663_2_gram6.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram6_run box11663_2_gram6_left_eq box11663_2_gram6_right_eq box11663_2_gram7_checked box11663_2_gram8_checked

def box11663_2_gram4 : Tree 12 := .split 3 0x81b3b130b380 8 11 (-144254039044420) box11663_2_gram5 box11663_2_gram6
private theorem box11663_2_gram4_checked : box11663_2_gram4.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram4_run box11663_2_gram4_left_eq box11663_2_gram4_right_eq box11663_2_gram5_checked box11663_2_gram6_checked

def box11663_2_gram2 : Tree 12 := .split 2 0xb083b380 0 11 (11451864325412) box11663_2_gram3 box11663_2_gram4
private theorem box11663_2_gram2_checked : box11663_2_gram2.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram2_run box11663_2_gram2_left_eq box11663_2_gram2_right_eq box11663_2_gram3_checked box11663_2_gram4_checked

private theorem box11663_2_gram9_run : box11663_2_gram1_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram1_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram1_right

private def box11663_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram1_right 0 0 0 11 (-27131613128114) false).map Grid.toRows)
private def box11663_2_gram9_left : Option (Grid 12) := box11663_2_gram9_leftRows.map Grid.ofRows
private theorem box11663_2_gram9_left_eq : splitChild? row11663Orientation.signs box11663_2_gram1_right 0 0 0 11 (-27131613128114) false = box11663_2_gram9_left := by decide +kernel

private def box11663_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram1_right 0 0 0 11 (-27131613128114) true).map Grid.toRows)
private def box11663_2_gram9_right : Option (Grid 12) := box11663_2_gram9_rightRows.map Grid.ofRows
private theorem box11663_2_gram9_right_eq : splitChild? row11663Orientation.signs box11663_2_gram1_right 0 0 0 11 (-27131613128114) true = box11663_2_gram9_right := by decide +kernel

private def box11663_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram9_left.bind (run row11663Orientation.signs 5 0x96b890b660b3b380b860))).map Grid.toRows)
private def box11663_2_gram10_run0 : Option (Grid 12) := box11663_2_gram10_run0Rows.map Grid.ofRows
private theorem box11663_2_gram10_run0_eq : (box11663_2_gram9_left.bind (run row11663Orientation.signs 5 0x96b890b660b3b380b860)) = box11663_2_gram10_run0 := by decide +kernel

private theorem box11663_2_gram10_run : box11663_2_gram9_left.bind (run row11663Orientation.signs 5 0x96b890b660b3b380b860) = box11663_2_gram10_run0 :=
  box11663_2_gram10_run0_eq

private def box11663_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram10_run0 0 0 8 11 (-66498903413192) false).map Grid.toRows)
private def box11663_2_gram10_left : Option (Grid 12) := box11663_2_gram10_leftRows.map Grid.ofRows
private theorem box11663_2_gram10_left_eq : splitChild? row11663Orientation.signs box11663_2_gram10_run0 0 0 8 11 (-66498903413192) false = box11663_2_gram10_left := by decide +kernel

private def box11663_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram10_run0 0 0 8 11 (-66498903413192) true).map Grid.toRows)
private def box11663_2_gram10_right : Option (Grid 12) := box11663_2_gram10_rightRows.map Grid.ofRows
private theorem box11663_2_gram10_right_eq : splitChild? row11663Orientation.signs box11663_2_gram10_run0 0 0 8 11 (-66498903413192) true = box11663_2_gram10_right := by decide +kernel

private def box11663_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram10_left.bind (run row11663Orientation.signs 16 0x61b9b198619891839380b1308130613090b8817090b687b380b370b3b083b380))).map Grid.toRows)
private def box11663_2_gram11_run0 : Option (Grid 12) := box11663_2_gram11_run0Rows.map Grid.ofRows
private theorem box11663_2_gram11_run0_eq : (box11663_2_gram10_left.bind (run row11663Orientation.signs 16 0x61b9b198619891839380b1308130613090b8817090b687b380b370b3b083b380)) = box11663_2_gram11_run0 := by decide +kernel

private theorem box11663_2_gram11_run : box11663_2_gram10_left.bind (run row11663Orientation.signs 16 0x61b9b198619891839380b1308130613090b8817090b687b380b370b3b083b380) = box11663_2_gram11_run0 :=
  box11663_2_gram11_run0_eq

def box11663_2_gram11 : Tree 12 := .close 16 0x61b9b198619891839380b1308130613090b8817090b687b380b370b3b083b380
private theorem box11663_2_gram11_checked : box11663_2_gram11.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram11_run (by decide +kernel)

private def box11663_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram10_right.bind (run row11663Orientation.signs 25 0x903191309310918381639031613093b89183938090b860b8b89680b3b0838163b380613096b8b896908696b860b8b89696b8))).map Grid.toRows)
private def box11663_2_gram12_run0 : Option (Grid 12) := box11663_2_gram12_run0Rows.map Grid.ofRows
private theorem box11663_2_gram12_run0_eq : (box11663_2_gram10_right.bind (run row11663Orientation.signs 25 0x903191309310918381639031613093b89183938090b860b8b89680b3b0838163b380613096b8b896908696b860b8b89696b8)) = box11663_2_gram12_run0 := by decide +kernel

private theorem box11663_2_gram12_run : box11663_2_gram10_right.bind (run row11663Orientation.signs 25 0x903191309310918381639031613093b89183938090b860b8b89680b3b0838163b380613096b8b896908696b860b8b89696b8) = box11663_2_gram12_run0 :=
  box11663_2_gram12_run0_eq

def box11663_2_gram12 : Tree 12 := .close 25 0x903191309310918381639031613093b89183938090b860b8b89680b3b0838163b380613096b8b896908696b860b8b89696b8
private theorem box11663_2_gram12_checked : box11663_2_gram12.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram12_run (by decide +kernel)

def box11663_2_gram10 : Tree 12 := .split 5 0x96b890b660b3b380b860 8 11 (-66498903413192) box11663_2_gram11 box11663_2_gram12
private theorem box11663_2_gram10_checked : box11663_2_gram10.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram10_run box11663_2_gram10_left_eq box11663_2_gram10_right_eq box11663_2_gram11_checked box11663_2_gram12_checked

private theorem box11663_2_gram13_run : box11663_2_gram9_right.bind (run row11663Orientation.signs 0 0x0) = box11663_2_gram9_right :=
  run_from_zero row11663Orientation.signs 0 box11663_2_gram9_right

private def box11663_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram9_right 0 0 3 11 (81553409410773) false).map Grid.toRows)
private def box11663_2_gram13_left : Option (Grid 12) := box11663_2_gram13_leftRows.map Grid.ofRows
private theorem box11663_2_gram13_left_eq : splitChild? row11663Orientation.signs box11663_2_gram9_right 0 0 3 11 (81553409410773) false = box11663_2_gram13_left := by decide +kernel

private def box11663_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram9_right 0 0 3 11 (81553409410773) true).map Grid.toRows)
private def box11663_2_gram13_right : Option (Grid 12) := box11663_2_gram13_rightRows.map Grid.ofRows
private theorem box11663_2_gram13_right_eq : splitChild? row11663Orientation.signs box11663_2_gram9_right 0 0 3 11 (81553409410773) true = box11663_2_gram13_right := by decide +kernel

private def box11663_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram13_left.bind (run row11663Orientation.signs 1 0xb130))).map Grid.toRows)
private def box11663_2_gram14_run0 : Option (Grid 12) := box11663_2_gram14_run0Rows.map Grid.ofRows
private theorem box11663_2_gram14_run0_eq : (box11663_2_gram13_left.bind (run row11663Orientation.signs 1 0xb130)) = box11663_2_gram14_run0 := by decide +kernel

private theorem box11663_2_gram14_run : box11663_2_gram13_left.bind (run row11663Orientation.signs 1 0xb130) = box11663_2_gram14_run0 :=
  box11663_2_gram14_run0_eq

private def box11663_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram14_run0 0 0 8 11 (-62640343606738) false).map Grid.toRows)
private def box11663_2_gram14_left : Option (Grid 12) := box11663_2_gram14_leftRows.map Grid.ofRows
private theorem box11663_2_gram14_left_eq : splitChild? row11663Orientation.signs box11663_2_gram14_run0 0 0 8 11 (-62640343606738) false = box11663_2_gram14_left := by decide +kernel

private def box11663_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram14_run0 0 0 8 11 (-62640343606738) true).map Grid.toRows)
private def box11663_2_gram14_right : Option (Grid 12) := box11663_2_gram14_rightRows.map Grid.ofRows
private theorem box11663_2_gram14_right_eq : splitChild? row11663Orientation.signs box11663_2_gram14_run0 0 0 8 11 (-62640343606738) true = box11663_2_gram14_right := by decide +kernel

private def box11663_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram14_left.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_2_gram15_run0 : Option (Grid 12) := box11663_2_gram15_run0Rows.map Grid.ofRows
private theorem box11663_2_gram15_run0_eq : (box11663_2_gram14_left.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_2_gram15_run0 := by decide +kernel

private theorem box11663_2_gram15_run : box11663_2_gram14_left.bind (run row11663Orientation.signs 1 0x96b8) = box11663_2_gram15_run0 :=
  box11663_2_gram15_run0_eq

private def box11663_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram15_run0 0 0 0 11 (11539687536457) false).map Grid.toRows)
private def box11663_2_gram15_left : Option (Grid 12) := box11663_2_gram15_leftRows.map Grid.ofRows
private theorem box11663_2_gram15_left_eq : splitChild? row11663Orientation.signs box11663_2_gram15_run0 0 0 0 11 (11539687536457) false = box11663_2_gram15_left := by decide +kernel

private def box11663_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram15_run0 0 0 0 11 (11539687536457) true).map Grid.toRows)
private def box11663_2_gram15_right : Option (Grid 12) := box11663_2_gram15_rightRows.map Grid.ofRows
private theorem box11663_2_gram15_right_eq : splitChild? row11663Orientation.signs box11663_2_gram15_run0 0 0 0 11 (11539687536457) true = box11663_2_gram15_right := by decide +kernel

private def box11663_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram15_left.bind (run row11663Orientation.signs 1 0x90b6))).map Grid.toRows)
private def box11663_2_gram16_run0 : Option (Grid 12) := box11663_2_gram16_run0Rows.map Grid.ofRows
private theorem box11663_2_gram16_run0_eq : (box11663_2_gram15_left.bind (run row11663Orientation.signs 1 0x90b6)) = box11663_2_gram16_run0 := by decide +kernel

private theorem box11663_2_gram16_run : box11663_2_gram15_left.bind (run row11663Orientation.signs 1 0x90b6) = box11663_2_gram16_run0 :=
  box11663_2_gram16_run0_eq

private def box11663_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram16_run0 0 0 3 11 (48653469667329) false).map Grid.toRows)
private def box11663_2_gram16_left : Option (Grid 12) := box11663_2_gram16_leftRows.map Grid.ofRows
private theorem box11663_2_gram16_left_eq : splitChild? row11663Orientation.signs box11663_2_gram16_run0 0 0 3 11 (48653469667329) false = box11663_2_gram16_left := by decide +kernel

private def box11663_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram16_run0 0 0 3 11 (48653469667329) true).map Grid.toRows)
private def box11663_2_gram16_right : Option (Grid 12) := box11663_2_gram16_rightRows.map Grid.ofRows
private theorem box11663_2_gram16_right_eq : splitChild? row11663Orientation.signs box11663_2_gram16_run0 0 0 3 11 (48653469667329) true = box11663_2_gram16_right := by decide +kernel

private def box11663_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram16_left.bind (run row11663Orientation.signs 7 0x90319183813093b681b380b3b130))).map Grid.toRows)
private def box11663_2_gram17_run0 : Option (Grid 12) := box11663_2_gram17_run0Rows.map Grid.ofRows
private theorem box11663_2_gram17_run0_eq : (box11663_2_gram16_left.bind (run row11663Orientation.signs 7 0x90319183813093b681b380b3b130)) = box11663_2_gram17_run0 := by decide +kernel

private theorem box11663_2_gram17_run : box11663_2_gram16_left.bind (run row11663Orientation.signs 7 0x90319183813093b681b380b3b130) = box11663_2_gram17_run0 :=
  box11663_2_gram17_run0_eq

private def box11663_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram17_run0 0 0 8 11 (-86083750448164) false).map Grid.toRows)
private def box11663_2_gram17_left : Option (Grid 12) := box11663_2_gram17_leftRows.map Grid.ofRows
private theorem box11663_2_gram17_left_eq : splitChild? row11663Orientation.signs box11663_2_gram17_run0 0 0 8 11 (-86083750448164) false = box11663_2_gram17_left := by decide +kernel

private def box11663_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram17_run0 0 0 8 11 (-86083750448164) true).map Grid.toRows)
private def box11663_2_gram17_right : Option (Grid 12) := box11663_2_gram17_rightRows.map Grid.ofRows
private theorem box11663_2_gram17_right_eq : splitChild? row11663Orientation.signs box11663_2_gram17_run0 0 0 8 11 (-86083750448164) true = box11663_2_gram17_right := by decide +kernel

private def box11663_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram17_left.bind (run row11663Orientation.signs 3 0x9130931090b8))).map Grid.toRows)
private def box11663_2_gram18_run0 : Option (Grid 12) := box11663_2_gram18_run0Rows.map Grid.ofRows
private theorem box11663_2_gram18_run0_eq : (box11663_2_gram17_left.bind (run row11663Orientation.signs 3 0x9130931090b8)) = box11663_2_gram18_run0 := by decide +kernel

private theorem box11663_2_gram18_run : box11663_2_gram17_left.bind (run row11663Orientation.signs 3 0x9130931090b8) = box11663_2_gram18_run0 :=
  box11663_2_gram18_run0_eq

def box11663_2_gram18 : Tree 12 := .close 3 0x9130931090b8
private theorem box11663_2_gram18_checked : box11663_2_gram18.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram18_run (by decide +kernel)

private def box11663_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram17_right.bind (run row11663Orientation.signs 4 0x90319130931090b8))).map Grid.toRows)
private def box11663_2_gram19_run0 : Option (Grid 12) := box11663_2_gram19_run0Rows.map Grid.ofRows
private theorem box11663_2_gram19_run0_eq : (box11663_2_gram17_right.bind (run row11663Orientation.signs 4 0x90319130931090b8)) = box11663_2_gram19_run0 := by decide +kernel

private theorem box11663_2_gram19_run : box11663_2_gram17_right.bind (run row11663Orientation.signs 4 0x90319130931090b8) = box11663_2_gram19_run0 :=
  box11663_2_gram19_run0_eq

def box11663_2_gram19 : Tree 12 := .close 4 0x90319130931090b8
private theorem box11663_2_gram19_checked : box11663_2_gram19.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram19_run (by decide +kernel)

def box11663_2_gram17 : Tree 12 := .split 7 0x90319183813093b681b380b3b130 8 11 (-86083750448164) box11663_2_gram18 box11663_2_gram19
private theorem box11663_2_gram17_checked : box11663_2_gram17.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram17_run box11663_2_gram17_left_eq box11663_2_gram17_right_eq box11663_2_gram18_checked box11663_2_gram19_checked

private def box11663_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram16_right.bind (run row11663Orientation.signs 13 0x61b991b8b1986198918393808130613090b881b380b360b3b130))).map Grid.toRows)
private def box11663_2_gram20_run0 : Option (Grid 12) := box11663_2_gram20_run0Rows.map Grid.ofRows
private theorem box11663_2_gram20_run0_eq : (box11663_2_gram16_right.bind (run row11663Orientation.signs 13 0x61b991b8b1986198918393808130613090b881b380b360b3b130)) = box11663_2_gram20_run0 := by decide +kernel

private theorem box11663_2_gram20_run : box11663_2_gram16_right.bind (run row11663Orientation.signs 13 0x61b991b8b1986198918393808130613090b881b380b360b3b130) = box11663_2_gram20_run0 :=
  box11663_2_gram20_run0_eq

def box11663_2_gram20 : Tree 12 := .close 13 0x61b991b8b1986198918393808130613090b881b380b360b3b130
private theorem box11663_2_gram20_checked : box11663_2_gram20.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram20_run (by decide +kernel)

def box11663_2_gram16 : Tree 12 := .split 1 0x90b6 3 11 (48653469667329) box11663_2_gram17 box11663_2_gram20
private theorem box11663_2_gram16_checked : box11663_2_gram16.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram16_run box11663_2_gram16_left_eq box11663_2_gram16_right_eq box11663_2_gram17_checked box11663_2_gram20_checked

private def box11663_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram15_right.bind (run row11663Orientation.signs 3 0x938090b890b6))).map Grid.toRows)
private def box11663_2_gram21_run0 : Option (Grid 12) := box11663_2_gram21_run0Rows.map Grid.ofRows
private theorem box11663_2_gram21_run0_eq : (box11663_2_gram15_right.bind (run row11663Orientation.signs 3 0x938090b890b6)) = box11663_2_gram21_run0 := by decide +kernel

private theorem box11663_2_gram21_run : box11663_2_gram15_right.bind (run row11663Orientation.signs 3 0x938090b890b6) = box11663_2_gram21_run0 :=
  box11663_2_gram21_run0_eq

private def box11663_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram21_run0 0 0 3 11 (48653469667329) false).map Grid.toRows)
private def box11663_2_gram21_left : Option (Grid 12) := box11663_2_gram21_leftRows.map Grid.ofRows
private theorem box11663_2_gram21_left_eq : splitChild? row11663Orientation.signs box11663_2_gram21_run0 0 0 3 11 (48653469667329) false = box11663_2_gram21_left := by decide +kernel

private def box11663_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram21_run0 0 0 3 11 (48653469667329) true).map Grid.toRows)
private def box11663_2_gram21_right : Option (Grid 12) := box11663_2_gram21_rightRows.map Grid.ofRows
private theorem box11663_2_gram21_right_eq : splitChild? row11663Orientation.signs box11663_2_gram21_run0 0 0 3 11 (48653469667329) true = box11663_2_gram21_right := by decide +kernel

private def box11663_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram21_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b263326093b681b361b360b3b130))).map Grid.toRows)
private def box11663_2_gram22_run0 : Option (Grid 12) := box11663_2_gram22_run0Rows.map Grid.ofRows
private theorem box11663_2_gram22_run0_eq : (box11663_2_gram21_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b263326093b681b361b360b3b130)) = box11663_2_gram22_run0 := by decide +kernel

private theorem box11663_2_gram22_run : box11663_2_gram21_left.bind (run row11663Orientation.signs 11 0xb26332b0b26332b0b263326093b681b361b360b3b130) = box11663_2_gram22_run0 :=
  box11663_2_gram22_run0_eq

private def box11663_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram22_run0 0 0 8 11 (-86083750448164) false).map Grid.toRows)
private def box11663_2_gram22_left : Option (Grid 12) := box11663_2_gram22_leftRows.map Grid.ofRows
private theorem box11663_2_gram22_left_eq : splitChild? row11663Orientation.signs box11663_2_gram22_run0 0 0 8 11 (-86083750448164) false = box11663_2_gram22_left := by decide +kernel

private def box11663_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram22_run0 0 0 8 11 (-86083750448164) true).map Grid.toRows)
private def box11663_2_gram22_right : Option (Grid 12) := box11663_2_gram22_rightRows.map Grid.ofRows
private theorem box11663_2_gram22_right_eq : splitChild? row11663Orientation.signs box11663_2_gram22_run0 0 0 8 11 (-86083750448164) true = box11663_2_gram22_right := by decide +kernel

private def box11663_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram22_left.bind (run row11663Orientation.signs 10 0x61b9b198619891836132213096b893b881b332b0))).map Grid.toRows)
private def box11663_2_gram23_run0 : Option (Grid 12) := box11663_2_gram23_run0Rows.map Grid.ofRows
private theorem box11663_2_gram23_run0_eq : (box11663_2_gram22_left.bind (run row11663Orientation.signs 10 0x61b9b198619891836132213096b893b881b332b0)) = box11663_2_gram23_run0 := by decide +kernel

private theorem box11663_2_gram23_run : box11663_2_gram22_left.bind (run row11663Orientation.signs 10 0x61b9b198619891836132213096b893b881b332b0) = box11663_2_gram23_run0 :=
  box11663_2_gram23_run0_eq

def box11663_2_gram23 : Tree 12 := .close 10 0x61b9b198619891836132213096b893b881b332b0
private theorem box11663_2_gram23_checked : box11663_2_gram23.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram22_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram23_run (by decide +kernel)

private def box11663_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram22_right.bind (run row11663Orientation.signs 8 0x81b9b19481939183b48084b993b8b480))).map Grid.toRows)
private def box11663_2_gram24_run0 : Option (Grid 12) := box11663_2_gram24_run0Rows.map Grid.ofRows
private theorem box11663_2_gram24_run0_eq : (box11663_2_gram22_right.bind (run row11663Orientation.signs 8 0x81b9b19481939183b48084b993b8b480)) = box11663_2_gram24_run0 := by decide +kernel

private theorem box11663_2_gram24_run : box11663_2_gram22_right.bind (run row11663Orientation.signs 8 0x81b9b19481939183b48084b993b8b480) = box11663_2_gram24_run0 :=
  box11663_2_gram24_run0_eq

def box11663_2_gram24 : Tree 12 := .close 8 0x81b9b19481939183b48084b993b8b480
private theorem box11663_2_gram24_checked : box11663_2_gram24.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram24_run (by decide +kernel)

def box11663_2_gram22 : Tree 12 := .split 11 0xb26332b0b26332b0b263326093b681b361b360b3b130 8 11 (-86083750448164) box11663_2_gram23 box11663_2_gram24
private theorem box11663_2_gram22_checked : box11663_2_gram22.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram22_run box11663_2_gram22_left_eq box11663_2_gram22_right_eq box11663_2_gram23_checked box11663_2_gram24_checked

private def box11663_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram21_right.bind (run row11663Orientation.signs 5 0x619891b381b361b3b130))).map Grid.toRows)
private def box11663_2_gram25_run0 : Option (Grid 12) := box11663_2_gram25_run0Rows.map Grid.ofRows
private theorem box11663_2_gram25_run0_eq : (box11663_2_gram21_right.bind (run row11663Orientation.signs 5 0x619891b381b361b3b130)) = box11663_2_gram25_run0 := by decide +kernel

private theorem box11663_2_gram25_run : box11663_2_gram21_right.bind (run row11663Orientation.signs 5 0x619891b381b361b3b130) = box11663_2_gram25_run0 :=
  box11663_2_gram25_run0_eq

private def box11663_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram25_run0 0 0 8 11 (-86083750448164) false).map Grid.toRows)
private def box11663_2_gram25_left : Option (Grid 12) := box11663_2_gram25_leftRows.map Grid.ofRows
private theorem box11663_2_gram25_left_eq : splitChild? row11663Orientation.signs box11663_2_gram25_run0 0 0 8 11 (-86083750448164) false = box11663_2_gram25_left := by decide +kernel

private def box11663_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram25_run0 0 0 8 11 (-86083750448164) true).map Grid.toRows)
private def box11663_2_gram25_right : Option (Grid 12) := box11663_2_gram25_rightRows.map Grid.ofRows
private theorem box11663_2_gram25_right_eq : splitChild? row11663Orientation.signs box11663_2_gram25_run0 0 0 8 11 (-86083750448164) true = box11663_2_gram25_right := by decide +kernel

private def box11663_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram25_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3))).map Grid.toRows)
private def box11663_2_gram26_run0 : Option (Grid 12) := box11663_2_gram26_run0Rows.map Grid.ofRows
private theorem box11663_2_gram26_run0_eq : (box11663_2_gram25_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3)) = box11663_2_gram26_run0 := by decide +kernel

private theorem box11663_2_gram26_run : box11663_2_gram25_left.bind (run row11663Orientation.signs 10 0x61b991b8b198619891839380813096b890b880b3) = box11663_2_gram26_run0 :=
  box11663_2_gram26_run0_eq

def box11663_2_gram26 : Tree 12 := .close 10 0x61b991b8b198619891839380813096b890b880b3
private theorem box11663_2_gram26_checked : box11663_2_gram26.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram25_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram26_run (by decide +kernel)

private def box11663_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram25_right.bind (run row11663Orientation.signs 12 0xb194b48084b991b6b1949183b480938084b996b890b8b480))).map Grid.toRows)
private def box11663_2_gram27_run0 : Option (Grid 12) := box11663_2_gram27_run0Rows.map Grid.ofRows
private theorem box11663_2_gram27_run0_eq : (box11663_2_gram25_right.bind (run row11663Orientation.signs 12 0xb194b48084b991b6b1949183b480938084b996b890b8b480)) = box11663_2_gram27_run0 := by decide +kernel

private theorem box11663_2_gram27_run : box11663_2_gram25_right.bind (run row11663Orientation.signs 12 0xb194b48084b991b6b1949183b480938084b996b890b8b480) = box11663_2_gram27_run0 :=
  box11663_2_gram27_run0_eq

def box11663_2_gram27 : Tree 12 := .close 12 0xb194b48084b991b6b1949183b480938084b996b890b8b480
private theorem box11663_2_gram27_checked : box11663_2_gram27.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram27_run (by decide +kernel)

def box11663_2_gram25 : Tree 12 := .split 5 0x619891b381b361b3b130 8 11 (-86083750448164) box11663_2_gram26 box11663_2_gram27
private theorem box11663_2_gram25_checked : box11663_2_gram25.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram25_run box11663_2_gram25_left_eq box11663_2_gram25_right_eq box11663_2_gram26_checked box11663_2_gram27_checked

def box11663_2_gram21 : Tree 12 := .split 3 0x938090b890b6 3 11 (48653469667329) box11663_2_gram22 box11663_2_gram25
private theorem box11663_2_gram21_checked : box11663_2_gram21.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram21_run box11663_2_gram21_left_eq box11663_2_gram21_right_eq box11663_2_gram22_checked box11663_2_gram25_checked

def box11663_2_gram15 : Tree 12 := .split 1 0x96b8 0 11 (11539687536457) box11663_2_gram16 box11663_2_gram21
private theorem box11663_2_gram15_checked : box11663_2_gram15.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram15_run box11663_2_gram15_left_eq box11663_2_gram15_right_eq box11663_2_gram16_checked box11663_2_gram21_checked

private def box11663_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram14_right.bind (run row11663Orientation.signs 20 0x90414031431090b840b8b896918384b996b893b893b690b6b89681b3b48084b996b8b89696b8b480))).map Grid.toRows)
private def box11663_2_gram28_run0 : Option (Grid 12) := box11663_2_gram28_run0Rows.map Grid.ofRows
private theorem box11663_2_gram28_run0_eq : (box11663_2_gram14_right.bind (run row11663Orientation.signs 20 0x90414031431090b840b8b896918384b996b893b893b690b6b89681b3b48084b996b8b89696b8b480)) = box11663_2_gram28_run0 := by decide +kernel

private theorem box11663_2_gram28_run : box11663_2_gram14_right.bind (run row11663Orientation.signs 20 0x90414031431090b840b8b896918384b996b893b893b690b6b89681b3b48084b996b8b89696b8b480) = box11663_2_gram28_run0 :=
  box11663_2_gram28_run0_eq

def box11663_2_gram28 : Tree 12 := .close 20 0x90414031431090b840b8b896918384b996b893b893b690b6b89681b3b48084b996b8b89696b8b480
private theorem box11663_2_gram28_checked : box11663_2_gram28.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram28_run (by decide +kernel)

def box11663_2_gram14 : Tree 12 := .split 1 0xb130 8 11 (-62640343606738) box11663_2_gram15 box11663_2_gram28
private theorem box11663_2_gram14_checked : box11663_2_gram14.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram13_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram14_run box11663_2_gram14_left_eq box11663_2_gram14_right_eq box11663_2_gram15_checked box11663_2_gram28_checked

private def box11663_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram13_right.bind (run row11663Orientation.signs 3 0xb83096b8b083))).map Grid.toRows)
private def box11663_2_gram29_run0 : Option (Grid 12) := box11663_2_gram29_run0Rows.map Grid.ofRows
private theorem box11663_2_gram29_run0_eq : (box11663_2_gram13_right.bind (run row11663Orientation.signs 3 0xb83096b8b083)) = box11663_2_gram29_run0 := by decide +kernel

private theorem box11663_2_gram29_run : box11663_2_gram13_right.bind (run row11663Orientation.signs 3 0xb83096b8b083) = box11663_2_gram29_run0 :=
  box11663_2_gram29_run0_eq

private def box11663_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram29_run0 0 0 8 11 (-55084280054971) false).map Grid.toRows)
private def box11663_2_gram29_left : Option (Grid 12) := box11663_2_gram29_leftRows.map Grid.ofRows
private theorem box11663_2_gram29_left_eq : splitChild? row11663Orientation.signs box11663_2_gram29_run0 0 0 8 11 (-55084280054971) false = box11663_2_gram29_left := by decide +kernel

private def box11663_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_2_gram29_run0 0 0 8 11 (-55084280054971) true).map Grid.toRows)
private def box11663_2_gram29_right : Option (Grid 12) := box11663_2_gram29_rightRows.map Grid.ofRows
private theorem box11663_2_gram29_right_eq : splitChild? row11663Orientation.signs box11663_2_gram29_run0 0 0 8 11 (-55084280054971) true = box11663_2_gram29_right := by decide +kernel

private def box11663_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram29_left.bind (run row11663Orientation.signs 22 0x80b980b39031b3809380913093b890b880b391839083b38093808170b83093b890b890b680b370b3b083b380))).map Grid.toRows)
private def box11663_2_gram30_run0 : Option (Grid 12) := box11663_2_gram30_run0Rows.map Grid.ofRows
private theorem box11663_2_gram30_run0_eq : (box11663_2_gram29_left.bind (run row11663Orientation.signs 22 0x80b980b39031b3809380913093b890b880b391839083b38093808170b83093b890b890b680b370b3b083b380)) = box11663_2_gram30_run0 := by decide +kernel

private theorem box11663_2_gram30_run : box11663_2_gram29_left.bind (run row11663Orientation.signs 22 0x80b980b39031b3809380913093b890b880b391839083b38093808170b83093b890b890b680b370b3b083b380) = box11663_2_gram30_run0 :=
  box11663_2_gram30_run0_eq

def box11663_2_gram30 : Tree 12 := .close 22 0x80b980b39031b3809380913093b890b880b391839083b38093808170b83093b890b890b680b370b3b083b380
private theorem box11663_2_gram30_checked : box11663_2_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box11663_2_gram30_run (by decide +kernel)

private def box11663_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_2_gram29_right.bind (run row11663Orientation.signs 1 0x96b8))).map Grid.toRows)
private def box11663_2_gram31_run0 : Option (Grid 12) := box11663_2_gram31_run0Rows.map Grid.ofRows
private theorem box11663_2_gram31_run0_eq : (box11663_2_gram29_right.bind (run row11663Orientation.signs 1 0x96b8)) = box11663_2_gram31_run0 := by decide +kernel

private theorem box11663_2_gram31_run : box11663_2_gram29_right.bind (run row11663Orientation.signs 1 0x96b8) = box11663_2_gram31_run0 :=
  box11663_2_gram31_run0_eq

def box11663_2_gram31 : Tree 12 := .close 1 0x96b8
private theorem box11663_2_gram31_checked : box11663_2_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box11663_2_gram31_run (by decide +kernel)

def box11663_2_gram29 : Tree 12 := .split 3 0xb83096b8b083 8 11 (-55084280054971) box11663_2_gram30 box11663_2_gram31
private theorem box11663_2_gram29_checked : box11663_2_gram29.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram29_run box11663_2_gram29_left_eq box11663_2_gram29_right_eq box11663_2_gram30_checked box11663_2_gram31_checked

def box11663_2_gram13 : Tree 12 := .split 0 0x0 3 11 (81553409410773) box11663_2_gram14 box11663_2_gram29
private theorem box11663_2_gram13_checked : box11663_2_gram13.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram13_run box11663_2_gram13_left_eq box11663_2_gram13_right_eq box11663_2_gram14_checked box11663_2_gram29_checked

def box11663_2_gram9 : Tree 12 := .split 0 0x0 0 11 (-27131613128114) box11663_2_gram10 box11663_2_gram13
private theorem box11663_2_gram9_checked : box11663_2_gram9.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11663_2_gram9_run box11663_2_gram9_left_eq box11663_2_gram9_right_eq box11663_2_gram10_checked box11663_2_gram13_checked

def box11663_2_gram1 : Tree 12 := .split 0 0x0 8 11 (-109527157289590) box11663_2_gram2 box11663_2_gram9
theorem box11663_2_gram1_checked : box11663_2_gram1.checkToFrom row11663Orientation.signs (fun _ => false) box11663_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11663_2_gram1_run box11663_2_gram1_left_eq box11663_2_gram1_right_eq box11663_2_gram2_checked box11663_2_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
