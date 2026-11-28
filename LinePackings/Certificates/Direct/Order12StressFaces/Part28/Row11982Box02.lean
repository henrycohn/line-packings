module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11982_2_start : Option (Grid 12) := box11982_2_startRows.map Grid.ofRows
private theorem box11982_2_start_eq : (some (angleStart row11982Pattern row11982Cuts (204526754952379, 204896190859312))) = box11982_2_start := by decide +kernel

private def box11982_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_start.bind (run row11982Orientation.signs 6 0x92b5b263b37253a8b2634031))).map Grid.toRows)
private def box11982_2_gram0_run0 : Option (Grid 12) := box11982_2_gram0_run0Rows.map Grid.ofRows
private theorem box11982_2_gram0_run0_eq : (box11982_2_start.bind (run row11982Orientation.signs 6 0x92b5b263b37253a8b2634031)) = box11982_2_gram0_run0 := by decide +kernel

private theorem box11982_2_gram0_run : box11982_2_start.bind (run row11982Orientation.signs 6 0x92b5b263b37253a8b2634031) = box11982_2_gram0_run0 :=
  box11982_2_gram0_run0_eq

private def box11982_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram0_run0 0 0 0 5 (110324860391599) false).map Grid.toRows)
private def box11982_2_gram0_left : Option (Grid 12) := box11982_2_gram0_leftRows.map Grid.ofRows
private theorem box11982_2_gram0_left_eq : splitChild? row11982Orientation.signs box11982_2_gram0_run0 0 0 0 5 (110324860391599) false = box11982_2_gram0_left := by decide +kernel

private def box11982_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram0_run0 0 0 0 5 (110324860391599) true).map Grid.toRows)
private def box11982_2_gram0_right : Option (Grid 12) := box11982_2_gram0_rightRows.map Grid.ofRows
private theorem box11982_2_gram0_right_eq : splitChild? row11982Orientation.signs box11982_2_gram0_run0 0 0 0 5 (110324860391599) true = box11982_2_gram0_right := by decide +kernel

private theorem box11982_2_gram1_run : box11982_2_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram0_left

private def box11982_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram0_left 0 0 3 5 (-125560671960010) false).map Grid.toRows)
private def box11982_2_gram1_left : Option (Grid 12) := box11982_2_gram1_leftRows.map Grid.ofRows
private theorem box11982_2_gram1_left_eq : splitChild? row11982Orientation.signs box11982_2_gram0_left 0 0 3 5 (-125560671960010) false = box11982_2_gram1_left := by decide +kernel

private def box11982_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram0_left 0 0 3 5 (-125560671960010) true).map Grid.toRows)
private def box11982_2_gram1_right : Option (Grid 12) := box11982_2_gram1_rightRows.map Grid.ofRows
private theorem box11982_2_gram1_right_eq : splitChild? row11982Orientation.signs box11982_2_gram0_left 0 0 3 5 (-125560671960010) true = box11982_2_gram1_right := by decide +kernel

private theorem box11982_2_gram2_run : box11982_2_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram1_left

private def box11982_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram1_left 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11982_2_gram2_left : Option (Grid 12) := box11982_2_gram2_leftRows.map Grid.ofRows
private theorem box11982_2_gram2_left_eq : splitChild? row11982Orientation.signs box11982_2_gram1_left 0 0 0 5 (63039195157742) false = box11982_2_gram2_left := by decide +kernel

private def box11982_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram1_left 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11982_2_gram2_right : Option (Grid 12) := box11982_2_gram2_rightRows.map Grid.ofRows
private theorem box11982_2_gram2_right_eq : splitChild? row11982Orientation.signs box11982_2_gram1_left 0 0 0 5 (63039195157742) true = box11982_2_gram2_right := by decide +kernel

private theorem box11982_2_gram3_run : box11982_2_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram2_left

private def box11982_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram2_left 0 0 3 5 (-165228431409661) false).map Grid.toRows)
private def box11982_2_gram3_left : Option (Grid 12) := box11982_2_gram3_leftRows.map Grid.ofRows
private theorem box11982_2_gram3_left_eq : splitChild? row11982Orientation.signs box11982_2_gram2_left 0 0 3 5 (-165228431409661) false = box11982_2_gram3_left := by decide +kernel

private def box11982_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram2_left 0 0 3 5 (-165228431409661) true).map Grid.toRows)
private def box11982_2_gram3_right : Option (Grid 12) := box11982_2_gram3_rightRows.map Grid.ofRows
private theorem box11982_2_gram3_right_eq : splitChild? row11982Orientation.signs box11982_2_gram2_left 0 0 3 5 (-165228431409661) true = box11982_2_gram3_right := by decide +kernel

private def box11982_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250))).map Grid.toRows)
private def box11982_2_gram4_run0 : Option (Grid 12) := box11982_2_gram4_run0Rows.map Grid.ofRows
private theorem box11982_2_gram4_run0_eq : (box11982_2_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250)) = box11982_2_gram4_run0 := by decide +kernel

private theorem box11982_2_gram4_run : box11982_2_gram3_left.bind (run row11982Orientation.signs 5 0x81707083875370323250) = box11982_2_gram4_run0 :=
  box11982_2_gram4_run0_eq

private def box11982_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram4_run0 0 0 0 5 (39396362540814) false).map Grid.toRows)
private def box11982_2_gram4_left : Option (Grid 12) := box11982_2_gram4_leftRows.map Grid.ofRows
private theorem box11982_2_gram4_left_eq : splitChild? row11982Orientation.signs box11982_2_gram4_run0 0 0 0 5 (39396362540814) false = box11982_2_gram4_left := by decide +kernel

private def box11982_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram4_run0 0 0 0 5 (39396362540814) true).map Grid.toRows)
private def box11982_2_gram4_right : Option (Grid 12) := box11982_2_gram4_rightRows.map Grid.ofRows
private theorem box11982_2_gram4_right_eq : splitChild? row11982Orientation.signs box11982_2_gram4_run0 0 0 0 5 (39396362540814) true = box11982_2_gram4_right := by decide +kernel

private def box11982_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram4_left.bind (run row11982Orientation.signs 28 0x91a4a154a18354a1a375a075a15470838753a05354a1531051a4a1838150a37551a4a154a18351328150213096b551836532703232505130))).map Grid.toRows)
private def box11982_2_gram5_run0 : Option (Grid 12) := box11982_2_gram5_run0Rows.map Grid.ofRows
private theorem box11982_2_gram5_run0_eq : (box11982_2_gram4_left.bind (run row11982Orientation.signs 28 0x91a4a154a18354a1a375a075a15470838753a05354a1531051a4a1838150a37551a4a154a18351328150213096b551836532703232505130)) = box11982_2_gram5_run0 := by decide +kernel

private theorem box11982_2_gram5_run : box11982_2_gram4_left.bind (run row11982Orientation.signs 28 0x91a4a154a18354a1a375a075a15470838753a05354a1531051a4a1838150a37551a4a154a18351328150213096b551836532703232505130) = box11982_2_gram5_run0 :=
  box11982_2_gram5_run0_eq

private def box11982_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram5_run0 0 0 3 5 (-184665186087276) false).map Grid.toRows)
private def box11982_2_gram5_left : Option (Grid 12) := box11982_2_gram5_leftRows.map Grid.ofRows
private theorem box11982_2_gram5_left_eq : splitChild? row11982Orientation.signs box11982_2_gram5_run0 0 0 3 5 (-184665186087276) false = box11982_2_gram5_left := by decide +kernel

private def box11982_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram5_run0 0 0 3 5 (-184665186087276) true).map Grid.toRows)
private def box11982_2_gram5_right : Option (Grid 12) := box11982_2_gram5_rightRows.map Grid.ofRows
private theorem box11982_2_gram5_right_eq : splitChild? row11982Orientation.signs box11982_2_gram5_run0 0 0 3 5 (-184665186087276) true = box11982_2_gram5_right := by decide +kernel

private def box11982_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram5_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram6_run0 : Option (Grid 12) := box11982_2_gram6_run0Rows.map Grid.ofRows
private theorem box11982_2_gram6_run0_eq : (box11982_2_gram5_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram6_run0 := by decide +kernel

private theorem box11982_2_gram6_run : box11982_2_gram5_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram6_run0 :=
  box11982_2_gram6_run0_eq

def box11982_2_gram6 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram6_checked : box11982_2_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram6_run (by decide +kernel)

private def box11982_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram5_right.bind (run row11982Orientation.signs 28 0xa194a9529132925192319280935090519041915091a451a4a183a25340a19041a08792869085a875a3758275a075708382738073875340a1))).map Grid.toRows)
private def box11982_2_gram7_run0 : Option (Grid 12) := box11982_2_gram7_run0Rows.map Grid.ofRows
private theorem box11982_2_gram7_run0_eq : (box11982_2_gram5_right.bind (run row11982Orientation.signs 28 0xa194a9529132925192319280935090519041915091a451a4a183a25340a19041a08792869085a875a3758275a075708382738073875340a1)) = box11982_2_gram7_run0 := by decide +kernel

private theorem box11982_2_gram7_run : box11982_2_gram5_right.bind (run row11982Orientation.signs 28 0xa194a9529132925192319280935090519041915091a451a4a183a25340a19041a08792869085a875a3758275a075708382738073875340a1) = box11982_2_gram7_run0 :=
  box11982_2_gram7_run0_eq

def box11982_2_gram7 : Tree 12 := .close 28 0xa194a9529132925192319280935090519041915091a451a4a183a25340a19041a08792869085a875a3758275a075708382738073875340a1
private theorem box11982_2_gram7_checked : box11982_2_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram7_run (by decide +kernel)

def box11982_2_gram5 : Tree 12 := .split 28 0x91a4a154a18354a1a375a075a15470838753a05354a1531051a4a1838150a37551a4a154a18351328150213096b551836532703232505130 3 5 (-184665186087276) box11982_2_gram6 box11982_2_gram7
private theorem box11982_2_gram5_checked : box11982_2_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram5_run box11982_2_gram5_left_eq box11982_2_gram5_right_eq box11982_2_gram6_checked box11982_2_gram7_checked

private def box11982_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram4_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram8_run0 : Option (Grid 12) := box11982_2_gram8_run0Rows.map Grid.ofRows
private theorem box11982_2_gram8_run0_eq : (box11982_2_gram4_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram8_run0 := by decide +kernel

private theorem box11982_2_gram8_run : box11982_2_gram4_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram8_run0 :=
  box11982_2_gram8_run0_eq

def box11982_2_gram8 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram8_checked : box11982_2_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram8_run (by decide +kernel)

def box11982_2_gram4 : Tree 12 := .split 5 0x81707083875370323250 0 5 (39396362540814) box11982_2_gram5 box11982_2_gram8
private theorem box11982_2_gram4_checked : box11982_2_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram4_run box11982_2_gram4_left_eq box11982_2_gram4_right_eq box11982_2_gram5_checked box11982_2_gram8_checked

private def box11982_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753))).map Grid.toRows)
private def box11982_2_gram9_run0 : Option (Grid 12) := box11982_2_gram9_run0Rows.map Grid.ofRows
private theorem box11982_2_gram9_run0_eq : (box11982_2_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753)) = box11982_2_gram9_run0 := by decide +kernel

private theorem box11982_2_gram9_run : box11982_2_gram3_right.bind (run row11982Orientation.signs 3 0x518381738753) = box11982_2_gram9_run0 :=
  box11982_2_gram9_run0_eq

private def box11982_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram9_run0 0 0 0 5 (39396362540814) false).map Grid.toRows)
private def box11982_2_gram9_left : Option (Grid 12) := box11982_2_gram9_leftRows.map Grid.ofRows
private theorem box11982_2_gram9_left_eq : splitChild? row11982Orientation.signs box11982_2_gram9_run0 0 0 0 5 (39396362540814) false = box11982_2_gram9_left := by decide +kernel

private def box11982_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram9_run0 0 0 0 5 (39396362540814) true).map Grid.toRows)
private def box11982_2_gram9_right : Option (Grid 12) := box11982_2_gram9_rightRows.map Grid.ofRows
private theorem box11982_2_gram9_right_eq : splitChild? row11982Orientation.signs box11982_2_gram9_run0 0 0 0 5 (39396362540814) true = box11982_2_gram9_right := by decide +kernel

private def box11982_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram9_left.bind (run row11982Orientation.signs 6 0x213092b6b276703260323250))).map Grid.toRows)
private def box11982_2_gram10_run0 : Option (Grid 12) := box11982_2_gram10_run0Rows.map Grid.ofRows
private theorem box11982_2_gram10_run0_eq : (box11982_2_gram9_left.bind (run row11982Orientation.signs 6 0x213092b6b276703260323250)) = box11982_2_gram10_run0 := by decide +kernel

private theorem box11982_2_gram10_run : box11982_2_gram9_left.bind (run row11982Orientation.signs 6 0x213092b6b276703260323250) = box11982_2_gram10_run0 :=
  box11982_2_gram10_run0_eq

private def box11982_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram10_run0 0 0 3 5 (-145394551684836) false).map Grid.toRows)
private def box11982_2_gram10_left : Option (Grid 12) := box11982_2_gram10_leftRows.map Grid.ofRows
private theorem box11982_2_gram10_left_eq : splitChild? row11982Orientation.signs box11982_2_gram10_run0 0 0 3 5 (-145394551684836) false = box11982_2_gram10_left := by decide +kernel

private def box11982_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram10_run0 0 0 3 5 (-145394551684836) true).map Grid.toRows)
private def box11982_2_gram10_right : Option (Grid 12) := box11982_2_gram10_rightRows.map Grid.ofRows
private theorem box11982_2_gram10_right_eq : splitChild? row11982Orientation.signs box11982_2_gram10_run0 0 0 3 5 (-145394551684836) true = box11982_2_gram10_right := by decide +kernel

private def box11982_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram10_left.bind (run row11982Orientation.signs 32 0x9362963232919231935091502130321092869051915021502130512032109687908591a451a4a183807381727032904197212130321091a4a18381502150928651a4a183817221309687a985a875a37582758273875332505130))).map Grid.toRows)
private def box11982_2_gram11_run0 : Option (Grid 12) := box11982_2_gram11_run0Rows.map Grid.ofRows
private theorem box11982_2_gram11_run0_eq : (box11982_2_gram10_left.bind (run row11982Orientation.signs 32 0x9362963232919231935091502130321092869051915021502130512032109687908591a451a4a183807381727032904197212130321091a4a18381502150928651a4a183817221309687a985a875a37582758273875332505130)) = box11982_2_gram11_run0 := by decide +kernel

private def box11982_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram11_run0.bind (run row11982Orientation.signs 13 0x9362963232919231935091502130321092869051915021502130))).map Grid.toRows)
private def box11982_2_gram11_run32 : Option (Grid 12) := box11982_2_gram11_run32Rows.map Grid.ofRows
private theorem box11982_2_gram11_run32_eq : (box11982_2_gram11_run0.bind (run row11982Orientation.signs 13 0x9362963232919231935091502130321092869051915021502130)) = box11982_2_gram11_run32 := by decide +kernel

private theorem box11982_2_gram11_run : box11982_2_gram10_left.bind (run row11982Orientation.signs 45 0x9362963232919231935091502130321092869051915021502130512032109687908591a451a4a183807381727032904197212130321091a4a18381502150928651a4a183817221309687a985a875a37582758273875332505130) = box11982_2_gram11_run32 :=
  run_from_eq row11982Orientation.signs 32 13 0x9362963232919231935091502130321092869051915021502130512032109687908591a451a4a183807381727032904197212130321091a4a18381502150928651a4a183817221309687a985a875a37582758273875332505130 box11982_2_gram11_run0_eq (box11982_2_gram11_run32_eq)

def box11982_2_gram11 : Tree 12 := .close 45 0x9362963232919231935091502130321092869051915021502130512032109687908591a451a4a183807381727032904197212130321091a4a18381502150928651a4a183817221309687a985a875a37582758273875332505130
private theorem box11982_2_gram11_checked : box11982_2_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram11_run (by decide +kernel)

private def box11982_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram10_right.bind (run row11982Orientation.signs 32 0x21b721b6b276b1956195916591a4a194a183b173b37281726172915276326532713261325132658072302130612032109687a985a875a375b1758273807387537053705121505130))).map Grid.toRows)
private def box11982_2_gram12_run0 : Option (Grid 12) := box11982_2_gram12_run0Rows.map Grid.ofRows
private theorem box11982_2_gram12_run0_eq : (box11982_2_gram10_right.bind (run row11982Orientation.signs 32 0x21b721b6b276b1956195916591a4a194a183b173b37281726172915276326532713261325132658072302130612032109687a985a875a375b1758273807387537053705121505130)) = box11982_2_gram12_run0 := by decide +kernel

private def box11982_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram12_run0.bind (run row11982Orientation.signs 4 0x21b721b6b276b195))).map Grid.toRows)
private def box11982_2_gram12_run32 : Option (Grid 12) := box11982_2_gram12_run32Rows.map Grid.ofRows
private theorem box11982_2_gram12_run32_eq : (box11982_2_gram12_run0.bind (run row11982Orientation.signs 4 0x21b721b6b276b195)) = box11982_2_gram12_run32 := by decide +kernel

private theorem box11982_2_gram12_run : box11982_2_gram10_right.bind (run row11982Orientation.signs 36 0x21b721b6b276b1956195916591a4a194a183b173b37281726172915276326532713261325132658072302130612032109687a985a875a375b1758273807387537053705121505130) = box11982_2_gram12_run32 :=
  run_from_eq row11982Orientation.signs 32 4 0x21b721b6b276b1956195916591a4a194a183b173b37281726172915276326532713261325132658072302130612032109687a985a875a375b1758273807387537053705121505130 box11982_2_gram12_run0_eq (box11982_2_gram12_run32_eq)

def box11982_2_gram12 : Tree 12 := .close 36 0x21b721b6b276b1956195916591a4a194a183b173b37281726172915276326532713261325132658072302130612032109687a985a875a375b1758273807387537053705121505130
private theorem box11982_2_gram12_checked : box11982_2_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram12_run (by decide +kernel)

def box11982_2_gram10 : Tree 12 := .split 6 0x213092b6b276703260323250 3 5 (-145394551684836) box11982_2_gram11 box11982_2_gram12
private theorem box11982_2_gram10_checked : box11982_2_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram10_run box11982_2_gram10_left_eq box11982_2_gram10_right_eq box11982_2_gram11_checked box11982_2_gram12_checked

private def box11982_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram9_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_2_gram13_run0 : Option (Grid 12) := box11982_2_gram13_run0Rows.map Grid.ofRows
private theorem box11982_2_gram13_run0_eq : (box11982_2_gram9_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_2_gram13_run0 := by decide +kernel

private theorem box11982_2_gram13_run : box11982_2_gram9_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_2_gram13_run0 :=
  box11982_2_gram13_run0_eq

private def box11982_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram13_run0 0 0 3 5 (-145394551684836) false).map Grid.toRows)
private def box11982_2_gram13_left : Option (Grid 12) := box11982_2_gram13_leftRows.map Grid.ofRows
private theorem box11982_2_gram13_left_eq : splitChild? row11982Orientation.signs box11982_2_gram13_run0 0 0 3 5 (-145394551684836) false = box11982_2_gram13_left := by decide +kernel

private def box11982_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram13_run0 0 0 3 5 (-145394551684836) true).map Grid.toRows)
private def box11982_2_gram13_right : Option (Grid 12) := box11982_2_gram13_rightRows.map Grid.ofRows
private theorem box11982_2_gram13_right_eq : splitChild? row11982Orientation.signs box11982_2_gram13_run0 0 0 3 5 (-145394551684836) true = box11982_2_gram13_right := by decide +kernel

private def box11982_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram13_left.bind (run row11982Orientation.signs 32 0x93212130321093a89286219596a3937192719751a941915091a451a4a183a632904181502150928691a451a4a183a673a25381509687a985a875a3758275518382738173875332505130))).map Grid.toRows)
private def box11982_2_gram14_run0 : Option (Grid 12) := box11982_2_gram14_run0Rows.map Grid.ofRows
private theorem box11982_2_gram14_run0_eq : (box11982_2_gram13_left.bind (run row11982Orientation.signs 32 0x93212130321093a89286219596a3937192719751a941915091a451a4a183a632904181502150928691a451a4a183a673a25381509687a985a875a3758275518382738173875332505130)) = box11982_2_gram14_run0 := by decide +kernel

private def box11982_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram14_run0.bind (run row11982Orientation.signs 5 0x93212130321093a89286))).map Grid.toRows)
private def box11982_2_gram14_run32 : Option (Grid 12) := box11982_2_gram14_run32Rows.map Grid.ofRows
private theorem box11982_2_gram14_run32_eq : (box11982_2_gram14_run0.bind (run row11982Orientation.signs 5 0x93212130321093a89286)) = box11982_2_gram14_run32 := by decide +kernel

private theorem box11982_2_gram14_run : box11982_2_gram13_left.bind (run row11982Orientation.signs 37 0x93212130321093a89286219596a3937192719751a941915091a451a4a183a632904181502150928691a451a4a183a673a25381509687a985a875a3758275518382738173875332505130) = box11982_2_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 5 0x93212130321093a89286219596a3937192719751a941915091a451a4a183a632904181502150928691a451a4a183a673a25381509687a985a875a3758275518382738173875332505130 box11982_2_gram14_run0_eq (box11982_2_gram14_run32_eq)

def box11982_2_gram14 : Tree 12 := .close 37 0x93212130321093a89286219596a3937192719751a941915091a451a4a183a632904181502150928691a451a4a183a673a25381509687a985a875a3758275518382738173875332505130
private theorem box11982_2_gram14_checked : box11982_2_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram14_run (by decide +kernel)

private def box11982_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram13_right.bind (run row11982Orientation.signs 16 0x9041928691a4a183518381709687a985978593857085a875a375827582738753))).map Grid.toRows)
private def box11982_2_gram15_run0 : Option (Grid 12) := box11982_2_gram15_run0Rows.map Grid.ofRows
private theorem box11982_2_gram15_run0_eq : (box11982_2_gram13_right.bind (run row11982Orientation.signs 16 0x9041928691a4a183518381709687a985978593857085a875a375827582738753)) = box11982_2_gram15_run0 := by decide +kernel

private theorem box11982_2_gram15_run : box11982_2_gram13_right.bind (run row11982Orientation.signs 16 0x9041928691a4a183518381709687a985978593857085a875a375827582738753) = box11982_2_gram15_run0 :=
  box11982_2_gram15_run0_eq

private def box11982_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram15_run0 0 0 0 5 (51217778849278) false).map Grid.toRows)
private def box11982_2_gram15_left : Option (Grid 12) := box11982_2_gram15_leftRows.map Grid.ofRows
private theorem box11982_2_gram15_left_eq : splitChild? row11982Orientation.signs box11982_2_gram15_run0 0 0 0 5 (51217778849278) false = box11982_2_gram15_left := by decide +kernel

private def box11982_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram15_run0 0 0 0 5 (51217778849278) true).map Grid.toRows)
private def box11982_2_gram15_right : Option (Grid 12) := box11982_2_gram15_rightRows.map Grid.ofRows
private theorem box11982_2_gram15_right_eq : splitChild? row11982Orientation.signs box11982_2_gram15_run0 0 0 0 5 (51217778849278) true = box11982_2_gram15_right := by decide +kernel

private def box11982_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram15_left.bind (run row11982Orientation.signs 12 0x9321935091502130321091a4a18390519150815021505130))).map Grid.toRows)
private def box11982_2_gram16_run0 : Option (Grid 12) := box11982_2_gram16_run0Rows.map Grid.ofRows
private theorem box11982_2_gram16_run0_eq : (box11982_2_gram15_left.bind (run row11982Orientation.signs 12 0x9321935091502130321091a4a18390519150815021505130)) = box11982_2_gram16_run0 := by decide +kernel

private theorem box11982_2_gram16_run : box11982_2_gram15_left.bind (run row11982Orientation.signs 12 0x9321935091502130321091a4a18390519150815021505130) = box11982_2_gram16_run0 :=
  box11982_2_gram16_run0_eq

def box11982_2_gram16 : Tree 12 := .close 12 0x9321935091502130321091a4a18390519150815021505130
private theorem box11982_2_gram16_checked : box11982_2_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram16_run (by decide +kernel)

private def box11982_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram15_right.bind (run row11982Orientation.signs 21 0x9521213051203210219591a451a4a183a9539372927197218150215091a4a18351838172325021505130))).map Grid.toRows)
private def box11982_2_gram17_run0 : Option (Grid 12) := box11982_2_gram17_run0Rows.map Grid.ofRows
private theorem box11982_2_gram17_run0_eq : (box11982_2_gram15_right.bind (run row11982Orientation.signs 21 0x9521213051203210219591a451a4a183a9539372927197218150215091a4a18351838172325021505130)) = box11982_2_gram17_run0 := by decide +kernel

private theorem box11982_2_gram17_run : box11982_2_gram15_right.bind (run row11982Orientation.signs 21 0x9521213051203210219591a451a4a183a9539372927197218150215091a4a18351838172325021505130) = box11982_2_gram17_run0 :=
  box11982_2_gram17_run0_eq

def box11982_2_gram17 : Tree 12 := .close 21 0x9521213051203210219591a451a4a183a9539372927197218150215091a4a18351838172325021505130
private theorem box11982_2_gram17_checked : box11982_2_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram17_run (by decide +kernel)

def box11982_2_gram15 : Tree 12 := .split 16 0x9041928691a4a183518381709687a985978593857085a875a375827582738753 0 5 (51217778849278) box11982_2_gram16 box11982_2_gram17
private theorem box11982_2_gram15_checked : box11982_2_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram15_run box11982_2_gram15_left_eq box11982_2_gram15_right_eq box11982_2_gram16_checked box11982_2_gram17_checked

def box11982_2_gram13 : Tree 12 := .split 1 0x9085 3 5 (-145394551684836) box11982_2_gram14 box11982_2_gram15
private theorem box11982_2_gram13_checked : box11982_2_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram13_run box11982_2_gram13_left_eq box11982_2_gram13_right_eq box11982_2_gram14_checked box11982_2_gram15_checked

def box11982_2_gram9 : Tree 12 := .split 3 0x518381738753 0 5 (39396362540814) box11982_2_gram10 box11982_2_gram13
private theorem box11982_2_gram9_checked : box11982_2_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram9_run box11982_2_gram9_left_eq box11982_2_gram9_right_eq box11982_2_gram10_checked box11982_2_gram13_checked

def box11982_2_gram3 : Tree 12 := .split 0 0x0 3 5 (-165228431409661) box11982_2_gram4 box11982_2_gram9
private theorem box11982_2_gram3_checked : box11982_2_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram3_run box11982_2_gram3_left_eq box11982_2_gram3_right_eq box11982_2_gram4_checked box11982_2_gram9_checked

private theorem box11982_2_gram18_run : box11982_2_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram2_right

private def box11982_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram2_right 0 0 3 5 (-160133894072870) false).map Grid.toRows)
private def box11982_2_gram18_left : Option (Grid 12) := box11982_2_gram18_leftRows.map Grid.ofRows
private theorem box11982_2_gram18_left_eq : splitChild? row11982Orientation.signs box11982_2_gram2_right 0 0 3 5 (-160133894072870) false = box11982_2_gram18_left := by decide +kernel

private def box11982_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram2_right 0 0 3 5 (-160133894072870) true).map Grid.toRows)
private def box11982_2_gram18_right : Option (Grid 12) := box11982_2_gram18_rightRows.map Grid.ofRows
private theorem box11982_2_gram18_right_eq : splitChild? row11982Orientation.signs box11982_2_gram2_right 0 0 3 5 (-160133894072870) true = box11982_2_gram18_right := by decide +kernel

private def box11982_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram18_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram19_run0 : Option (Grid 12) := box11982_2_gram19_run0Rows.map Grid.ofRows
private theorem box11982_2_gram19_run0_eq : (box11982_2_gram18_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram19_run0 := by decide +kernel

private theorem box11982_2_gram19_run : box11982_2_gram18_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram19_run0 :=
  box11982_2_gram19_run0_eq

def box11982_2_gram19 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram19_checked : box11982_2_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram19_run (by decide +kernel)

private theorem box11982_2_gram20_run : box11982_2_gram18_right.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram18_right :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram18_right

private def box11982_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram18_right 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11982_2_gram20_left : Option (Grid 12) := box11982_2_gram20_leftRows.map Grid.ofRows
private theorem box11982_2_gram20_left_eq : splitChild? row11982Orientation.signs box11982_2_gram18_right 0 0 0 5 (86682027774670) false = box11982_2_gram20_left := by decide +kernel

private def box11982_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram18_right 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11982_2_gram20_right : Option (Grid 12) := box11982_2_gram20_rightRows.map Grid.ofRows
private theorem box11982_2_gram20_right_eq : splitChild? row11982Orientation.signs box11982_2_gram18_right 0 0 0 5 (86682027774670) true = box11982_2_gram20_right := by decide +kernel

private def box11982_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram20_left.bind (run row11982Orientation.signs 3 0x92b6b2765130))).map Grid.toRows)
private def box11982_2_gram21_run0 : Option (Grid 12) := box11982_2_gram21_run0Rows.map Grid.ofRows
private theorem box11982_2_gram21_run0_eq : (box11982_2_gram20_left.bind (run row11982Orientation.signs 3 0x92b6b2765130)) = box11982_2_gram21_run0 := by decide +kernel

private theorem box11982_2_gram21_run : box11982_2_gram20_left.bind (run row11982Orientation.signs 3 0x92b6b2765130) = box11982_2_gram21_run0 :=
  box11982_2_gram21_run0_eq

private def box11982_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram21_run0 0 0 3 5 (-142847283016440) false).map Grid.toRows)
private def box11982_2_gram21_left : Option (Grid 12) := box11982_2_gram21_leftRows.map Grid.ofRows
private theorem box11982_2_gram21_left_eq : splitChild? row11982Orientation.signs box11982_2_gram21_run0 0 0 3 5 (-142847283016440) false = box11982_2_gram21_left := by decide +kernel

private def box11982_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram21_run0 0 0 3 5 (-142847283016440) true).map Grid.toRows)
private def box11982_2_gram21_right : Option (Grid 12) := box11982_2_gram21_rightRows.map Grid.ofRows
private theorem box11982_2_gram21_right_eq : splitChild? row11982Orientation.signs box11982_2_gram21_run0 0 0 3 5 (-142847283016440) true = box11982_2_gram21_right := by decide +kernel

private def box11982_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram21_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram22_run0 : Option (Grid 12) := box11982_2_gram22_run0Rows.map Grid.ofRows
private theorem box11982_2_gram22_run0_eq : (box11982_2_gram21_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram22_run0 := by decide +kernel

private theorem box11982_2_gram22_run : box11982_2_gram21_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram22_run0 :=
  box11982_2_gram22_run0_eq

def box11982_2_gram22 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram22_checked : box11982_2_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram22_run (by decide +kernel)

private def box11982_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram21_right.bind (run row11982Orientation.signs 21 0x973197219321215032109286219591a451a4a183817021509687a985a875a37582758273807387537053))).map Grid.toRows)
private def box11982_2_gram23_run0 : Option (Grid 12) := box11982_2_gram23_run0Rows.map Grid.ofRows
private theorem box11982_2_gram23_run0_eq : (box11982_2_gram21_right.bind (run row11982Orientation.signs 21 0x973197219321215032109286219591a451a4a183817021509687a985a875a37582758273807387537053)) = box11982_2_gram23_run0 := by decide +kernel

private theorem box11982_2_gram23_run : box11982_2_gram21_right.bind (run row11982Orientation.signs 21 0x973197219321215032109286219591a451a4a183817021509687a985a875a37582758273807387537053) = box11982_2_gram23_run0 :=
  box11982_2_gram23_run0_eq

def box11982_2_gram23 : Tree 12 := .close 21 0x973197219321215032109286219591a451a4a183817021509687a985a875a37582758273807387537053
private theorem box11982_2_gram23_checked : box11982_2_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram23_run (by decide +kernel)

def box11982_2_gram21 : Tree 12 := .split 3 0x92b6b2765130 3 5 (-142847283016440) box11982_2_gram22 box11982_2_gram23
private theorem box11982_2_gram21_checked : box11982_2_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram21_run box11982_2_gram21_left_eq box11982_2_gram21_right_eq box11982_2_gram22_checked box11982_2_gram23_checked

private def box11982_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram20_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram24_run0 : Option (Grid 12) := box11982_2_gram24_run0Rows.map Grid.ofRows
private theorem box11982_2_gram24_run0_eq : (box11982_2_gram20_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram24_run0 := by decide +kernel

private theorem box11982_2_gram24_run : box11982_2_gram20_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram24_run0 :=
  box11982_2_gram24_run0_eq

def box11982_2_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram24_checked : box11982_2_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram24_run (by decide +kernel)

def box11982_2_gram20 : Tree 12 := .split 0 0x0 0 5 (86682027774670) box11982_2_gram21 box11982_2_gram24
private theorem box11982_2_gram20_checked : box11982_2_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram20_run box11982_2_gram20_left_eq box11982_2_gram20_right_eq box11982_2_gram21_checked box11982_2_gram24_checked

def box11982_2_gram18 : Tree 12 := .split 0 0x0 3 5 (-160133894072870) box11982_2_gram19 box11982_2_gram20
private theorem box11982_2_gram18_checked : box11982_2_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram18_run box11982_2_gram18_left_eq box11982_2_gram18_right_eq box11982_2_gram19_checked box11982_2_gram20_checked

def box11982_2_gram2 : Tree 12 := .split 0 0x0 0 5 (63039195157742) box11982_2_gram3 box11982_2_gram18
private theorem box11982_2_gram2_checked : box11982_2_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram2_run box11982_2_gram2_left_eq box11982_2_gram2_right_eq box11982_2_gram3_checked box11982_2_gram18_checked

private def box11982_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram1_right.bind (run row11982Orientation.signs 1 0x9375))).map Grid.toRows)
private def box11982_2_gram25_run0 : Option (Grid 12) := box11982_2_gram25_run0Rows.map Grid.ofRows
private theorem box11982_2_gram25_run0_eq : (box11982_2_gram1_right.bind (run row11982Orientation.signs 1 0x9375)) = box11982_2_gram25_run0 := by decide +kernel

private theorem box11982_2_gram25_run : box11982_2_gram1_right.bind (run row11982Orientation.signs 1 0x9375) = box11982_2_gram25_run0 :=
  box11982_2_gram25_run0_eq

private def box11982_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_run0 0 0 0 5 (63039195157742) false).map Grid.toRows)
private def box11982_2_gram25_left : Option (Grid 12) := box11982_2_gram25_leftRows.map Grid.ofRows
private theorem box11982_2_gram25_left_eq : splitChild? row11982Orientation.signs box11982_2_gram25_run0 0 0 0 5 (63039195157742) false = box11982_2_gram25_left := by decide +kernel

private def box11982_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_run0 0 0 0 5 (63039195157742) true).map Grid.toRows)
private def box11982_2_gram25_right : Option (Grid 12) := box11982_2_gram25_rightRows.map Grid.ofRows
private theorem box11982_2_gram25_right_eq : splitChild? row11982Orientation.signs box11982_2_gram25_run0 0 0 0 5 (63039195157742) true = box11982_2_gram25_right := by decide +kernel

private theorem box11982_2_gram26_run : box11982_2_gram25_left.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram25_left :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram25_left

private def box11982_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_left 0 0 3 5 (-85892912510359) false).map Grid.toRows)
private def box11982_2_gram26_left : Option (Grid 12) := box11982_2_gram26_leftRows.map Grid.ofRows
private theorem box11982_2_gram26_left_eq : splitChild? row11982Orientation.signs box11982_2_gram25_left 0 0 3 5 (-85892912510359) false = box11982_2_gram26_left := by decide +kernel

private def box11982_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_left 0 0 3 5 (-85892912510359) true).map Grid.toRows)
private def box11982_2_gram26_right : Option (Grid 12) := box11982_2_gram26_rightRows.map Grid.ofRows
private theorem box11982_2_gram26_right_eq : splitChild? row11982Orientation.signs box11982_2_gram25_left 0 0 3 5 (-85892912510359) true = box11982_2_gram26_right := by decide +kernel

private def box11982_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753))).map Grid.toRows)
private def box11982_2_gram27_run0 : Option (Grid 12) := box11982_2_gram27_run0Rows.map Grid.ofRows
private theorem box11982_2_gram27_run0_eq : (box11982_2_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753)) = box11982_2_gram27_run0 := by decide +kernel

private theorem box11982_2_gram27_run : box11982_2_gram26_left.bind (run row11982Orientation.signs 6 0xb26396877085b375a3758753) = box11982_2_gram27_run0 :=
  box11982_2_gram27_run0_eq

private def box11982_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram27_run0 0 0 0 5 (39396362540814) false).map Grid.toRows)
private def box11982_2_gram27_left : Option (Grid 12) := box11982_2_gram27_leftRows.map Grid.ofRows
private theorem box11982_2_gram27_left_eq : splitChild? row11982Orientation.signs box11982_2_gram27_run0 0 0 0 5 (39396362540814) false = box11982_2_gram27_left := by decide +kernel

private def box11982_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram27_run0 0 0 0 5 (39396362540814) true).map Grid.toRows)
private def box11982_2_gram27_right : Option (Grid 12) := box11982_2_gram27_rightRows.map Grid.ofRows
private theorem box11982_2_gram27_right_eq : splitChild? row11982Orientation.signs box11982_2_gram27_run0 0 0 0 5 (39396362540814) true = box11982_2_gram27_right := by decide +kernel

private def box11982_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram27_left.bind (run row11982Orientation.signs 24 0xa194a983a183915081505130512090b5936590655183b073658081302130652080737053607270626032327090857085))).map Grid.toRows)
private def box11982_2_gram28_run0 : Option (Grid 12) := box11982_2_gram28_run0Rows.map Grid.ofRows
private theorem box11982_2_gram28_run0_eq : (box11982_2_gram27_left.bind (run row11982Orientation.signs 24 0xa194a983a183915081505130512090b5936590655183b073658081302130652080737053607270626032327090857085)) = box11982_2_gram28_run0 := by decide +kernel

private theorem box11982_2_gram28_run : box11982_2_gram27_left.bind (run row11982Orientation.signs 24 0xa194a983a183915081505130512090b5936590655183b073658081302130652080737053607270626032327090857085) = box11982_2_gram28_run0 :=
  box11982_2_gram28_run0_eq

def box11982_2_gram28 : Tree 12 := .close 24 0xa194a983a183915081505130512090b5936590655183b073658081302130652080737053607270626032327090857085
private theorem box11982_2_gram28_checked : box11982_2_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram28_run (by decide +kernel)

private theorem box11982_2_gram29_run : box11982_2_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram27_right

private def box11982_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram27_right 0 0 3 5 (-105726792235185) false).map Grid.toRows)
private def box11982_2_gram29_left : Option (Grid 12) := box11982_2_gram29_leftRows.map Grid.ofRows
private theorem box11982_2_gram29_left_eq : splitChild? row11982Orientation.signs box11982_2_gram27_right 0 0 3 5 (-105726792235185) false = box11982_2_gram29_left := by decide +kernel

private def box11982_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram27_right 0 0 3 5 (-105726792235185) true).map Grid.toRows)
private def box11982_2_gram29_right : Option (Grid 12) := box11982_2_gram29_rightRows.map Grid.ofRows
private theorem box11982_2_gram29_right_eq : splitChild? row11982Orientation.signs box11982_2_gram27_right 0 0 3 5 (-105726792235185) true = box11982_2_gram29_right := by decide +kernel

private def box11982_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram29_left.bind (run row11982Orientation.signs 28 0xa194a983a18391529271815021505130213092b6b276936591a4a983a18351836580813097859385a875a375817380738753705360323250))).map Grid.toRows)
private def box11982_2_gram30_run0 : Option (Grid 12) := box11982_2_gram30_run0Rows.map Grid.ofRows
private theorem box11982_2_gram30_run0_eq : (box11982_2_gram29_left.bind (run row11982Orientation.signs 28 0xa194a983a18391529271815021505130213092b6b276936591a4a983a18351836580813097859385a875a375817380738753705360323250)) = box11982_2_gram30_run0 := by decide +kernel

private theorem box11982_2_gram30_run : box11982_2_gram29_left.bind (run row11982Orientation.signs 28 0xa194a983a18391529271815021505130213092b6b276936591a4a983a18351836580813097859385a875a375817380738753705360323250) = box11982_2_gram30_run0 :=
  box11982_2_gram30_run0_eq

def box11982_2_gram30 : Tree 12 := .close 28 0xa194a983a18391529271815021505130213092b6b276936591a4a983a18351836580813097859385a875a375817380738753705360323250
private theorem box11982_2_gram30_checked : box11982_2_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram30_run (by decide +kernel)

private def box11982_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram29_right.bind (run row11982Orientation.signs 20 0xa194a98391727230a130213092b6b276327697859385a085a875a3759375a0757683807387537053))).map Grid.toRows)
private def box11982_2_gram31_run0 : Option (Grid 12) := box11982_2_gram31_run0Rows.map Grid.ofRows
private theorem box11982_2_gram31_run0_eq : (box11982_2_gram29_right.bind (run row11982Orientation.signs 20 0xa194a98391727230a130213092b6b276327697859385a085a875a3759375a0757683807387537053)) = box11982_2_gram31_run0 := by decide +kernel

private theorem box11982_2_gram31_run : box11982_2_gram29_right.bind (run row11982Orientation.signs 20 0xa194a98391727230a130213092b6b276327697859385a085a875a3759375a0757683807387537053) = box11982_2_gram31_run0 :=
  box11982_2_gram31_run0_eq

def box11982_2_gram31 : Tree 12 := .close 20 0xa194a98391727230a130213092b6b276327697859385a085a875a3759375a0757683807387537053
private theorem box11982_2_gram31_checked : box11982_2_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram29_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram31_run (by decide +kernel)

def box11982_2_gram29 : Tree 12 := .split 0 0x0 3 5 (-105726792235185) box11982_2_gram30 box11982_2_gram31
private theorem box11982_2_gram29_checked : box11982_2_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram29_run box11982_2_gram29_left_eq box11982_2_gram29_right_eq box11982_2_gram30_checked box11982_2_gram31_checked

def box11982_2_gram27 : Tree 12 := .split 6 0xb26396877085b375a3758753 0 5 (39396362540814) box11982_2_gram28 box11982_2_gram29
private theorem box11982_2_gram27_checked : box11982_2_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram27_run box11982_2_gram27_left_eq box11982_2_gram27_right_eq box11982_2_gram28_checked box11982_2_gram29_checked

private def box11982_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram26_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_2_gram32_run0 : Option (Grid 12) := box11982_2_gram32_run0Rows.map Grid.ofRows
private theorem box11982_2_gram32_run0_eq : (box11982_2_gram26_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_2_gram32_run0 := by decide +kernel

private theorem box11982_2_gram32_run : box11982_2_gram26_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_2_gram32_run0 :=
  box11982_2_gram32_run0_eq

def box11982_2_gram32 : Tree 12 := .close 2 0x96878753
private theorem box11982_2_gram32_checked : box11982_2_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram32_run (by decide +kernel)

def box11982_2_gram26 : Tree 12 := .split 0 0x0 3 5 (-85892912510359) box11982_2_gram27 box11982_2_gram32
private theorem box11982_2_gram26_checked : box11982_2_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram26_run box11982_2_gram26_left_eq box11982_2_gram26_right_eq box11982_2_gram27_checked box11982_2_gram32_checked

private theorem box11982_2_gram33_run : box11982_2_gram25_right.bind (run row11982Orientation.signs 0 0x0) = box11982_2_gram25_right :=
  run_from_zero row11982Orientation.signs 0 box11982_2_gram25_right

private def box11982_2_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_right 0 0 3 5 (-85892912510359) false).map Grid.toRows)
private def box11982_2_gram33_left : Option (Grid 12) := box11982_2_gram33_leftRows.map Grid.ofRows
private theorem box11982_2_gram33_left_eq : splitChild? row11982Orientation.signs box11982_2_gram25_right 0 0 3 5 (-85892912510359) false = box11982_2_gram33_left := by decide +kernel

private def box11982_2_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram25_right 0 0 3 5 (-85892912510359) true).map Grid.toRows)
private def box11982_2_gram33_right : Option (Grid 12) := box11982_2_gram33_rightRows.map Grid.ofRows
private theorem box11982_2_gram33_right_eq : splitChild? row11982Orientation.signs box11982_2_gram25_right 0 0 3 5 (-85892912510359) true = box11982_2_gram33_right := by decide +kernel

private def box11982_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753))).map Grid.toRows)
private def box11982_2_gram34_run0 : Option (Grid 12) := box11982_2_gram34_run0Rows.map Grid.ofRows
private theorem box11982_2_gram34_run0_eq : (box11982_2_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753)) = box11982_2_gram34_run0 := by decide +kernel

private theorem box11982_2_gram34_run : box11982_2_gram33_left.bind (run row11982Orientation.signs 4 0xb2639687b3758753) = box11982_2_gram34_run0 :=
  box11982_2_gram34_run0_eq

private def box11982_2_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram34_run0 0 0 0 5 (86682027774670) false).map Grid.toRows)
private def box11982_2_gram34_left : Option (Grid 12) := box11982_2_gram34_leftRows.map Grid.ofRows
private theorem box11982_2_gram34_left_eq : splitChild? row11982Orientation.signs box11982_2_gram34_run0 0 0 0 5 (86682027774670) false = box11982_2_gram34_left := by decide +kernel

private def box11982_2_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram34_run0 0 0 0 5 (86682027774670) true).map Grid.toRows)
private def box11982_2_gram34_right : Option (Grid 12) := box11982_2_gram34_rightRows.map Grid.ofRows
private theorem box11982_2_gram34_right_eq : splitChild? row11982Orientation.signs box11982_2_gram34_run0 0 0 0 5 (86682027774670) true = box11982_2_gram34_right := by decide +kernel

private def box11982_2_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram34_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram35_run0 : Option (Grid 12) := box11982_2_gram35_run0Rows.map Grid.ofRows
private theorem box11982_2_gram35_run0_eq : (box11982_2_gram34_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram35_run0 := by decide +kernel

private theorem box11982_2_gram35_run : box11982_2_gram34_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram35_run0 :=
  box11982_2_gram35_run0_eq

private def box11982_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram35_run0 0 0 3 5 (-105726792235185) false).map Grid.toRows)
private def box11982_2_gram35_left : Option (Grid 12) := box11982_2_gram35_leftRows.map Grid.ofRows
private theorem box11982_2_gram35_left_eq : splitChild? row11982Orientation.signs box11982_2_gram35_run0 0 0 3 5 (-105726792235185) false = box11982_2_gram35_left := by decide +kernel

private def box11982_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram35_run0 0 0 3 5 (-105726792235185) true).map Grid.toRows)
private def box11982_2_gram35_right : Option (Grid 12) := box11982_2_gram35_rightRows.map Grid.ofRows
private theorem box11982_2_gram35_right_eq : splitChild? row11982Orientation.signs box11982_2_gram35_run0 0 0 3 5 (-105726792235185) true = box11982_2_gram35_right := by decide +kernel

private def box11982_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram35_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219791a4a983a18391728170213092b6b276978593857085a875a375875376323250))).map Grid.toRows)
private def box11982_2_gram36_run0 : Option (Grid 12) := box11982_2_gram36_run0Rows.map Grid.ofRows
private theorem box11982_2_gram36_run0_eq : (box11982_2_gram35_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219791a4a983a18391728170213092b6b276978593857085a875a375875376323250)) = box11982_2_gram36_run0 := by decide +kernel

private theorem box11982_2_gram36_run : box11982_2_gram35_left.bind (run row11982Orientation.signs 22 0x97319721932121303210219791a4a983a18391728170213092b6b276978593857085a875a375875376323250) = box11982_2_gram36_run0 :=
  box11982_2_gram36_run0_eq

def box11982_2_gram36 : Tree 12 := .close 22 0x97319721932121303210219791a4a983a18391728170213092b6b276978593857085a875a375875376323250
private theorem box11982_2_gram36_checked : box11982_2_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram35_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram36_run (by decide +kernel)

private def box11982_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a07591a4a194a173a953a05370539172213092b6b2763276978593857085a3759375768351738753))).map Grid.toRows)
private def box11982_2_gram37_run0 : Option (Grid 12) := box11982_2_gram37_run0Rows.map Grid.ofRows
private theorem box11982_2_gram37_run0_eq : (box11982_2_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a07591a4a194a173a953a05370539172213092b6b2763276978593857085a3759375768351738753)) = box11982_2_gram37_run0 := by decide +kernel

private theorem box11982_2_gram37_run : box11982_2_gram35_right.bind (run row11982Orientation.signs 23 0xa15051a75197a07591a4a194a173a953a05370539172213092b6b2763276978593857085a3759375768351738753) = box11982_2_gram37_run0 :=
  box11982_2_gram37_run0_eq

def box11982_2_gram37 : Tree 12 := .close 23 0xa15051a75197a07591a4a194a173a953a05370539172213092b6b2763276978593857085a3759375768351738753
private theorem box11982_2_gram37_checked : box11982_2_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram35_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram37_run (by decide +kernel)

def box11982_2_gram35 : Tree 12 := .split 1 0x5130 3 5 (-105726792235185) box11982_2_gram36 box11982_2_gram37
private theorem box11982_2_gram35_checked : box11982_2_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram34_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram35_run box11982_2_gram35_left_eq box11982_2_gram35_right_eq box11982_2_gram36_checked box11982_2_gram37_checked

private def box11982_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580))).map Grid.toRows)
private def box11982_2_gram38_run0 : Option (Grid 12) := box11982_2_gram38_run0Rows.map Grid.ofRows
private theorem box11982_2_gram38_run0_eq : (box11982_2_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580)) = box11982_2_gram38_run0 := by decide +kernel

private theorem box11982_2_gram38_run : box11982_2_gram34_right.bind (run row11982Orientation.signs 3 0x613060526580) = box11982_2_gram38_run0 :=
  box11982_2_gram38_run0_eq

private def box11982_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram38_run0 0 0 3 5 (-105726792235185) false).map Grid.toRows)
private def box11982_2_gram38_left : Option (Grid 12) := box11982_2_gram38_leftRows.map Grid.ofRows
private theorem box11982_2_gram38_left_eq : splitChild? row11982Orientation.signs box11982_2_gram38_run0 0 0 3 5 (-105726792235185) false = box11982_2_gram38_left := by decide +kernel

private def box11982_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram38_run0 0 0 3 5 (-105726792235185) true).map Grid.toRows)
private def box11982_2_gram38_right : Option (Grid 12) := box11982_2_gram38_rightRows.map Grid.ofRows
private theorem box11982_2_gram38_right_eq : splitChild? row11982Orientation.signs box11982_2_gram38_run0 0 0 3 5 (-105726792235185) true = box11982_2_gram38_right := by decide +kernel

private def box11982_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1839172817092b6b27697859385a875a375875370537632325021505130))).map Grid.toRows)
private def box11982_2_gram39_run0 : Option (Grid 12) := box11982_2_gram39_run0Rows.map Grid.ofRows
private theorem box11982_2_gram39_run0_eq : (box11982_2_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1839172817092b6b27697859385a875a375875370537632325021505130)) = box11982_2_gram39_run0 := by decide +kernel

private theorem box11982_2_gram39_run : box11982_2_gram38_left.bind (run row11982Orientation.signs 22 0x61986197819591a451a4a194a983a1839172817092b6b27697859385a875a375875370537632325021505130) = box11982_2_gram39_run0 :=
  box11982_2_gram39_run0_eq

def box11982_2_gram39 : Tree 12 := .close 22 0x61986197819591a451a4a194a983a1839172817092b6b27697859385a875a375875370537632325021505130
private theorem box11982_2_gram39_checked : box11982_2_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram38_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram39_run (by decide +kernel)

private def box11982_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram38_right.bind (run row11982Orientation.signs 17 0xa194a983a18391728170213092b6b276327697859385a875a3759375768387537053))).map Grid.toRows)
private def box11982_2_gram40_run0 : Option (Grid 12) := box11982_2_gram40_run0Rows.map Grid.ofRows
private theorem box11982_2_gram40_run0_eq : (box11982_2_gram38_right.bind (run row11982Orientation.signs 17 0xa194a983a18391728170213092b6b276327697859385a875a3759375768387537053)) = box11982_2_gram40_run0 := by decide +kernel

private theorem box11982_2_gram40_run : box11982_2_gram38_right.bind (run row11982Orientation.signs 17 0xa194a983a18391728170213092b6b276327697859385a875a3759375768387537053) = box11982_2_gram40_run0 :=
  box11982_2_gram40_run0_eq

def box11982_2_gram40 : Tree 12 := .close 17 0xa194a983a18391728170213092b6b276327697859385a875a3759375768387537053
private theorem box11982_2_gram40_checked : box11982_2_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram38_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram40_run (by decide +kernel)

def box11982_2_gram38 : Tree 12 := .split 3 0x613060526580 3 5 (-105726792235185) box11982_2_gram39 box11982_2_gram40
private theorem box11982_2_gram38_checked : box11982_2_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram34_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram38_run box11982_2_gram38_left_eq box11982_2_gram38_right_eq box11982_2_gram39_checked box11982_2_gram40_checked

def box11982_2_gram34 : Tree 12 := .split 4 0xb2639687b3758753 0 5 (86682027774670) box11982_2_gram35 box11982_2_gram38
private theorem box11982_2_gram34_checked : box11982_2_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram33_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram34_run box11982_2_gram34_left_eq box11982_2_gram34_right_eq box11982_2_gram35_checked box11982_2_gram38_checked

private def box11982_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram33_right.bind (run row11982Orientation.signs 2 0x96878753))).map Grid.toRows)
private def box11982_2_gram41_run0 : Option (Grid 12) := box11982_2_gram41_run0Rows.map Grid.ofRows
private theorem box11982_2_gram41_run0_eq : (box11982_2_gram33_right.bind (run row11982Orientation.signs 2 0x96878753)) = box11982_2_gram41_run0 := by decide +kernel

private theorem box11982_2_gram41_run : box11982_2_gram33_right.bind (run row11982Orientation.signs 2 0x96878753) = box11982_2_gram41_run0 :=
  box11982_2_gram41_run0_eq

def box11982_2_gram41 : Tree 12 := .close 2 0x96878753
private theorem box11982_2_gram41_checked : box11982_2_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram33_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram41_run (by decide +kernel)

def box11982_2_gram33 : Tree 12 := .split 0 0x0 3 5 (-85892912510359) box11982_2_gram34 box11982_2_gram41
private theorem box11982_2_gram33_checked : box11982_2_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram25_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram33_run box11982_2_gram33_left_eq box11982_2_gram33_right_eq box11982_2_gram34_checked box11982_2_gram41_checked

def box11982_2_gram25 : Tree 12 := .split 1 0x9375 0 5 (63039195157742) box11982_2_gram26 box11982_2_gram33
private theorem box11982_2_gram25_checked : box11982_2_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram25_run box11982_2_gram25_left_eq box11982_2_gram25_right_eq box11982_2_gram26_checked box11982_2_gram33_checked

def box11982_2_gram1 : Tree 12 := .split 0 0x0 3 5 (-125560671960010) box11982_2_gram2 box11982_2_gram25
private theorem box11982_2_gram1_checked : box11982_2_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_2_gram1_run box11982_2_gram1_left_eq box11982_2_gram1_right_eq box11982_2_gram2_checked box11982_2_gram25_checked

private def box11982_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750))).map Grid.toRows)
private def box11982_2_gram42_run0 : Option (Grid 12) := box11982_2_gram42_run0Rows.map Grid.ofRows
private theorem box11982_2_gram42_run0_eq : (box11982_2_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750)) = box11982_2_gram42_run0 := by decide +kernel

private theorem box11982_2_gram42_run : box11982_2_gram0_right.bind (run row11982Orientation.signs 6 0x816361309687605265808750) = box11982_2_gram42_run0 :=
  box11982_2_gram42_run0_eq

private def box11982_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram42_run0 0 0 3 5 (-105177638491964) false).map Grid.toRows)
private def box11982_2_gram42_left : Option (Grid 12) := box11982_2_gram42_leftRows.map Grid.ofRows
private theorem box11982_2_gram42_left_eq : splitChild? row11982Orientation.signs box11982_2_gram42_run0 0 0 3 5 (-105177638491964) false = box11982_2_gram42_left := by decide +kernel

private def box11982_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_2_gram42_run0 0 0 3 5 (-105177638491964) true).map Grid.toRows)
private def box11982_2_gram42_right : Option (Grid 12) := box11982_2_gram42_rightRows.map Grid.ofRows
private theorem box11982_2_gram42_right_eq : splitChild? row11982Orientation.signs box11982_2_gram42_run0 0 0 3 5 (-105177638491964) true = box11982_2_gram42_right := by decide +kernel

private def box11982_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram42_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_2_gram43_run0 : Option (Grid 12) := box11982_2_gram43_run0Rows.map Grid.ofRows
private theorem box11982_2_gram43_run0_eq : (box11982_2_gram42_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_2_gram43_run0 := by decide +kernel

private theorem box11982_2_gram43_run : box11982_2_gram42_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_2_gram43_run0 :=
  box11982_2_gram43_run0_eq

def box11982_2_gram43 : Tree 12 := .close 1 0x5130
private theorem box11982_2_gram43_checked : box11982_2_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_2_gram43_run (by decide +kernel)

private def box11982_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_2_gram42_right.bind (run row11982Orientation.signs 19 0x61986197968791a49783a183a9539172213053a892b6b2763276978576859385a87593758753))).map Grid.toRows)
private def box11982_2_gram44_run0 : Option (Grid 12) := box11982_2_gram44_run0Rows.map Grid.ofRows
private theorem box11982_2_gram44_run0_eq : (box11982_2_gram42_right.bind (run row11982Orientation.signs 19 0x61986197968791a49783a183a9539172213053a892b6b2763276978576859385a87593758753)) = box11982_2_gram44_run0 := by decide +kernel

private theorem box11982_2_gram44_run : box11982_2_gram42_right.bind (run row11982Orientation.signs 19 0x61986197968791a49783a183a9539172213053a892b6b2763276978576859385a87593758753) = box11982_2_gram44_run0 :=
  box11982_2_gram44_run0_eq

def box11982_2_gram44 : Tree 12 := .close 19 0x61986197968791a49783a183a9539172213053a892b6b2763276978576859385a87593758753
private theorem box11982_2_gram44_checked : box11982_2_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_2_gram44_run (by decide +kernel)

def box11982_2_gram42 : Tree 12 := .split 6 0x816361309687605265808750 3 5 (-105177638491964) box11982_2_gram43 box11982_2_gram44
private theorem box11982_2_gram42_checked : box11982_2_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box11982_2_gram42_run box11982_2_gram42_left_eq box11982_2_gram42_right_eq box11982_2_gram43_checked box11982_2_gram44_checked

def box11982_2_gram0 : Tree 12 := .split 6 0x92b5b263b37253a8b2634031 0 5 (110324860391599) box11982_2_gram1 box11982_2_gram42
private theorem box11982_2_gram0_checked : box11982_2_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_2_start = true :=
  Tree.checkToFrom_split_eq box11982_2_gram0_run box11982_2_gram0_left_eq box11982_2_gram0_right_eq box11982_2_gram1_checked box11982_2_gram42_checked

def box11982_2 : CoherenceTree 12 := .box box11982_2_gram0

theorem box11982_2_checked : box11982_2.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11982_2_gram0)
    box11982_2_start_eq box11982_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
