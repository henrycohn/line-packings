module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box05.Bounds

/-! # Gram checks for row 23791 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram0_left.bind (run row23791Orientation.signs 9 0x925370828061321061522130321021303210))).map Grid.toRows)
private def box23791_5_gram1_run0 : Option (Grid 12) := box23791_5_gram1_run0Rows.map Grid.ofRows
private theorem box23791_5_gram1_run0_eq : (box23791_5_gram0_left.bind (run row23791Orientation.signs 9 0x925370828061321061522130321021303210)) = box23791_5_gram1_run0 := by decide +kernel

private theorem box23791_5_gram1_run : box23791_5_gram0_left.bind (run row23791Orientation.signs 9 0x925370828061321061522130321021303210) = box23791_5_gram1_run0 :=
  box23791_5_gram1_run0_eq

private def box23791_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram1_run0 0 0 0 7 (75026523568288) false).map Grid.toRows)
private def box23791_5_gram1_left : Option (Grid 12) := box23791_5_gram1_leftRows.map Grid.ofRows
private theorem box23791_5_gram1_left_eq : splitChild? row23791Orientation.signs box23791_5_gram1_run0 0 0 0 7 (75026523568288) false = box23791_5_gram1_left := by decide +kernel

private def box23791_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram1_run0 0 0 0 7 (75026523568288) true).map Grid.toRows)
private def box23791_5_gram1_right : Option (Grid 12) := box23791_5_gram1_rightRows.map Grid.ofRows
private theorem box23791_5_gram1_right_eq : splitChild? row23791Orientation.signs box23791_5_gram1_run0 0 0 0 7 (75026523568288) true = box23791_5_gram1_right := by decide +kernel

private def box23791_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram1_left.bind (run row23791Orientation.signs 32 0x61a7a697a176617571b4b1847562a162615284b184709760716021307620a697a2979276b1846072706287617690718084709760807276818761975076207120))).map Grid.toRows)
private def box23791_5_gram2_run0 : Option (Grid 12) := box23791_5_gram2_run0Rows.map Grid.ofRows
private theorem box23791_5_gram2_run0_eq : (box23791_5_gram1_left.bind (run row23791Orientation.signs 32 0x61a7a697a176617571b4b1847562a162615284b184709760716021307620a697a2979276b1846072706287617690718084709760807276818761975076207120)) = box23791_5_gram2_run0 := by decide +kernel

private theorem box23791_5_gram2_run : box23791_5_gram1_left.bind (run row23791Orientation.signs 32 0x61a7a697a176617571b4b1847562a162615284b184709760716021307620a697a2979276b1846072706287617690718084709760807276818761975076207120) = box23791_5_gram2_run0 :=
  box23791_5_gram2_run0_eq

def box23791_5_gram2 : Tree 12 := .close 32 0x61a7a697a176617571b4b1847562a162615284b184709760716021307620a697a2979276b1846072706287617690718084709760807276818761975076207120
private theorem box23791_5_gram2_checked : box23791_5_gram2.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box23791_5_gram2_run (by decide +kernel)

private theorem box23791_5_gram3_run : box23791_5_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_5_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_5_gram1_right

private def box23791_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram1_right 0 0 1 2 (81374361416043) false).map Grid.toRows)
private def box23791_5_gram3_left : Option (Grid 12) := box23791_5_gram3_leftRows.map Grid.ofRows
private theorem box23791_5_gram3_left_eq : splitChild? row23791Orientation.signs box23791_5_gram1_right 0 0 1 2 (81374361416043) false = box23791_5_gram3_left := by decide +kernel

private def box23791_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram1_right 0 0 1 2 (81374361416043) true).map Grid.toRows)
private def box23791_5_gram3_right : Option (Grid 12) := box23791_5_gram3_rightRows.map Grid.ofRows
private theorem box23791_5_gram3_right_eq : splitChild? row23791Orientation.signs box23791_5_gram1_right 0 0 1 2 (81374361416043) true = box23791_5_gram3_right := by decide +kernel

private def box23791_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram3_left.bind (run row23791Orientation.signs 28 0x9283986363526152813280326481826180615321321081328261216063103210615260528132826150212160605281325021612042103210))).map Grid.toRows)
private def box23791_5_gram4_run0 : Option (Grid 12) := box23791_5_gram4_run0Rows.map Grid.ofRows
private theorem box23791_5_gram4_run0_eq : (box23791_5_gram3_left.bind (run row23791Orientation.signs 28 0x9283986363526152813280326481826180615321321081328261216063103210615260528132826150212160605281325021612042103210)) = box23791_5_gram4_run0 := by decide +kernel

private theorem box23791_5_gram4_run : box23791_5_gram3_left.bind (run row23791Orientation.signs 28 0x9283986363526152813280326481826180615321321081328261216063103210615260528132826150212160605281325021612042103210) = box23791_5_gram4_run0 :=
  box23791_5_gram4_run0_eq

private def box23791_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram4_run0 0 0 0 7 (96856180215364) false).map Grid.toRows)
private def box23791_5_gram4_left : Option (Grid 12) := box23791_5_gram4_leftRows.map Grid.ofRows
private theorem box23791_5_gram4_left_eq : splitChild? row23791Orientation.signs box23791_5_gram4_run0 0 0 0 7 (96856180215364) false = box23791_5_gram4_left := by decide +kernel

private def box23791_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram4_run0 0 0 0 7 (96856180215364) true).map Grid.toRows)
private def box23791_5_gram4_right : Option (Grid 12) := box23791_5_gram4_rightRows.map Grid.ofRows
private theorem box23791_5_gram4_right_eq : splitChild? row23791Orientation.signs box23791_5_gram4_run0 0 0 0 7 (96856180215364) true = box23791_5_gram4_right := by decide +kernel

private def box23791_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram4_left.bind (run row23791Orientation.signs 22 0x547075327395916275324381923184706470a8b7b28773959162648187617690847097608720762073207120))).map Grid.toRows)
private def box23791_5_gram5_run0 : Option (Grid 12) := box23791_5_gram5_run0Rows.map Grid.ofRows
private theorem box23791_5_gram5_run0_eq : (box23791_5_gram4_left.bind (run row23791Orientation.signs 22 0x547075327395916275324381923184706470a8b7b28773959162648187617690847097608720762073207120)) = box23791_5_gram5_run0 := by decide +kernel

private theorem box23791_5_gram5_run : box23791_5_gram4_left.bind (run row23791Orientation.signs 22 0x547075327395916275324381923184706470a8b7b28773959162648187617690847097608720762073207120) = box23791_5_gram5_run0 :=
  box23791_5_gram5_run0_eq

private def box23791_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram5_run0 0 0 1 2 (67724655268562) false).map Grid.toRows)
private def box23791_5_gram5_left : Option (Grid 12) := box23791_5_gram5_leftRows.map Grid.ofRows
private theorem box23791_5_gram5_left_eq : splitChild? row23791Orientation.signs box23791_5_gram5_run0 0 0 1 2 (67724655268562) false = box23791_5_gram5_left := by decide +kernel

private def box23791_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram5_run0 0 0 1 2 (67724655268562) true).map Grid.toRows)
private def box23791_5_gram5_right : Option (Grid 12) := box23791_5_gram5_rightRows.map Grid.ofRows
private theorem box23791_5_gram5_right_eq : splitChild? row23791Orientation.signs box23791_5_gram5_run0 0 0 1 2 (67724655268562) true = box23791_5_gram5_right := by decide +kernel

private def box23791_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram5_left.bind (run row23791Orientation.signs 13 0x71b4b184b1827162743281328261426143515321612042103210))).map Grid.toRows)
private def box23791_5_gram6_run0 : Option (Grid 12) := box23791_5_gram6_run0Rows.map Grid.ofRows
private theorem box23791_5_gram6_run0_eq : (box23791_5_gram5_left.bind (run row23791Orientation.signs 13 0x71b4b184b1827162743281328261426143515321612042103210)) = box23791_5_gram6_run0 := by decide +kernel

private theorem box23791_5_gram6_run : box23791_5_gram5_left.bind (run row23791Orientation.signs 13 0x71b4b184b1827162743281328261426143515321612042103210) = box23791_5_gram6_run0 :=
  box23791_5_gram6_run0_eq

def box23791_5_gram6 : Tree 12 := .close 13 0x71b4b184b1827162743281328261426143515321612042103210
private theorem box23791_5_gram6_checked : box23791_5_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box23791_5_gram6_run (by decide +kernel)

private def box23791_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram5_right.bind (run row23791Orientation.signs 32 0x217071a991a7a1979186a17671a4a1829762916274328132437182614261435142519231547074607620a697a297a89691869283986397537182916263526152605275326432813282614251923153215021732071203210))).map Grid.toRows)
private def box23791_5_gram7_run0 : Option (Grid 12) := box23791_5_gram7_run0Rows.map Grid.ofRows
private theorem box23791_5_gram7_run0_eq : (box23791_5_gram5_right.bind (run row23791Orientation.signs 32 0x217071a991a7a1979186a17671a4a1829762916274328132437182614261435142519231547074607620a697a297a89691869283986397537182916263526152605275326432813282614251923153215021732071203210)) = box23791_5_gram7_run0 := by decide +kernel

private def box23791_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram7_run0.bind (run row23791Orientation.signs 12 0x217071a991a7a1979186a17671a4a1829762916274328132))).map Grid.toRows)
private def box23791_5_gram7_run32 : Option (Grid 12) := box23791_5_gram7_run32Rows.map Grid.ofRows
private theorem box23791_5_gram7_run32_eq : (box23791_5_gram7_run0.bind (run row23791Orientation.signs 12 0x217071a991a7a1979186a17671a4a1829762916274328132)) = box23791_5_gram7_run32 := by decide +kernel

private theorem box23791_5_gram7_run : box23791_5_gram5_right.bind (run row23791Orientation.signs 44 0x217071a991a7a1979186a17671a4a1829762916274328132437182614261435142519231547074607620a697a297a89691869283986397537182916263526152605275326432813282614251923153215021732071203210) = box23791_5_gram7_run32 :=
  run_from_eq row23791Orientation.signs 32 12 0x217071a991a7a1979186a17671a4a1829762916274328132437182614261435142519231547074607620a697a297a89691869283986397537182916263526152605275326432813282614251923153215021732071203210 box23791_5_gram7_run0_eq (box23791_5_gram7_run32_eq)

def box23791_5_gram7 : Tree 12 := .close 44 0x217071a991a7a1979186a17671a4a1829762916274328132437182614261435142519231547074607620a697a297a89691869283986397537182916263526152605275326432813282614251923153215021732071203210
private theorem box23791_5_gram7_checked : box23791_5_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box23791_5_gram7_run (by decide +kernel)

def box23791_5_gram5 : Tree 12 := .split 22 0x547075327395916275324381923184706470a8b7b28773959162648187617690847097608720762073207120 1 2 (67724655268562) box23791_5_gram6 box23791_5_gram7
private theorem box23791_5_gram5_checked : box23791_5_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box23791_5_gram5_run box23791_5_gram5_left_eq box23791_5_gram5_right_eq box23791_5_gram6_checked box23791_5_gram7_checked

private def box23791_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram4_right.bind (run row23791Orientation.signs 7 0x9162923191629231916292319162))).map Grid.toRows)
private def box23791_5_gram8_run0 : Option (Grid 12) := box23791_5_gram8_run0Rows.map Grid.ofRows
private theorem box23791_5_gram8_run0_eq : (box23791_5_gram4_right.bind (run row23791Orientation.signs 7 0x9162923191629231916292319162)) = box23791_5_gram8_run0 := by decide +kernel

private theorem box23791_5_gram8_run : box23791_5_gram4_right.bind (run row23791Orientation.signs 7 0x9162923191629231916292319162) = box23791_5_gram8_run0 :=
  box23791_5_gram8_run0_eq

private def box23791_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram8_run0 0 0 1 2 (67724655268562) false).map Grid.toRows)
private def box23791_5_gram8_left : Option (Grid 12) := box23791_5_gram8_leftRows.map Grid.ofRows
private theorem box23791_5_gram8_left_eq : splitChild? row23791Orientation.signs box23791_5_gram8_run0 0 0 1 2 (67724655268562) false = box23791_5_gram8_left := by decide +kernel

private def box23791_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram8_run0 0 0 1 2 (67724655268562) true).map Grid.toRows)
private def box23791_5_gram8_right : Option (Grid 12) := box23791_5_gram8_rightRows.map Grid.ofRows
private theorem box23791_5_gram8_right_eq : splitChild? row23791Orientation.signs box23791_5_gram8_run0 0 0 1 2 (67724655268562) true = box23791_5_gram8_right := by decide +kernel

private def box23791_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram8_left.bind (run row23791Orientation.signs 25 0x71b4b184b182813284718761826174607160216076206410b287605287328432813282617351325150217320712061204210))).map Grid.toRows)
private def box23791_5_gram9_run0 : Option (Grid 12) := box23791_5_gram9_run0Rows.map Grid.ofRows
private theorem box23791_5_gram9_run0_eq : (box23791_5_gram8_left.bind (run row23791Orientation.signs 25 0x71b4b184b182813284718761826174607160216076206410b287605287328432813282617351325150217320712061204210)) = box23791_5_gram9_run0 := by decide +kernel

private theorem box23791_5_gram9_run : box23791_5_gram8_left.bind (run row23791Orientation.signs 25 0x71b4b184b182813284718761826174607160216076206410b287605287328432813282617351325150217320712061204210) = box23791_5_gram9_run0 :=
  box23791_5_gram9_run0_eq

def box23791_5_gram9 : Tree 12 := .close 25 0x71b4b184b182813284718761826174607160216076206410b287605287328432813282617351325150217320712061204210
private theorem box23791_5_gram9_checked : box23791_5_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box23791_5_gram9_run (by decide +kernel)

private def box23791_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram8_right.bind (run row23791Orientation.signs 32 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b18492839753b18295629162873284328132826192316421746076206410b28791869283986391626352615260527532813282619231872153215021732071203210))).map Grid.toRows)
private def box23791_5_gram10_run0 : Option (Grid 12) := box23791_5_gram10_run0Rows.map Grid.ofRows
private theorem box23791_5_gram10_run0_eq : (box23791_5_gram8_right.bind (run row23791Orientation.signs 32 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b18492839753b18295629162873284328132826192316421746076206410b28791869283986391626352615260527532813282619231872153215021732071203210)) = box23791_5_gram10_run0 := by decide +kernel

private def box23791_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram10_run0.bind (run row23791Orientation.signs 32 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b184))).map Grid.toRows)
private def box23791_5_gram10_run32 : Option (Grid 12) := box23791_5_gram10_run32Rows.map Grid.ofRows
private theorem box23791_5_gram10_run32_eq : (box23791_5_gram10_run0.bind (run row23791Orientation.signs 32 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b184)) = box23791_5_gram10_run32 := by decide +kernel

private def box23791_5_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram10_run32.bind (run row23791Orientation.signs 24 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b1847174514251872164705470))).map Grid.toRows)
private def box23791_5_gram10_run64 : Option (Grid 12) := box23791_5_gram10_run64Rows.map Grid.ofRows
private theorem box23791_5_gram10_run64_eq : (box23791_5_gram10_run32.bind (run row23791Orientation.signs 24 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b1847174514251872164705470)) = box23791_5_gram10_run64 := by decide +kernel

private theorem box23791_5_gram10_run : box23791_5_gram8_right.bind (run row23791Orientation.signs 88 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b18492839753b18295629162873284328132826192316421746076206410b28791869283986391626352615260527532813282619231872153215021732071203210) = box23791_5_gram10_run64 :=
  run_from_eq row23791Orientation.signs 32 56 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b18492839753b18295629162873284328132826192316421746076206410b28791869283986391626352615260527532813282619231872153215021732071203210 box23791_5_gram10_run0_eq (run_from_eq row23791Orientation.signs 32 24 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b184 box23791_5_gram10_run32_eq (box23791_5_gram10_run64_eq))

def box23791_5_gram10 : Tree 12 := .close 88 0x217071b4b164b1828132b681b6716471b271826174517621642171b4b184b182813284b184717451425187216470547071b4b184b273b382b182548184718261649094a7b287739571b4b1849753b18295628732853275328132648184718261923190317460b2879186739571b4b18492839753b18295629162873284328132826192316421746076206410b28791869283986391626352615260527532813282619231872153215021732071203210
private theorem box23791_5_gram10_checked : box23791_5_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box23791_5_gram10_run (by decide +kernel)

def box23791_5_gram8 : Tree 12 := .split 7 0x9162923191629231916292319162 1 2 (67724655268562) box23791_5_gram9 box23791_5_gram10
private theorem box23791_5_gram8_checked : box23791_5_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box23791_5_gram8_run box23791_5_gram8_left_eq box23791_5_gram8_right_eq box23791_5_gram9_checked box23791_5_gram10_checked

def box23791_5_gram4 : Tree 12 := .split 28 0x9283986363526152813280326481826180615321321081328261216063103210615260528132826150212160605281325021612042103210 0 7 (96856180215364) box23791_5_gram5 box23791_5_gram8
private theorem box23791_5_gram4_checked : box23791_5_gram4.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box23791_5_gram4_run box23791_5_gram4_left_eq box23791_5_gram4_right_eq box23791_5_gram5_checked box23791_5_gram8_checked

private def box23791_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram3_right.bind (run row23791Orientation.signs 32 0x92839863b3827182635260528132803276816481826153215021213071203210b287615281328261213032108732813254818261213073203210853281328261615221303210))).map Grid.toRows)
private def box23791_5_gram11_run0 : Option (Grid 12) := box23791_5_gram11_run0Rows.map Grid.ofRows
private theorem box23791_5_gram11_run0_eq : (box23791_5_gram3_right.bind (run row23791Orientation.signs 32 0x92839863b3827182635260528132803276816481826153215021213071203210b287615281328261213032108732813254818261213073203210853281328261615221303210)) = box23791_5_gram11_run0 := by decide +kernel

private def box23791_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram11_run0.bind (run row23791Orientation.signs 3 0x92839863b382))).map Grid.toRows)
private def box23791_5_gram11_run32 : Option (Grid 12) := box23791_5_gram11_run32Rows.map Grid.ofRows
private theorem box23791_5_gram11_run32_eq : (box23791_5_gram11_run0.bind (run row23791Orientation.signs 3 0x92839863b382)) = box23791_5_gram11_run32 := by decide +kernel

private theorem box23791_5_gram11_run : box23791_5_gram3_right.bind (run row23791Orientation.signs 35 0x92839863b3827182635260528132803276816481826153215021213071203210b287615281328261213032108732813254818261213073203210853281328261615221303210) = box23791_5_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x92839863b3827182635260528132803276816481826153215021213071203210b287615281328261213032108732813254818261213073203210853281328261615221303210 box23791_5_gram11_run0_eq (box23791_5_gram11_run32_eq)

private def box23791_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram11_run32 0 0 0 7 (96856180215364) false).map Grid.toRows)
private def box23791_5_gram11_left : Option (Grid 12) := box23791_5_gram11_leftRows.map Grid.ofRows
private theorem box23791_5_gram11_left_eq : splitChild? row23791Orientation.signs box23791_5_gram11_run32 0 0 0 7 (96856180215364) false = box23791_5_gram11_left := by decide +kernel

private def box23791_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram11_run32 0 0 0 7 (96856180215364) true).map Grid.toRows)
private def box23791_5_gram11_right : Option (Grid 12) := box23791_5_gram11_rightRows.map Grid.ofRows
private theorem box23791_5_gram11_right_eq : splitChild? row23791Orientation.signs box23791_5_gram11_run32 0 0 0 7 (96856180215364) true = box23791_5_gram11_right := by decide +kernel

private def box23791_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram11_left.bind (run row23791Orientation.signs 29 0x61a7a69797a571a4a56275327451a5415470a697a297a1767395753274324381426142518470647097607160a697739560727690976076207320))).map Grid.toRows)
private def box23791_5_gram12_run0 : Option (Grid 12) := box23791_5_gram12_run0Rows.map Grid.ofRows
private theorem box23791_5_gram12_run0_eq : (box23791_5_gram11_left.bind (run row23791Orientation.signs 29 0x61a7a69797a571a4a56275327451a5415470a697a297a1767395753274324381426142518470647097607160a697739560727690976076207320)) = box23791_5_gram12_run0 := by decide +kernel

private theorem box23791_5_gram12_run : box23791_5_gram11_left.bind (run row23791Orientation.signs 29 0x61a7a69797a571a4a56275327451a5415470a697a297a1767395753274324381426142518470647097607160a697739560727690976076207320) = box23791_5_gram12_run0 :=
  box23791_5_gram12_run0_eq

def box23791_5_gram12 : Tree 12 := .close 29 0x61a7a69797a571a4a56275327451a5415470a697a297a1767395753274324381426142518470647097607160a697739560727690976076207320
private theorem box23791_5_gram12_checked : box23791_5_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_5_gram12_run (by decide +kernel)

private def box23791_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram11_right.bind (run row23791Orientation.signs 10 0x6421425154707460642142515470753276207320))).map Grid.toRows)
private def box23791_5_gram13_run0 : Option (Grid 12) := box23791_5_gram13_run0Rows.map Grid.ofRows
private theorem box23791_5_gram13_run0_eq : (box23791_5_gram11_right.bind (run row23791Orientation.signs 10 0x6421425154707460642142515470753276207320)) = box23791_5_gram13_run0 := by decide +kernel

private theorem box23791_5_gram13_run : box23791_5_gram11_right.bind (run row23791Orientation.signs 10 0x6421425154707460642142515470753276207320) = box23791_5_gram13_run0 :=
  box23791_5_gram13_run0_eq

private def box23791_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram13_run0 0 0 0 7 (107771008538902) false).map Grid.toRows)
private def box23791_5_gram13_left : Option (Grid 12) := box23791_5_gram13_leftRows.map Grid.ofRows
private theorem box23791_5_gram13_left_eq : splitChild? row23791Orientation.signs box23791_5_gram13_run0 0 0 0 7 (107771008538902) false = box23791_5_gram13_left := by decide +kernel

private def box23791_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_5_gram13_run0 0 0 0 7 (107771008538902) true).map Grid.toRows)
private def box23791_5_gram13_right : Option (Grid 12) := box23791_5_gram13_rightRows.map Grid.ofRows
private theorem box23791_5_gram13_right_eq : splitChild? row23791Orientation.signs box23791_5_gram13_run0 0 0 0 7 (107771008538902) true = box23791_5_gram13_right := by decide +kernel

private def box23791_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram13_left.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051642143216490547094a7b164b68143814261745142514051642164905470976094a7b18497537532843284717451425140517690547097607460762073207120))).map Grid.toRows)
private def box23791_5_gram14_run0 : Option (Grid 12) := box23791_5_gram14_run0Rows.map Grid.ofRows
private theorem box23791_5_gram14_run0_eq : (box23791_5_gram13_left.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051642143216490547094a7b164b68143814261745142514051642164905470976094a7b18497537532843284717451425140517690547097607460762073207120)) = box23791_5_gram14_run0 := by decide +kernel

private def box23791_5_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram14_run0.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051))).map Grid.toRows)
private def box23791_5_gram14_run32 : Option (Grid 12) := box23791_5_gram14_run32Rows.map Grid.ofRows
private theorem box23791_5_gram14_run32_eq : (box23791_5_gram14_run0.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051)) = box23791_5_gram14_run32 := by decide +kernel

private def box23791_5_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram14_run32.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b281))).map Grid.toRows)
private def box23791_5_gram14_run64 : Option (Grid 12) := box23791_5_gram14_run64Rows.map Grid.ofRows
private theorem box23791_5_gram14_run64_eq : (box23791_5_gram14_run32.bind (run row23791Orientation.signs 32 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b281)) = box23791_5_gram14_run64 := by decide +kernel

private def box23791_5_gram14_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram14_run64.bind (run row23791Orientation.signs 30 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753))).map Grid.toRows)
private def box23791_5_gram14_run96 : Option (Grid 12) := box23791_5_gram14_run96Rows.map Grid.ofRows
private theorem box23791_5_gram14_run96_eq : (box23791_5_gram14_run64.bind (run row23791Orientation.signs 30 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753)) = box23791_5_gram14_run96 := by decide +kernel

private theorem box23791_5_gram14_run : box23791_5_gram13_left.bind (run row23791Orientation.signs 126 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051642143216490547094a7b164b68143814261745142514051642164905470976094a7b18497537532843284717451425140517690547097607460762073207120) = box23791_5_gram14_run96 :=
  run_from_eq row23791Orientation.signs 32 94 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051642143216490547094a7b164b68143814261745142514051642164905470976094a7b18497537532843284717451425140517690547097607460762073207120 box23791_5_gram14_run0_eq (run_from_eq row23791Orientation.signs 32 62 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051 box23791_5_gram14_run32_eq (run_from_eq row23791Orientation.signs 32 30 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b281 box23791_5_gram14_run64_eq (box23791_5_gram14_run96_eq)))

def box23791_5_gram14 : Tree 12 := .close 126 0x71a4a182a872a842843274324281a2414321427074a994a7a17697537382a1827532743287b184b1a84143219460a8b742b7a697a297b287b1649753738287b1b6816481b281649094a7b1649753738287b184b1b6816481649094a7b1648432743284b1b681648143216490427042b794a7b164743284b1b681b2814321649042b794a7b287b164743287b1b681b28142616421649094a7b1647432b6814371426142514051642143216490547094a7b1647432b681426142514051642143216490547094a7b164b68143814261745142514051642164905470976094a7b18497537532843284717451425140517690547097607460762073207120
private theorem box23791_5_gram14_checked : box23791_5_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box23791_5_gram14_run (by decide +kernel)

private def box23791_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_5_gram13_right.bind (run row23791Orientation.signs 27 0x217071b4b164b182b6816421649094a7b184b273b382b1828471745142515470b2739753873275328432876174517460762073207120))).map Grid.toRows)
private def box23791_5_gram15_run0 : Option (Grid 12) := box23791_5_gram15_run0Rows.map Grid.ofRows
private theorem box23791_5_gram15_run0_eq : (box23791_5_gram13_right.bind (run row23791Orientation.signs 27 0x217071b4b164b182b6816421649094a7b184b273b382b1828471745142515470b2739753873275328432876174517460762073207120)) = box23791_5_gram15_run0 := by decide +kernel

private theorem box23791_5_gram15_run : box23791_5_gram13_right.bind (run row23791Orientation.signs 27 0x217071b4b164b182b6816421649094a7b184b273b382b1828471745142515470b2739753873275328432876174517460762073207120) = box23791_5_gram15_run0 :=
  box23791_5_gram15_run0_eq

def box23791_5_gram15 : Tree 12 := .close 27 0x217071b4b164b182b6816421649094a7b184b273b382b1828471745142515470b2739753873275328432876174517460762073207120
private theorem box23791_5_gram15_checked : box23791_5_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box23791_5_gram15_run (by decide +kernel)

def box23791_5_gram13 : Tree 12 := .split 10 0x6421425154707460642142515470753276207320 0 7 (107771008538902) box23791_5_gram14 box23791_5_gram15
private theorem box23791_5_gram13_checked : box23791_5_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box23791_5_gram13_run box23791_5_gram13_left_eq box23791_5_gram13_right_eq box23791_5_gram14_checked box23791_5_gram15_checked

def box23791_5_gram11 : Tree 12 := .split 35 0x92839863b3827182635260528132803276816481826153215021213071203210b287615281328261213032108732813254818261213073203210853281328261615221303210 0 7 (96856180215364) box23791_5_gram12 box23791_5_gram13
private theorem box23791_5_gram11_checked : box23791_5_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box23791_5_gram11_run box23791_5_gram11_left_eq box23791_5_gram11_right_eq box23791_5_gram12_checked box23791_5_gram13_checked

def box23791_5_gram3 : Tree 12 := .split 0 0x0 1 2 (81374361416043) box23791_5_gram4 box23791_5_gram11
private theorem box23791_5_gram3_checked : box23791_5_gram3.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_5_gram3_run box23791_5_gram3_left_eq box23791_5_gram3_right_eq box23791_5_gram4_checked box23791_5_gram11_checked

def box23791_5_gram1 : Tree 12 := .split 9 0x925370828061321061522130321021303210 0 7 (75026523568288) box23791_5_gram2 box23791_5_gram3
theorem box23791_5_gram1_checked : box23791_5_gram1.checkToFrom row23791Orientation.signs (fun _ => false) box23791_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box23791_5_gram1_run box23791_5_gram1_left_eq box23791_5_gram1_right_eq box23791_5_gram2_checked box23791_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
